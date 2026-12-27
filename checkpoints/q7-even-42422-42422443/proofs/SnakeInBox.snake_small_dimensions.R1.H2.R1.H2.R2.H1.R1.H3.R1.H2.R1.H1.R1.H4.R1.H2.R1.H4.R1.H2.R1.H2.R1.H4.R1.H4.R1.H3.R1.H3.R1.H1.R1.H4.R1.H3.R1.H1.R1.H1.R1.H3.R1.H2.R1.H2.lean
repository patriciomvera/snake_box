import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 8265105211006091182126) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 124809469181978) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194287) (lf 107762877497376) (lf 16175194287) (lf 16175194287))) (node (node (lf 1384601) (lf 963869285229969460) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866318) (lf 1008908577555464250) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269854691524) (lf 811070) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800663) (lf 1802302) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 123151745499143) (lf 10403111059) (lf 10403111059)) (node (lf 135251876954262) (lf 1035951066443415630) (lf 135251876954262) (lf 135251876954262)) (node (lf 123710025212113) (lf 107761535320076) (lf 123710025212113) (lf 123710025212113)) (lf 3211535)) (node (node (lf 33537050976269) (lf 1144016568389681180) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369543875) (lf 1022398488668962828) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388457) (lf 990888684977258516) (lf 132506789388457) (lf 132506789388457)) (lf 3342663))) (node (node (node (lf 1597573) (lf 98959536390149) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 8486340042399976734772) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 10738229280) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587536) (lf 8560181053094384680996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624369291) (lf 102263641817146) (lf 13624369291) (lf 13624369291)) (node (lf 1974449) (lf 1135009369000984634) (lf 1974449) (lf 1974449)) (node (lf 122610110881991) (lf 15235416144) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 127556637229126) (lf 1024123) (lf 1024123))) (node (node (lf 1252047977019793414) (lf 1135030260326170720) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178124557991190806554) (lf 1135024762163773526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 87970459942926) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 122056126677134) (lf 139646433083420) (lf 122056126677134) (lf 122056126677134)) (node (lf 127008023060679) (lf 1022401787338113038) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 14899380244) (lf 811083) (lf 811083)) (lf 3359067))) (node (node (node (lf 1155205) (lf 126452897726492) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 1144013269854961716) (lf 11879620749) (lf 11879620749)) (node (lf 132505178579145) (lf 15235055652) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 122057602351152) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 1026932871938015237) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 112156226469964) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 5903597691702104670220) (lf 1777753) (lf 1777753)) (lf 1139548160517701820)) (node (node (lf 3825475609) (lf 1144052852273938437) (lf 3825475609) (lf 3825475609)) (node (lf 1548469) (lf 1080987063388209242) (lf 1548469) (lf 1548469)) (node (lf 57731273252903) (lf 1044913185855356942) (lf 57731273252903) (lf 57731273252903)) (lf 3178801)) (node (node (lf 11208532131) (lf 1080987063388209180) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1022408384810631188) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 990900779739562006) (lf 2056363) (lf 2056363)) (lf 3457381))) (node (node (node (lf 335889) (lf 963865986829303854) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 8855464075059188760628) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 1044959919931719728) (lf 1728707) (lf 1728707)) (node (lf 1024117) (lf 127555697705016) (lf 1024117) (lf 1024117))) (node (node (lf 10805715085) (lf 138547391594574) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 8486529206778466173004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980386013) (lf 990876589812301836) (lf 16980386013) (lf 16980386013)) (lf 3260675)) (node (node (lf 32437539397643) (lf 98962086723612) (lf 32437539397643) (lf 32437539397643)) (node (lf 103366442483872) (lf 8855473106447699329120) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129454243941) (lf 5903651739295679725588) (lf 62129454243941) (lf 62129454243941)) (lf 3162431)) (node (node (lf 88859811084653856798556166) (lf 837765193437495342) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 1941733) (lf 118757591285786) (lf 1941733) (lf 1941733)) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1080959575597465646) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1022408385615937568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 8560226086891635212320) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 1026919677798285319) (lf 1138699) (lf 1138699)) (node (lf 1369121227842846736) (lf 1135009369000886330) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269451923604) (lf 16845930564) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2089207) (lf 999907982081310788) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 131950321729626) (lf 14161240211) (lf 14161240211)) (node (lf 1405154423310975000) (lf 1035953265466703950) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025113761) (lf 990910674673270796) (lf 123710025113761) (lf 123710025113761)) (lf 3326223)) (node (node (lf 10805764239) (lf 1008918473160097820) (lf 10805764239) (lf 10805764239)) (node (lf 15369609413) (lf 1022407284762116108) (lf 15369609413) (lf 15369609413)) (node (lf 1049465172316979368) (lf 8560136008302017871892) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440975))) (node (node (node (lf 1204363) (lf 112159246352412) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 918833285265195060) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 1022413883442593828) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 14899511332) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9887797105876965343236) (lf 1035930175722176517) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 8855446063959214129210) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1044959922616074328) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 14765654096) (lf 2072827) (lf 2072827))) (node (node (lf 1237139) (lf 1035953267681312868) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450842) (lf 8855446079352376918102) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731139018789) (lf 7674593210272011567118) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 1297054836503805968) (lf 1035945568885194780) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466154191170060422) (lf 1022425976594284558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 720658407912374294) (lf 1958125) (lf 1958125)) (lf 3490139))) (node (node (node (lf 1105927) (lf 138547525812252) (lf 1105927) (lf 1105927)) (node (lf 12684927117) (lf 8855401024664405458996) (lf 12684927117) (lf 12684927117)) (node (lf 132506252353737) (lf 124805710331942) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 108863462883376) (lf 2007219) (lf 2007219))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 1144026463994495052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 999877191997177868) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 918829986595848220) (lf 12416393367) (lf 12416393367)) (node (lf 174826577149998) (lf 1080989262411497562) (lf 174826577149998) (lf 174826577149998)) (node (lf 135805726957799) (lf 108861181181966) (lf 135805726957799) (lf 135805726957799)) (lf 3424565)) (node (node (lf 1351717) (lf 1080989262411497500) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1022425976996937748) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 14765178902) (lf 7584194661) (lf 7584194661)) (lf 3457383))) (node (node (node (lf 79791760605869320014184452) (lf 1026916381478387758) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 9372026952319524274228) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836819) (lf 1022425979412856888) (lf 14832836819) (lf 14832836819)) (node (lf 8389566517) (lf 108864268189756) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027071633) (lf 1008923973201428566) (lf 14027071633) (lf 14027071633)) (node (lf 12416606375) (lf 9372081008709192351820) (lf 12416606375) (lf 12416606375)) (node (lf 15101321431) (lf 7674566187574735667212) (lf 15101321431) (lf 15101321431)) (lf 3178761)) (node (node (lf 12550627475) (lf 1080962874132037660) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 9372081019704308629600) (lf 13356277955) (lf 13356277955)) (node (lf 7047274537) (lf 6125039689778361270292) (lf 7047274537) (lf 7047274537)) (lf 3547567)) (node (node (lf 11745435815) (lf 8412553062806469427246) (lf 11745435815) (lf 11745435815)) (node (lf 112163810721930) (lf 124809469149206) (lf 112163810721930) (lf 112163810721930)) (node (lf 1957999) (lf 6125057710773940551712) (lf 1957999) (lf 1957999)) (lf 3506547)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 9298185929530488422446) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 124805307678752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 127554087092256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597722763) (lf 1144013269854748677) (lf 9597722763) (lf 9597722763)) (node (lf 1450159) (lf 8412679170193105797178) (lf 1450159) (lf 1450159)) (node (lf 65426915254343) (lf 1044959921408114758) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 8560226106682844512324) (lf 7852597337) (lf 7852597337))) (node (node (lf 10182728842672787832836) (lf 139646903238746) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622761) (lf 1144040757645852750) (lf 12416622761) (lf 12416622761)) (node (lf 123709622460577) (lf 990873291411587086) (lf 123709622460577) (lf 123709622460577)) (lf 3277077)) (node (node (lf 14966546583) (lf 1144026463994478620) (lf 14966546583) (lf 14966546583)) (node (lf 56630687899719) (lf 1022420478901846028) (lf 56630687899719) (lf 56630687899719)) (node (lf 893027) (lf 107762072190996) (lf 893027) (lf 893027)) (lf 3342673))) (node (node (node (lf 1597587) (lf 117656804573212) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 9371864822732938641460) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 1022425978070679588) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 103365233573926) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 1135009369605242938) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532083) (lf 9298185936127558189114) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 1859804) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065756268) (lf 14765719640) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 1144039658604183652) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 9371972927815693402198) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 7674638246268285353998) (lf 134705812644005) (lf 134705812644005)) (lf 3227941)) (node (node (lf 10625756950164750401552) (lf 123151745499164) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4899528773) (lf 124809469083662) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 990888685111476246) (lf 1941675) (lf 1941675)) (lf 3408225))) (node (node (node (lf 581639) (lf 810743599498428462) (lf 581639) (lf 581639)) (node (lf 1062952877965000868) (lf 1026919677798596660) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080978823225868432) (lf 1044959919260631078) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023603) (lf 14899609648) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 8926216270) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 9371909871923351961676) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 6051198665889813790732) (lf 15101272265) (lf 15101272265)) (lf 140204310388959)) (node (node (lf 14563877013) (lf 1008901980485435420) (lf 14563877013) (lf 14563877013)) (node (lf 12685090977) (lf 1135033558256894042) (lf 12685090977) (lf 12685090977)) (node (lf 128108608413863) (lf 118756785979406) (lf 128108608413863) (lf 128108608413863)) (lf 3227961)) (node (node (lf 12148056227) (lf 1135033558256893980) (lf 12148056227) (lf 12148056227)) (node (lf 15638012101) (lf 124809469132820) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 990879889286758426) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 1646727) (lf 1135002772669693998) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 918836584605384762) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836805) (lf 1044959920468590648) (lf 14832836805) (lf 14832836805)) (node (lf 16980549813) (lf 122060556173372) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 1080981567239487574) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 1080981565829988430) (lf 16577405079) (lf 16577405079)) (node (lf 1843297) (lf 7674638245168773726220) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 18143888236557) (lf 102259816349724) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 9298240002412830916708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161865) (lf 7969714097152671875092) (lf 7584161865) (lf 7584161865)) (lf 3260741)) (node (node (lf 15503581351) (lf 9371783754641110941742) (lf 15503581351) (lf 15503581351)) (node (lf 12249124497688531386380) (lf 1022405086678351898) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 8560036935707285307424) (lf 7584210991) (lf 7584210991)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082309) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 837768491972378676) (lf 12416589993) (lf 12416589993)) (node (lf 100949364581849158054887438) (lf 1022435873407041568) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192074449) (lf 96768029491236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 102263507501114) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 9371909862027747311674) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 120960238510160) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1693418338862694456) (lf 127556503011396) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 810731505810817156) (lf 1026943869403299936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1008923970718351446) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 990876589946519566) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 999887088542466190) (lf 125351037091868) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217785703672605851654) (lf 124809469067276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 114359142055956) (lf 909411) (lf 909411)) (lf 3490135))) (node (node (node (lf 106501) (lf 123154362794012) (lf 106501) (lf 106501)) (node (lf 11879669901) (lf 1026919677798498356) (lf 11879669901) (lf 11879669901)) (node (lf 101553901283135817486237712) (lf 1022435873675477028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 127554489745446) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 112159112151116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 9371981919621785370682) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1859806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347516) (lf 15571058792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893719) (lf 1135033558861054054) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 9372026971011221946454) (lf 68723570810909) (lf 68723570810909)) (node (lf 8707908163813707907236) (lf 8560117990604973473806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211559)) (node (node (lf 15100813465) (lf 138546787336220) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 1022399588717477908) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 103364159832086) (lf 1958059) (lf 1958059)) (lf 3514795))) (node (node (node (lf 1630343) (lf 837765197262700590) (lf 1630343) (lf 1630343)) (node (lf 1062952877964951692) (lf 1144013269855060020) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 114361557975096) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 126452763508814) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 1144026463994593356) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547387064346) (lf 81373255860236) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 140204511707358)) (node (node (lf 7969822190145161576596) (lf 1144009971319816220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12617973936) (lf 1144052852273938522) (lf 12617973936) (lf 12617973936)) (node (lf 9076870068535266394278) (lf 5903633724897170210836) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 15369412773) (lf 1144052852273938460) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443769540) (lf 1022405086409916438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177933) (lf 990893083426488346) (lf 16175177933) (lf 16175177933)) (lf 3408241))) (node (node (node (lf 1646725) (lf 837768495797583924) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 9298077849736501100602) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 1044959920737026108) (lf 14564237461) (lf 14564237461)) (node (lf 1040503) (lf 127555966140476) (lf 1040503) (lf 1040503))) (node (node (lf 10134659219) (lf 1144031961552699397) (lf 10134659219) (lf 10134659219)) (node (lf 135252279705766) (lf 125351037190222) (lf 135252279705766) (lf 135252279705766)) (node (lf 193520556703776) (lf 103363488743436) (lf 193520556703776) (lf 193520556703776)) (lf 3244301)) (node (node (lf 33537051025421) (lf 1026922976333217820) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940559313576148996) (lf 9372026979807314968678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608659657) (lf 7231862348601457147924) (lf 128108608659657) (lf 128108608659657)) (lf 3211591)) (node (node (lf 3288670247) (lf 1008901980485697582) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 1022420479841370138) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 990893083829141536) (lf 8523735087) (lf 8523735087)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 9298122879135705120814) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 1044959918455324698) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 990900780410650656) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646745) (lf 98964972716084) (lf 1646745) (lf 1646745)) (node (lf 1071953480082833550) (lf 1026922976333381690) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 990910679371776148) (lf 1859646) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798679) (lf 1818686) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 123154362794074) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1080987063388209230) (lf 1515577) (lf 1515577)) (node (lf 123710025212065) (lf 108861046964236) (lf 123710025212065) (lf 123710025212065)) (lf 3244303)) (node (node (lf 10805797015) (lf 112155421147164) (lf 10805797015) (lf 10805797015)) (node (lf 13758963909) (lf 1022399588180606988) (lf 13758963909) (lf 13758963909)) (node (lf 1080992019110461640) (lf 96766955749396) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357))) (node (node (node (lf 1138823) (lf 98959536390151) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 8855274923874838855732) (lf 3959775267) (lf 3959775267)) (node (lf 62127843434573) (lf 15235022880) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 990906278237306916) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7453250302387237781643) (lf 1008908580172857402) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 1144016568389943354) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 16846028880) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 990910679236673616) (lf 1040507) (lf 1040507))) (node (node (lf 1252047976952643590) (lf 1135030260460388448) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103916399648923) (lf 1144031961552732246) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 7674584203072756809742) (lf 1859779) (lf 1859779)) (lf 3195163)) (node (node (lf 1318945) (lf 117653784674332) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1022405085873045518) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 127553281785876) (lf 811051) (lf 811051)) (lf 3391835))) (node (node (node (lf 1220741) (lf 131950321729564) (lf 1220741) (lf 1220741)) (node (lf 12685025421) (lf 963869282344288308) (lf 12685025421) (lf 12685025421)) (node (lf 132506252353741) (lf 1022413883576811558) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 11811668016) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 1026932874152804428) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1008918473160114252) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 6493893502061884063756) (lf 6510288983) (lf 6510288983)) (lf 9335178535360133824700)) (node (node (lf 5972959257) (lf 1144052852743716988) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 1135030259721961562) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 9529966606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211569)) (node (node (lf 12013838499) (lf 1135030259721961500) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1022418280415428628) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 990906277297782806) (lf 1663147) (lf 1663147)) (lf 3359079))) (node (node (node (lf 598033) (lf 95666437832750) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 8855473082258443518004) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 15235153968) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 936852081955291196) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 139646433083397) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 8855473095452583051340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353229) (lf 84671790792716) (lf 16980353229) (lf 16980353229)) (lf 3416479)) (node (node (lf 50031738724379) (lf 1008905279020367900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 9298194964217533874272) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 6936669407425293664276) (lf 7047274597) (lf 7047274597)) (lf 3244351)) (node (node (lf 10847144904496058220550) (lf 7896044228741662457902) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 1022431474689376278) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 14765211674) (lf 16980484301) (lf 16980484301)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 1135002771931217966) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1022413883174158368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722695761) (lf 114359947362336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739467) (lf 1035926879268028468) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862660497424) (lf 1144016568389845050) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098999269854576788) (lf 1022431477910601798) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 131948912263175) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 1135032458745249870) (lf 1515701) (lf 1515701)) (node (lf 123709890961617) (lf 14765096972) (lf 123709890961617) (lf 123709890961617)) (lf 3178773)) (node (node (lf 14966595735) (lf 1035940071326973980) (lf 14966595735) (lf 14966595735)) (node (lf 8412634141899923931268) (lf 1022408384273760268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110232232) (lf 103364025614356) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359))) (node (node (node (lf 1335435) (lf 9060335644) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 918833286070501428) (lf 1532075) (lf 1532075)) (node (lf 53331750412305) (lf 1022418281489170468) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085497268139327664) (lf 127554355527716) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9887797112474236461060) (lf 1035930175722176519) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3959857203) (lf 9298167921729048674362) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 15235481688) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089211) (lf 1044957173300133968) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 1080989263820882020) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 9298167937122211463254) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 107598678076773038304280644) (lf 999890386271125518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 10625756950164750401552) (lf 1080981565829988380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035945575462789254) (lf 936826794463068174) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941731) (lf 7969714098252183502870) (lf 1941731) (lf 1941731)) (lf 3539291))) (node (node (node (lf 122887) (lf 139646903238684) (lf 122887) (lf 122887)) (node (lf 15906152589) (lf 9298122882434240004148) (lf 15906152589) (lf 15906152589)) (node (lf 132506252353681) (lf 1022425978204897318) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 114361021104176) (lf 2056439) (lf 2056439))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 963882476483821644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384969) (lf 78074720927756) (lf 14564384969) (lf 14564384969)) (lf 1720444884832141374)) (node (node (lf 14563877015) (lf 95662746484764) (lf 14563877015) (lf 14563877015)) (node (lf 174830805049402) (lf 1135032458745249882) (lf 174830805049402) (lf 174830805049402)) (node (lf 131407277777095) (lf 990906276760911886) (lf 131407277777095) (lf 131407277777095)) (lf 3522869)) (node (node (lf 55528894275619) (lf 1135032458745249820) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012103) (lf 1022431474555158548) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 14899396630) (lf 8389533805) (lf 8389533805)) (lf 3506535))) (node (node (node (lf 1187975) (lf 1035923580733145134) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 9372080995515052818484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352197) (lf 1022431476971077688) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 990906279847919676) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027202705) (lf 1008923973335646294) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 117653784674382) (lf 12416606359) (lf 12416606359)) (node (lf 17114603743) (lf 990879888347234316) (lf 17114603743) (lf 17114603743)) (lf 3211529)) (node (node (lf 12550627467) (lf 1135006070465789980) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (node (lf 7584161893) (lf 6789122476433113088020) (lf 7584161893) (lf 7584161893)) (lf 3178821)) (node (node (lf 15503532199) (lf 8486340039101441851438) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 1044959918186889238) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 6493992592248802672672) (lf 7584211047) (lf 7584211047)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 9298239972726016966702) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139655) (lf 1022424878290599968) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 7674593222366639472676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403029131) (lf 1144013270325116980) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 8486466146488078221370) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 15235334214) (lf 48934106488855) (lf 48934106488855)) (node (lf 7047159865) (lf 114362363281476) (lf 7047159865) (lf 7047159865))) (node (node (lf 10182836929063844724740) (lf 139646433181703) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 1135039055815114830) (lf 12416622745) (lf 12416622745)) (node (lf 8302034753247350751392) (lf 8559955861018387841038) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293461)) (node (node (lf 14966546575) (lf 117653516173340) (lf 14966546575) (lf 14966546575)) (node (lf 56630151012419) (lf 1022425976460066828) (lf 56630151012419) (lf 56630151012419)) (node (lf 1007725) (lf 8560181044298291658772) (lf 1007725) (lf 1007725)) (lf 3359063))) (node (node (node (lf 1597603) (lf 9060433948) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 963869282075787316) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 936838889090973732) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 11140579366) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 1135009369739460666) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 9371972912422530613306) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 2056412) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 14899937368) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 1144039658738401380) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504349) (lf 9298194958719975735382) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 999895883829346318) (lf 128108474179749) (lf 128108474179749)) (lf 3260709)) (node (node (lf 1319065) (lf 125351037190172) (lf 1319065) (lf 1319065)) (node (lf 5436416071) (lf 1044959917650018318) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 96767089967126) (lf 1958115) (lf 1958115)) (lf 3440993))) (node (node (node (lf 1171591) (lf 837765192095219717) (lf 1171591) (lf 1171591)) (node (lf 1062946280492531852) (lf 1035926877187555380) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1080987069898653840) (lf 15235072038) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056419) (lf 127555160834096) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 123154228576334) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995733) (lf 1008918473160212556) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272217) (lf 6936642381429482881036) (lf 15101272217) (lf 15101272217)) (lf 1148555360443678942)) (node (node (lf 12416458905) (lf 1026916379263352860) (lf 12416458905) (lf 12416458905)) (node (lf 12685025441) (lf 1144040757645852762) (lf 12685025441) (lf 12685025441)) (node (lf 131407143297191) (lf 14765113358) (lf 131407143297191) (lf 131407143297191)) (lf 3277113)) (node (node (lf 15369281699) (lf 1144040757645852700) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 1044959918052671508) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 87971265249306) (lf 8389501005) (lf 8389501005)) (lf 3457387))) (node (node (node (lf 1187973) (lf 1144009971790233646) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 8265060181606887161914) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482329) (lf 15235219512) (lf 16443482329) (lf 16443482329)) (node (lf 2007269) (lf 14765490236) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 1135024762163740750) (lf 12013854871) (lf 12013854871)) (node (lf 53332287299617) (lf 990888684440387596) (lf 53332287299617) (lf 53332287299617)) (lf 3326217)) (node (node (lf 33537319477275) (lf 963872580610506780) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 9372026978707803340900) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 990879888884105236) (lf 7584161833) (lf 7584161833)) (lf 3293509)) (node (node (lf 8486285992611741450374) (lf 9298077843139431333934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301387) (lf 1022407285701640218) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735143) (lf 7674638256163890004000) (lf 8523735143) (lf 8523735143)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 126452897726469) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 7896044232040197341236) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 124809335013408) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507191877809) (lf 990893084097576996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476787339) (lf 102263641718842) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 1008908577555562554) (lf 1450153) (lf 1450153)) (node (lf 12618104419557713690646) (lf 124809469624400) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872483031964266987576) (lf 114362497499206) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1237015) (lf 1035951068523839584) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1026938369496268886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 122056529363094) (lf 126450682937372) (lf 122056529363094) (lf 122056529363094)) (node (lf 98531217821732469624815622) (lf 1044959917515800588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007727) (lf 118757188632596) (lf 1007727) (lf 1007727)) (lf 3178841))) (node (node (node (lf 172037) (lf 125351036682245) (lf 172037) (lf 172037)) (node (lf 11476967565) (lf 1035926877187457076) (lf 11476967565) (lf 11476967565)) (node (lf 101553901350691461298454544) (lf 138003474579492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 990893084902883376) (lf 811059) (lf 811059))) (node (node (lf 9731956875) (lf 963882479369502796) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 9298239979323086733370) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 2056414) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 15571075176) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797333) (lf 1144040758115811430) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 9372081014206750490710) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 101164599672846) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227943)) (node (node (lf 15100813457) (lf 139646433181724) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 1022401787740766228) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 10066837526) (lf 1859787) (lf 1859787)) (lf 3375461))) (node (node (node (lf 139271) (lf 95666437734446) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 8855446060660679245876) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1022435874480783408) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 14765457464) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 126450682937351) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 8855446073854818779212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547386998810) (lf 82472767504396) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1148555360443678942)) (node (node (lf 1269787) (lf 918833285130780700) (lf 1269787) (lf 1269787)) (node (lf 12617973920) (lf 8486529217773582450784) (lf 12617973920) (lf 12617973920)) (node (lf 9076843046387410583718) (lf 6789077440436839301140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440955)) (node (node (lf 8412526037914533249156) (lf 6862999539014284247086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 103364428267546) (lf 1974509) (lf 1974509)) (lf 3441009))) (node (node (node (lf 1253521) (lf 98961281417221) (lf 1253521) (lf 1253521)) (node (lf 792729753094504590) (lf 9371864826031473524794) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443449493) (lf 15235252284) (lf 16443449493) (lf 16443449493)) (node (lf 974951) (lf 122058944577598) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 1144031962022789206) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705750) (lf 131948912263246) (lf 135252279705750) (lf 135252279705750)) (node (lf 1585320401054597152) (lf 120955674804236) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260685)) (node (node (lf 18143888187405) (lf 1035930175722176540) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512800755716) (lf 9372081023002843512934) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404873) (lf 990882087907393556) (lf 132506789404873) (lf 132506789404873)) (lf 3227975)) (node (node (lf 3825541159) (lf 1135002771931119662) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 1022425977399590938) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 103364830920736) (lf 7449731119) (lf 7449731119)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 9371909855430677545006) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 15234973722) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 108862389141536) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646761) (lf 1008905281503756340) (lf 1646761) (lf 1646761)) (node (lf 1071952929991475342) (lf 1035930175722340410) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 2056254) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114783975) (lf 15570108478) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 125353251864666) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 1135030259721961550) (lf 3825639465) (lf 3825639465)) (node (lf 123710025179345) (lf 990906276626694156) (lf 123710025179345) (lf 123710025179345)) (lf 3260687)) (node (node (lf 10805797007) (lf 963882476215304220) (lf 10805797007) (lf 10805797007)) (node (lf 125907840344261) (lf 1022401787203895308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461608) (lf 990893083023835156) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055))) (node (node (node (lf 1204359) (lf 102258473926661) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 9297996781644673400884) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412361) (lf 16845635616) (lf 53331750412361) (lf 53331750412361)) (node (lf 8892402629997261095088) (lf 114360215797796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887580933094851559428) (lf 1026922978548154426) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174686377) (lf 8412724206189379584058) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 124809335472216) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 8560262142076933308496) (lf 1007707) (lf 1007707))) (node (node (lf 1253527) (lf 1144037459580928096) (lf 1253527) (lf 1253527)) (node (lf 102816351084699) (lf 8412724221582542372950) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859747) (lf 8560027918612425900046) (lf 1859747) (lf 1859747)) (lf 3178785)) (node (node (lf 53328528777241) (lf 1008923970718318620) (lf 53328528777241) (lf 53328528777241)) (node (lf 963880284776317062) (lf 1022407284896333838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 614443) (lf 6125039690877872898070) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 1351813) (lf 131950455947292) (lf 1351813) (lf 1351813)) (node (lf 15906349233) (lf 8265105214304626065460) (lf 15906349233) (lf 15906349233)) (node (lf 123709085556881) (lf 1022418281623388198) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 7969876242132420296752) (lf 2007267) (lf 2007267))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1080976068271784012) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288921) (lf 7674485122781442850828) (lf 6510288921) (lf 6510288921)) (lf 2089087)) (node (node (lf 5973155865) (lf 810743593928343580) (lf 5973155865) (lf 5973155865)) (node (lf 2072765) (lf 1144037459110920282) (lf 2072765) (lf 2072765)) (node (lf 108203214782563847118798886) (lf 999906878945787918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337)) (node (node (lf 11476983971) (lf 1144037459110920220) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1022420479438716948) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 114359276273686) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408231))) (node (node (node (lf 335897) (lf 95666572050478) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 9298194940028278063156) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 16845766704) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 12616974396) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 139646903238734) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 9298194953222417596492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138553499295948) (lf 6493974566855176880140) (lf 138553499295948) (lf 138553499295948)) (lf 3514795)) (node (node (lf 50031738707979) (lf 1026919677798285340) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 9298240000213807661152) (lf 4765294659) (lf 4765294659)) (node (lf 7584161895) (lf 990876590349172756) (lf 7584161895) (lf 7584161895)) (lf 3309887)) (node (node (lf 10847144907794660253702) (lf 837765194242801710) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 1022435872735952918) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 14899429402) (lf 2072813) (lf 2072813)) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 1144009971320176686) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1022418281220735008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 14765260832) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812045835) (lf 1080962875541815348) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 963872580879171642) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 1022435875957178438) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7969930296323065118788) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 138547391594586) (lf 1220629) (lf 1220629)) (node (lf 1515689) (lf 1144039658134208590) (lf 1515689) (lf 1515689)) (node (lf 123709890961569) (lf 14899314700) (lf 123709890961569) (lf 123709890961569)) (lf 3195157)) (node (node (lf 14966595727) (lf 1080976068271767580) (lf 14966595727) (lf 14966595727)) (node (lf 1630279) (lf 1022413881831981068) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 120956211675156) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490127))) (node (node (node (lf 1597579) (lf 117653515763717) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 8265060178308352278580) (lf 1400971) (lf 1400971)) (node (lf 62127843434513) (lf 1022420480512458788) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 999895885439959078) (lf 974965) (lf 974965))) (node (node (lf 13758472331) (lf 1080966174076698682) (lf 13758472331) (lf 13758472331)) (node (lf 1482931) (lf 9371954898024021098554) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 15235530972) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 14899871824) (lf 2056379) (lf 2056379))) (node (node (lf 14429642899) (lf 1080989263955099748) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 9371954913417183887446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 8560036925811680657422) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 1297089471455658008) (lf 1135024762163740700) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1035945575395639430) (lf 1022431474152505358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056429) (lf 87970996813846) (lf 2056429) (lf 2056429)) (lf 3318163))) (node (node (node (lf 188423) (lf 139647037456412) (lf 188423) (lf 188423)) (node (lf 15906349197) (lf 9371909858729212428340) (lf 15906349197) (lf 15906349197)) (node (lf 1080987069898653896) (lf 1022431475763118118) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023651) (lf 118759067680816) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 117656670355534) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 8855401037858544992332) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 5682263784414951669772) (lf 14564384921) (lf 14564384921)) (lf 1720444884832075838)) (node (node (lf 10805780629) (lf 963865983540641820) (lf 10805780629) (lf 10805780629)) (node (lf 174830805049390) (lf 1144039658134208602) (lf 174830805049390) (lf 174830805049390)) (node (lf 131407277777063) (lf 114358739402766) (lf 131407277777063) (lf 131407277777063)) (lf 3178809)) (node (node (lf 10773132748219717271556) (lf 1144039658134208540) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399365) (lf 1022435872601735188) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 127553416003606) (lf 7584194637) (lf 7584194637)) (lf 3228009))) (node (node (node (lf 1253511) (lf 1080959577006932014) (lf 1253511) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 918836583800078394) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564352149) (lf 1022435875017654328) (lf 14564352149) (lf 14564352149)) (node (lf 16980549861) (lf 114361826410556) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 1026938371710943318) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 1008923970718318670) (lf 12416508055) (lf 12416508055)) (node (lf 17114587351) (lf 87970325725196) (lf 17114587351) (lf 17114587351)) (lf 3227913)) (node (node (lf 102264984453258) (lf 1144013269854748700) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 9298194966416557129828) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 6936696429023057936404) (lf 7047258185) (lf 7047258185)) (lf 3195205)) (node (node (lf 11745419427) (lf 8855274920576303972398) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 15234940950) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 90170691190816) (lf 8523751535) (lf 8523751535)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 9372080992216517935150) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 1022425977802244128) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 8560036937906308562980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11476770955) (lf 1144013269854748679) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 8855401027962940342330) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 16845946950) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862825560) (lf 8560262135479863541828) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12147925139) (lf 1026943867054456837) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 1144046255204073550) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 81373390077966) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326229)) (node (node (lf 14966513807) (lf 6040436764) (lf 14966513807) (lf 14966513807)) (node (lf 56630687948871) (lf 1022431474018287628) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 108861583835156) (lf 893003) (lf 893003)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 123151744991237) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 98962086936628) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192721) (lf 1022431475628900388) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 999907980068044838) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 1144016568860000314) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466515) (lf 8855473085556978401338) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 127558584352872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756220) (lf 127557845188696) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214797335) (lf 1080990363332509798) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 9371981935014948159574) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 8560081961807954444302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309861)) (node (node (lf 1319057) (lf 126450683035676) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 15234875406) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 990893083158052886) (lf 2056431) (lf 2056431)) (lf 3473761))) (node (node (node (lf 1237127) (lf 837765197128482862) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000844) (lf 1080962874132348980) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1080987069898621072) (lf 1022418282294476848) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056371) (lf 103366441533496) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 125351037091845) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 1080976068271882316) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 7231790286609372577804) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 140204511772910)) (node (node (lf 14563942553) (lf 1080959575597105180) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 1135039055815114842) (lf 12416589985) (lf 12416589985)) (node (lf 135805189808295) (lf 14899331086) (lf 135805189808295) (lf 135805189808295)) (lf 3309881)) (node (node (lf 12148088997) (lf 1135039055815114780) (lf 12148088997) (lf 12148088997)) (node (lf 15638077641) (lf 15234924564) (lf 15638077641) (lf 15638077641)) (node (lf 16175177957) (lf 990888685379911706) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 1253509) (lf 1144009971924451374) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 8486421110491804434490) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832836757) (lf 1022431477239513148) (lf 14832836757) (lf 14832836757)) (node (lf 16443547829) (lf 1044957171957956668) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 1135024762163740677) (lf 1812127763) (lf 1812127763)) (node (lf 16577257623) (lf 1144031961552699470) (lf 16577257623) (lf 16577257623)) (node (lf 193520556769360) (lf 96766418878476) (lf 193520556769360) (lf 193520556769360)) (lf 3178765)) (node (node (lf 15944730714125) (lf 102260621656092) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953832472922519257092) (lf 9372081021903331885156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807456308923179341512744) (lf 87970862596116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342661)) (node (node (lf 1384489) (lf 963865983540903982) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1022408385213284378) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 990888685782564896) (lf 7449927759) (lf 7449927759)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 95666437472284) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 837768492777685044) (lf 15637881001) (lf 15637881001)) (node (lf 12322920480632667160590) (lf 124809469231136) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057660081) (lf 103365099356196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624270987) (lf 963872583899070522) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 1035930175722438714) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 1044959922079203408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693418338057388088) (lf 14765572166) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1252013892092182534) (lf 1035951068658057312) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 94905178124558541550600218) (lf 1035945568885227606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811075) (lf 7674566188674247294990) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 122056529363086) (lf 131948912164892) (lf 122056529363086) (lf 122056529363086)) (node (lf 98531217821735768226848774) (lf 15234859020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 14765162516) (lf 909387) (lf 909387)) (lf 3227993))) (node (node (node (lf 303109) (lf 125353251864604) (lf 303109) (lf 303109)) (node (lf 12684976269) (lf 1080962874132250676) (lf 12684976269) (lf 12684976269)) (node (lf 101553901350691461164236816) (lf 124809469263908) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 101166881374256) (lf 679987) (lf 679987))) (node (node (lf 11745239183) (lf 112159112249420) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 9372026955618059157562) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 15571116136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548161054703836)) (node (node (lf 3825410069) (lf 1135039056419192944) (lf 3825410069) (lf 3825410069)) (node (lf 1548475) (lf 1026943867054456922) (lf 1548475) (lf 1548475)) (node (lf 9003074083391570215076) (lf 8560136005003482988558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863)) (node (node (lf 1335331) (lf 1026943867054456860) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 7305793441184017317910) (lf 1859755) (lf 1859755)) (lf 3391845))) (node (node (node (lf 139269) (lf 95662746484743) (lf 139269) (lf 139269)) (node (lf 26941189349415) (lf 9298167918430513791028) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151171) (lf 124809335144496) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 1044957171689521208) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 131950321729614) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 9298167931624653324364) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 5903651734897633214476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162371)) (node (node (lf 32437539397651) (lf 98961281417244) (lf 32437539397651) (lf 32437539397651)) (node (lf 12617908384) (lf 8855464099248444571744) (lf 12617908384) (lf 12617908384)) (node (lf 9076870067985174806694) (lf 7969669061156398088212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506491)) (node (node (lf 1368103) (lf 8264952088618760306734) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 120956614328346) (lf 16980484325) (lf 16980484325)) (lf 3457393))) (node (node (node (lf 1384593) (lf 98964972617780) (lf 1384593) (lf 1384593)) (node (lf 1071953480082866342) (lf 963872580610670650) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832672917) (lf 16845865020) (lf 14832672917) (lf 14832672917)) (node (lf 974935) (lf 13959299134) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 1144031961552699399) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 138546787336270) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1585320401054597152) (lf 122055186432012) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326221)) (node (node (lf 33537319477269) (lf 1080966172666970140) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931139) (lf 9372081028500401651824) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404841) (lf 8560027921910960783380) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 7046766631) (lf 1144009971320078382) (lf 7046766631) (lf 7046766631)) (node (lf 130306960662733) (lf 1022431474957811738) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 10737926176) (lf 16175194343) (lf 16175194343)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1008901980485795886) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1022407286104293408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 990906277968871456) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379454317793767374980) (lf 1026919680013271092) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1080966172667134010) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 15235317828) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783959) (lf 990900782826569796) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 126452763508826) (lf 12013756563) (lf 12013756563)) (node (lf 3825639449) (lf 1144037459110920270) (lf 3825639449) (lf 3825639449)) (node (lf 123710025179297) (lf 114358605185036) (lf 123710025179297) (lf 123710025179297)) (lf 3293455)) (node (node (lf 14966595739) (lf 112156226453532) (lf 14966595739) (lf 14966595739)) (node (lf 15369576645) (lf 1022405085738827788) (lf 15369576645) (lf 15369576645)) (node (lf 8855486620552901755048) (lf 8560117993903508357140) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207))) (node (node (node (lf 1335431) (lf 102263641554972) (lf 1335431) (lf 1335431)) (node (lf 1433771) (lf 9371783757939645825076) (lf 1433771) (lf 1433771)) (node (lf 62127843434569) (lf 1022408385884373028) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919390896) (lf 14765293604) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000833945388945089052676) (lf 1026922978682372154) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 8486511182484352008250) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 124809469689944) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 118761215164496) (lf 1007675) (lf 1007675))) (node (node (lf 14429659287) (lf 1035953267547095140) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450858) (lf 8486511197877514797142) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 53328528777233) (lf 1026938369496236060) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035937878814244998) (lf 1022413881966198798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133264657432618) (lf 6789122477532624715798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))) (node (node (node (lf 1613957) (lf 138547391594524) (lf 1613957) (lf 1613957)) (node (lf 15906250893) (lf 8486466143189543338036) (lf 15906250893) (lf 15906250893)) (node (lf 132505178579089) (lf 1022420480646676518) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 107763951239216) (lf 2007251) (lf 2007251))) (node (node (lf 2214731791) (lf 1080976069681348684) (lf 2214731791) (lf 2214731791)) (node (lf 93089501971846011145191444) (lf 1135019264605536332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210438467608) (lf 990869992742436876) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1720444884832141422)) (node (node (lf 10268893333) (lf 837765192095219740) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 1035953265466703962) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 107761669537806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309873)) (node (node (lf 8338730055520019054755) (lf 1035953265466703900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1130511268542185492) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 118757322850326) (lf 1941613) (lf 1941613)) (lf 3424615))) (node (node (node (lf 598057) (lf 1008901983103090734) (lf 598057) (lf 598057)) (node (lf 34637770743823) (lf 9298239976024551850036) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134419) (lf 1022420481854636088) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 107764756545596) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879587985) (lf 139646433083399) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 9372026965513663807564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202833862871) (lf 6936696424625011425292) (lf 140202833862871) (lf 140202833862871)) (lf 3383707)) (node (node (lf 10404224881745549475850) (lf 1035926877187244060) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 9372026976508780085344) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243881) (lf 84672327663636) (lf 62129454243881) (lf 62129454243881)) (lf 3350935)) (node (node (lf 11342766243) (lf 8264979110216524578862) (lf 11342766243) (lf 11342766243)) (node (lf 13758980235) (lf 138003474464790) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 127553684439066) (lf 1941709) (lf 1941709)) (lf 3473779)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 9298167915131978907694) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 1022420480244023328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 14899478560) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812062219) (lf 1135006071070359604) (lf 1812062219) (lf 1812062219)) (node (lf 1369155862660448272) (lf 8265105217603160948794) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 48934106587207) (lf 124809469542470) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023639) (lf 999913479639531588) (lf 2023639) (lf 2023639))) (node (node (lf 83417800140907063963435012) (lf 139646433181701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515673) (lf 1080990361923141710) (lf 1515673) (lf 1515673)) (node (lf 123709890896033) (lf 127552744914956) (lf 123709890896033) (lf 123709890896033)) (lf 3227925)) (node (node (lf 10403111055) (lf 1135019264605519900) (lf 10403111055) (lf 10403111055)) (node (lf 56630151028807) (lf 1022418279878557708) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 9932619796) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 1335443) (lf 117653515763719) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 8855355988668131672116) (lf 11745452195) (lf 11745452195)) (node (lf 53331750395977) (lf 124805576114212) (lf 53331750395977) (lf 53331750395977)) (node (lf 958547) (lf 96768163708966) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 1080966174210916410) (lf 13758505101) (lf 13758505101)) (node (lf 12550840499) (lf 8486529196882861523002) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 1802339) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 127557308317776) (lf 2072701) (lf 2072701))) (node (node (lf 1761431) (lf 1135032459349426276) (lf 1761431) (lf 1761431)) (node (lf 1126002723126591642) (lf 8486529212276024311894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076771388835266596) (lf 91268994875406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 1297089471455625232) (lf 1144031961552699420) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646665) (lf 1022435872199081998) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 90170020102166) (lf 1941707) (lf 1941707)) (lf 3375457))) (node (node (node (lf 319495) (lf 810743599364210734) (lf 319495) (lf 319495)) (node (lf 846773498378748044) (lf 1008905279020679220) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1008921229187940496) (lf 1022435873809694758) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 14765391920) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 117656804573262) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 9298122895628379537484) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 5903624713299868942348) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529086)) (node (node (lf 12416393365) (lf 95663551791132) (lf 12416393365) (lf 12416393365)) (node (lf 12685090993) (lf 1080990361923141722) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288199) (lf 990910674807488526) (lf 135805324288199) (lf 135805324288199)) (lf 3211577)) (node (node (lf 10773348921001831055364) (lf 1080990361923141660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270277) (lf 138003474448404) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 6936696432321592819738) (lf 8389501029) (lf 8389501029)) (lf 3342697))) (node (node (node (lf 1384583) (lf 1135002772535476270) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 7896125300132025040954) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832787605) (lf 138003474743352) (lf 14832787605) (lf 14832787605)) (node (lf 2072821) (lf 118759872987196) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 1035945568885194830) (lf 16577405095) (lf 16577405095)) (node (lf 139653010940118) (lf 90169349013516) (lf 139653010940118) (lf 139653010940118)) (lf 3260681)) (node (node (lf 18143888236565) (lf 918836583665713180) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 9371981942711529554020) (lf 14161600707) (lf 14161600707)) (node (lf 7047258153) (lf 720657308400746516) (lf 7047258153) (lf 7047258153)) (lf 3227973)) (node (node (lf 15503515811) (lf 9297996778346138517550) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 16845553686) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 7231871362397781671968) (lf 7584211023) (lf 7584211023)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 7527109350565335220276) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 1022431475360464928) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312604388730732592) (lf 990888686051000356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624254603) (lf 918836587625283642) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 9298122885732774887482) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 1022435876628267088) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1693418338862825528) (lf 14899773508) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12147957909) (lf 1026943869269082208) (lf 12147957909) (lf 12147957909)) (node (lf 34638710399027) (lf 1144052852273938510) (lf 34638710399027) (lf 34638710399027)) (node (lf 1013431976446263456) (lf 82472901722126) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162391)) (node (node (lf 87971266216078) (lf 123151745400860) (lf 87971266216078) (lf 87971266216078)) (node (lf 98530627489893313900199942) (lf 1022435872064864268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 990906277163565076) (lf 892971) (lf 892971)) (lf 3473751))) (node (node (node (lf 1089541) (lf 123151744991239) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 1008905279020580916) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 936838890701586468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 14899527718) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 1144016568994218042) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 9298194943326812946490) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1818723) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 1818844) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825410071) (lf 1080990363466727526) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 9298239994716249522262) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041039229092) (lf 96766553096206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407)) (node (node (lf 1843361) (lf 131948912263196) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 16845488142) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 101165136543766) (lf 1958091) (lf 1958091)) (lf 3490145))) (node (node (node (lf 1368199) (lf 837765192095219719) (lf 1368199) (lf 1368199)) (node (lf 1062952877562298508) (lf 1135006070466101300) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8855446076609772716176) (lf 1022425978875985968) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 990906279579484216) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 125353251864654) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 1135019264605634636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547387064394) (lf 990873291277369356) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 140204511772894)) (node (node (lf 14564139161) (lf 1135002771930857500) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 1144046255204073562) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394310) (lf 127552879132686) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 15369314469) (lf 1144046255204073500) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 1022401787874983958) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 96767358402586) (lf 16980517101) (lf 16980517101)) (lf 3375473))) (node (node (node (lf 1384581) (lf 837768495663366196) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 8855355991966666555450) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 124809469460540) (lf 16443449541) (lf 16443449541)) (node (lf 2007221) (lf 14899707964) (lf 2007221) (lf 2007221))) (node (node (lf 3422740499) (lf 1135024762768031830) (lf 3422740499) (lf 3422740499)) (node (lf 101167016493206) (lf 123151745499214) (lf 101167016493206) (lf 101167016493206)) (node (lf 193520556769312) (lf 990893082486964236) (lf 193520556769312) (lf 193520556769312)) (lf 3195149)) (node (node (lf 33537051025429) (lf 1008908577555300380) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 9298240003512342544486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 6789140490831622602772) (lf 132506789404901) (lf 132506789404901)) (lf 3162439)) (node (node (lf 2751782949) (lf 95663552053294) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 1022418280818081818) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 96767761055776) (lf 8523735119) (lf 8523735119)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 95666571690012) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8264979113515059462196) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1044959918857977888) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 936838887815757860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476885643) (lf 102263507599418) (lf 11476885643) (lf 11476885643)) (node (lf 1450129) (lf 1080966172667232314) (lf 1450129) (lf 1450129)) (node (lf 122610110882003) (lf 13959454800) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693417238545760312) (lf 14899789894) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10256777027746147745798) (lf 1080987064797626464) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1080981565830021206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 990879888481452046) (lf 1876195) (lf 1876195)) (lf 3293463)) (node (node (lf 122056529330318) (lf 138546787237916) (lf 122056529330318) (lf 122056529330318)) (node (lf 118210990497987) (lf 1022398488803180558) (lf 118210990497987) (lf 118210990497987)) (node (lf 909355) (lf 1044957169273602068) (lf 909355) (lf 909355)) (lf 3277145))) (node (node (node (lf 565253) (lf 125353386082332) (lf 565253) (lf 565253)) (node (lf 12685025445) (lf 1135006070466002996) (lf 12685025445) (lf 12685025445)) (node (lf 123709085556937) (lf 1044959919126413348) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 103365904662576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11745222795) (lf 1008918475643289676) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 9372080998813587701818) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 16846225512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703804)) (node (node (lf 5972893717) (lf 1144046255673950320) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 1035951066443415642) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 103363622961166) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 2617548835) (lf 1035951066443415580) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 107762206408726) (lf 2056395) (lf 2056395)) (lf 3424613))) (node (node (node (lf 204817) (lf 95666571952174) (lf 204817) (lf 204817)) (node (lf 26941189349391) (lf 8486529193584326639668) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 124809469362224) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 14899675192) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 131950455947342) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 9371954907919625748556) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 6936669403027247153164) (lf 15101305037) (lf 15101305037)) (lf 3195139)) (node (node (lf 50029725442067) (lf 963869282075574300) (lf 50029725442067) (lf 50029725442067)) (node (lf 12349472928) (lf 9298185957018279116896) (lf 12349472928) (lf 12349472928)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 10846892702916925472774) (lf 7527109347266800336942) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 1022418280549646358) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 114359544709146) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 1646737) (lf 98961281417223) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 102260621819962) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443482261) (lf 114355853721662) (lf 16443482261) (lf 16443482261)) (node (lf 8523800679) (lf 14496235582) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 123154228576346) (lf 14161191059) (lf 14161191059)) (node (lf 135252279607446) (lf 139646433181774) (lf 135252279607446) (lf 135252279607446)) (node (lf 123710025212121) (lf 9395748876) (lf 123710025212121) (lf 123710025212121)) (lf 3162383)) (node (node (lf 33537319477261) (lf 1135009369000722460) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907840311491) (lf 1022395190134030348) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 90169885884436) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 3288670245) (lf 963865983809404974) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 1022435873004388378) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114734831) (lf 990899680899006496) (lf 17114734831) (lf 17114734831)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p27525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1040228293044e094a7fcc5b90c4d3fde0fb8c509fbf3f7c034432f84e20cba7fac5ff0da93fce15082529fe317f42ac46d389da1b4a3d0c7a1101a1ebc27a4fef8c020a6431147c78f8e1fcc3c447c18fbe1f02376c7eb0dda01a27f6c43b1f933f240344fcd80d23f340e64feb8f7e1fcc4014fe98292021a7f3c4a119753f9625084a7033d3f8e3cd87178ff21c5a073c15301cd1f8e40087e30c7d233e24988ce9fc306ac7e8cfd10e351c363fd870c9fbf3f3c375479d8f3a1fac7eec72903613cbe078811e8def3cbc37b4fdb8896021a7ecc05500ae0c027ebc66b0fcb1fcc3f2863e9fab1fac3ce4fd38e4a1bfe3fc86fe9fa31fac39447978d06125c3cb85429f9f1fec37b40e781ce021a7e6c72f0dd51bbe03486ef0f3d3f267e486ec9f971e747e4c7eb0f1d1cc63f58730926724c449980869f8f037c0434fc582ae021a7e1c2a7054a021a7e0c2930c020a02245c1ff0399120e241864709153efe1b7836909013c163558f049f7b1d7c3b487aa9f771aac34286030da93cfe3548f3e8f2b1fcc3ca478d8f721e327dcce970a5238a27dbc0eb010d3c0e35381631e053ed63b4875e9f670a4413e47c98fbe1f22405c5ad0b521a2436a46c990161d5c31bc6a30d9218dc18d4fb19df61ff27d7c611050e09f27d6c45b09ad3eae40087b08f0b1ff440687849e73146c79c4fa98cfe17cc3634fa7872a150a7b3c7b71ecd1afe2eb86be9f4b0f440434fa38e563e8637780688ea31fac3a84f9f842e162a3aac7ad0ea93e7622d84989f1f13247c74f9b8bb218827ccc6e70d8d3e5e2f686c68fa7180431345a78fa6169a369c5ff0da51b8e37187fe9e87108c30946e78d4a202c40786e70dc61ff43d18f430b2a1ada7acc6a507be174c7ac4f958dce1ff43594f939eda17127c8c389080d3dee35287b71ef63d9a7c3cf870f293e3e22f84b89ef71e8436386e70c5a3dea7c6c80d0f413d9e35284db09b216747b346cd8d461b323dbc6a11016203c37386e30ffa1e8c7c646e58dca1eda118c6ad04613e3626d84d90b2a18bc3584ec18d5a3b027c5c46108c600d27c4c12f033512f6347812f060112de25e864f096d3e1e3f988109f0b1a8c33f85f30d91151e28d85469f07084410585369efb175c7be4f818a4214940f94f7d8d5a0cfc7be47d18dce1f442d346b98d723dfe2d387fd101a1f4278ec5db1e3a094414981f29efb19bc35f47a98dca1ea27bdc7fd0d613de6356832e9eef174c7bac6a31ee21ac47b9c7fd0dce1e844058ee49ee30f842fb86a30c5a18bc363845309ad3dbe40087a29edb0f9c1f2803488a7114c3d14f6b82b63b127b4cf4710213d9e31a86c69ecb148c29280349ec71a0436347838fbe1e0a76ac22b067a3b527b0c6111ebf1ffc40087d89ebb3afc3eb4f198bce3c627adc3df0d463d6640786e30f46202c37387fd0d6218bc26b4f578bda3d5635186c89ea71ff47a8c6e710161b1a7a7c68f025e0bea7a6cf3b10153d2e17d8f498cb612fa7a3c7f30f8d09ae110826a9e730e542a347978f921f7c3cb46cf8d9e3ce41354f4585420942777ceef0d9d3d0e35284d70c5e1ad27a0c5970b4a184c12f841a8d8f1a8c3634f3f89c219bc35e4f3d8f423cee40687fc8e7f1f7c39f4f398e7e1f7c40946ef8faa1bba79bc2b50cba041417d4f3586d20e9a799c045041607040ed41ad827603cc08781ad1e631c34797c7fb0e4d3cb606681a881ff03fc07e865c9e570ab417d4f2980860ab415a81189d7b1a3475e4e0987860efc7044f278086053c0434f258a42154c2e24f238cee0b8a790c505089d3c7e02b8227045207ca78ec20d0416094278dc36d07493c66356822b0b8937ae10382031bd53c5e02b820f010d3c5607d8118801f08141844001801e000410081cc9e2703ec0a781189e2312bc255865c9e1f0f1c22a4f0d80b20f2c0434f0b9c2218347054f098162179c128472f8ff61cba003c011000e000403483970dd21dde3fc8776887f10fc0434f078d421d5c3ae86e70dca1ff43d484d909b618bc2ca86b89e0b181c36a4f03863e18f426e4f018d52177433686be9dff0f54043475b8b22165c31f831b0fca1fcc3ad4efd898213da77dc80d0ead2c3e5878b4e9df3063c18044538dc6203a226c44d00fe114a77bc12f03413bd621083dd07e13b7621084f89d8b1ab4115833d06552c3e5bc89cf1d8a2ad45878331066e2ddc5b5c6a90cde3b72587cb0f0dce1ff45b54ef386060d5a5b5cb6b1dda2dda5b5c6a316d53bc61a083569ddf3b4c18e4ec596f22c3c37387fd1d9a3b145bb4ecd8cde0ac4356833f1d9a1afa776c6a90bca19bc1a286be961f202c3d08b0e9dd704bc25c45358a3e14d2774c71b0fd61c0a773c68f0cb92c3e5878ee58d4617dc1f086c70c6a135a771cebf0f5d3b8615783269dbf1aa476ec5e50d7d3b163518ec516d71ad435b865f0cd2199c2e385d314c62dac5718edb83b23b6628f83890a793b5e1158ed58d5a0ac41934ed3901e1d6640087589da30aac18d4ecf8d521afa118c2b104620c9a766c5b1064d3b2e21084f49d931aa42f286c29d8f0f442c54ec584561ab41988327055e273c19c8a629d871a8c3d087a30dce1b8c3fe880f0d62163c3634ec185620ca236cc6ab0db13afe406880a9d7b148430281f10ab916161ee8395082d160e2c180850b09) (q (ReplayFast.packedGroup 6 0x288a858c07f071542be22f8484a15b0df424050ab80f6115a854c1d9214f178429e50a58b2a1ac2851cee309ed428611583269f930abc32e4439878208247e48438a13f19e4330908aa13b203c84dc6e30d6142662e786670d61425e1159090a12b08d411b8f8aa1270744128509186763b82847c685211b180c36d508b9d86135c2ca859d1ea61ac2844c7b10f5e421e3718ebf0d62163c3635085871a125a841c55f071a155a840c4c10d2941fe7a686b2a0fb0da41d2507ba06a10847d688068c7f1e6431f50798c061a141e483d70aad41de7058e05082a348283acf6f09ad41ce19c86b2a0e30dd43b38068a0df177433686bca0db198c295506b8ff21a54834c7b90fd9419e2af8694870b177c1c28534a0cb1f8c407506386060b82830c7a90c7d40ee2ee903aa0bf1b8c3f746b987ba1ae282ec21d0b15416e24b87950f4941663a386eaa0af07f43765055829e0462829d04709b540c62ef9030a0a3147c1c48487209f03fc08c504d8dd61d1c146504b83b20b82784cf091d7541263b68374a08f3cf4359504587121202821c6df0e01410608f903f8e2e1b8281ec6730a6940ee3368534a073137c1c4845f099219cc2404f918bbe137c7c84297852e0a5404350378c0e1b6281ac5d30d6140ce2ef867320630e2429a502f9e7a1ad22c2c4210b0940b62ee8f3ea03b198480dc5d31f56405679e86b0a00f3ec418e50038f161e9a7f6c5e309c61af27d6c6e509e93eae22d8fa787be135a35cc6a104420cdc35c4f5b8436161a7a0c3e109ad3cbe14f829b010d0a3e3758747051d3c862618694864308841904f1d8436162a3c4c7890f2a125a784ce5f0d263aca781c36907513b462b186949c6701447f64dcf8bf63d02367c6a30d9d337e28f9014901b0ad47d547978a361e5a400c3df1e051fee02b8f1c835b05bc0d6475b80823c222c9c5930eb51fe63418fa68fe7172c7ad45858bea16121f9c3f320391fc628d901a8fd71a3c719432f8d5a0cba3f4c17d19bd1f9e3538ed08fc3013479746d38d561b4a3efc5db200d1f762ed900281cf086407347d58d46373a3e6c6a51f59122e01e848a8f870f4c790431d8d4e0c72295c5190a55043e01d810e8a87146c2a141cf807a073a0e6c03d03990dde01f837686eb00fc1ba4379807e0de2054c0390151029601c80a4814f00e405340ab807202aa08fc04d023d048e026812282430134090411d809a0472089c03b022502d602580b48173012c05c40b7809602da0f0c04f03c1078e02781e283bf013c0ef437b807e0dea0f2c04f03c9044601d8110873301441cc439b80a20e6a1cbc051072d0e76028839c8d971a8c36545458a3615123dec8010f791bc640686f08f7320343e14793901a1e4a00cc7d500311dc63ea87708e671f5439946fb8faa1bea382c7d50e091df63ea877c8ef71fac3e6476f8fd61dba39dc7eb0e751c6e3f5871a8e1f1fac38747698fd61dea3a5c7690e951e663dc87988b4f1f7c2d347cf8fbe1f723dfc7f30fe11d263f987488eeb1fcc3df47678ece1dd23d6c7670f9d1e463b387908f031d9c3c047658f5a1d923a3c7ad0e8d1cf63d6873c8e6b1eb439a46df8ff61b7a3b6c7fb0ed91c8e3fd87228dbb1fe436e47618ff21d8239bc7f90e6d18fe3f4863e8de71f9c31f46f18fc218fa034c6f300d11bae37880688dd31bac03446e18dd201a200cc6e100311b7e36f80189ddf0d1c2fc86a302c60884777475f8ebe1da440b8f548f47203c40087a309b90c6e353831a86431a9c190431f8d4e0c7a358c6a10d611ade35086b689b71a9426d44d78d4a135a26cc6a509b1137635284dc8a5b1464296452f8a3214ba80cc0592031403e291900e9feb1aac7fa4ff18a423fc2800c5d920013f061138fc08d7f1aa435f4f838a3e3e0a79ac0591e6940ae2fb8f629dc31ab47704f1b80b23c6a789c0431e253c560218f1483e7015c0f943a980b20ea21d6c05907590e9e02c83a6874b01641d243ab80b20eaa36bc6ab0dad1b5635586d48db71aac36d40b1808202c20e3c525038d0dc629183708233010c08c40c180a603022aec5210ab914de28f85368a77147c29d455b8a42156a2acc5210ab1155e290855683b701140ed438b808e0e2a193c6ad064d0ca6356832886571ab4195432d8d5a0cb229cc51f0a7114f628f853c8d871aa436146c18d521b0235ec6a90d79405e3509016804f01140134ffb8bb63fea7c0c0571f011b7636e80189fdb035c1d98feca05302742e250279ca639343498e3ca04b0ea4291836f0cb9408e32e810b203d11962328467006940866fd8e6d09e639ba80fc5bd0b76028c7b2501d8a02113a80dc5f30a8940661b683a6a02f1a943518b58a02b14942de81db04a53bae1ee8421083538ce2748eea9a87350c1318e32a027375c0b88cf4a023117c243500f87920f3c1b8500d82de05ec6704fab9fb200bc08081f30601009e037802703b51d5e35087568f773afc3dd44fd89fa1ffe7d587fea01706dc1af500980820114198900785420962364c6a10d91401633385cf0d671a843595003854208ac12950018082011c22184109fff05d45f846b58d421ad2768c2211da13ff66ba8f9599da05d46e94f3b8bfa188a6e7c45b09b11b263598f3b0d911e2e3ef878a99cf337c67381751b9d337e0b7817b19bd1d5e7ca87569ff7) (ReplayFast.packedGroup 6 0x44fc7998d27176a2edc0288d49095a155444485511aae0bcc32e846b08da12ca444c0511a92013c69784ad0aa2355c2aa913f176e2ed4324867305da3ccc69d8d270d263544235847b0967351c2598d14895b44fc0278d2f00a2352402a8bb7176a0bd417982ed1a76222425384ad1aa219cc9029206911334ec0278d2f00a235247818d47204a19cc7998d27240a355c34985291aa2222423d9202a40b0844902502580a2352469d8bb7204a0f241e592071aa148262f08534a40f1a4c6ab520587961622901c2c31a2947fe07c8118a27f013c69780511a922edc5da8677227e47fc33b804f1a5e01446a48bb7176a0bd4179865d08c20e92900c33b1d8147fe0288d490796355c1e48d51009e34bc17686931a7547f63b8879e89670b0c2948888895b12b4259865ca27f12b4259913e9fdb19bc7f6512b88b644aa158c2b10d1a0bea15bc2b7046a0c9a8fdc14d023147e629e82170a6947de2f38256a3eb054478a519f8cc6467a8f9c0e301d6102a30ec61d0c3617128f8c05500a606828f7c45b09b93d467a887eca3db173c2b19062a3d7121c2018484a1eb117c87a51e98d02116c8455047a08e3eaa8f3d07f0d8d18ae22d8f3c8c5318ac2d48628a3cb176422186208ff3146c3fc50b7823642da8f1c5ff21f13cf63588f3d1e81478633e84c323bf1ac48eed05f0d2943de0ad90f6a3b7157c2b5903312a541ae2f7851b0aca41aa3dcc7b90ff9476640287cf0c1d3f763768fdca3af0f7420b51d58ad61a528e9c2bf0a5947460ad84d8a39f10a41f08416a39b3afc7d44ed98ce63b628e5c67503b247261a082e0a337466c29651c7a36e255a8e2c2ad23871a3c17d46c189c61b028e0c695237f41a42a151bd8d2e46ee3df87da9e7f175c79f51b98aee17f431046f38b4e1bca8dbc5e51e7d46d61ca902b10261e2c20b47eb88be1faa8d9cf4123631ea440386b6a35b3cf426c51a9a35a46a28d7c6ab0d12451a8d6c665128a0d0c3318f0112a546ae2f685cd0862183a8d4c66112ad469e2af9032a31f17b433c856b231d3b263378ec8a31f463c7aa4edb8bce3b6a8d2c37d06e1418e40988110f821efc29686970392418a8ccd1991025468e0ec85e104a11ef63de87d8a25b44b440851a18ad614b48cd8696a33f15ac295519d8b961984358519b8f7a1fba3f9c5ed0fe61b1a8ccc7cf0c21465e2e586b0a32b19a419a86b2a3273d74363519187121222861c5e12185463e7ae860e839b031c0d4410585860732081c105020619728c6c015001a105405b839723171e0438451898c0a09f2089c0f1022510462d485b70815102620885af0811461e20283f70b89461608783090eaa1c4a8c1c3b106ca044438a8374a30309e486c41e18a8207828bfc5e10a6d45f638b811ca2f700e406886e0a2f3152c1d35177819a00e402680f10dd21c348bac17b022145ce079816f0221019e033806500c21e763ce84c6a2e30f5c2c4853d0b1617542c4516f8a16189a8b6c3cb0aa20e9a390c7810e4145ae2798eb28dfb1d9c37e51698b16459e04084d4a2cb03ac22b516380f613528b0c3ff08ad457e0728454a2bb19043278484a2b716a42db840ca1b3179c86c47158ece1c528acc15509a9455e3068ebaa2ab021403e8454a2a715841bb4f618b963d828a8c3b70dd9453e34486d69e931a3c0978f4909794536346860503e21562200c3f50802171217fc201007a013409b8fa085ef0bfc32882f688ef0874878446b88d611dc32e4323820e024c191816ca297041c32e514981e204428a3c2ad0cb9070e0e181daa28b0b5408c42df842e00bc07f82df0a62076a8a1c10f2283003405242eb85e20bac32e513f85e6197289ec093016144ee39a8712a273022c05b80a70e033f3c3805137821e441c08f5135856a00d288fd11f0e0518de75f8efb0c6d44ce32c864d05f944c67aa8ed39da60c6a897c21303b53d867b086b09f4b011c7d24bc7807600fc5e3512d8f7e1a5a895c67d0986125a894cfeb0a55449e07a811ca24b03240638df2a247023c05b512181aa032c68d4e45877e0ee4722511f8e36047288ec03b007e00f46bc511b8d1a157288cc3bf1939445e0df81e2a22b19ec33086970fea1fbc3e486e30a86163c359511388ca12e2888c65b09713c0e1e28f02a21f1efc408510d837e0732885c6ad05623b9a884cf4d0d6d441e3868718a20b17e47aa42cb8e920b2a881c2b105f544061018fa0a1ff198435a50f7856243dc87c432b86520cac32885b90da91bee37d8710a1fb07c418050fb8ba61ada87cc6890da943de2dc8f78a19f19e486750f58cee1972879c5e521c51b3e2fc86cea1e30f5c2c6509f88b6427a877c30b055a3c8a3f3c3350fcd43b62fc86cca1d70c2c1ad50e9867a4282873c6891e09439633d87e48ce319c41a18ecea1c70d1476750e1856607ca86fc597063d43761138254a1b7089c14050d9844e171286bc3e10bf6107286ac3230cb9434e22984daa1a319a481a504b8cea412a867c6b11e9a1b2a866c5a109ad432e0488034a193181c36d50c785220d72839c66920e5411e2e99046a18b19a4761cec31ecd430e0ec8536a18308dc1954edb8ce63b6a85fc339217b19a435a50bb8de21ff27d1cfa3035142e63768702a16f0e3424d50b58cc240d2859d0331691288e5118a6706662aea511c339066e))) (q (q (ReplayFast.packedGroup 6 0xf9c980523f8a224af28cfc5c9233d46e62d59276a2f305c49335125879645e23fcc5f50ff144862ea91b8a153032c89247f181ae44823f0c67f0fe11d0609987e08da71a1c369428d81920a3491f8740928f3b544a344ad809612b2360c0d924a119d633a90a88bc7178c3604f35878a3cd286ec29321b94cbe77d831aa65b058c26d532b8b1e165c89851cb855a0c2c8e5508d89da42327e2c2191f894ca610d858ca64f19cc29d5325878e0eaa299c3d10a651bf61bd86fd01554c8e24980f5023d12ce25984c6a50f013409c86eca0530374060928720514c86104931f828a1bb298ec5db0c494c6e07283ff22794c6625084d4a62f16a42dc82509dff037c06040a184363bfa04fc0a1013e1712975c0e525d54c5606f844ea3fb47f41ba4fc98d5a3f228e4c3dd07dd458e15691c8a2470f1c1d3511fa24603d488f428380fe458a13dc2830b7209ea989c4eb09da2bb2361c5dd0d854c4611382910aaa095240bc8170d994c3e1488358a61b179c203530b900a1f04297530986163caa983c64905f53e962ec821b0c3e3e9420353058b964652981c66123cd4c06056822d01454bfe2fe85569fef03c47fb5149826645228a5c2b502150426084914aa5f7022c97d4ed98bbe3b62974c26925d14bf607e8f4ea5f7031405352f98476171200bc017039d4bde1de8fa0a5eb06fc0ef52f3807e0ee47d0523da47a029a978c3c9010d4bbe04792aca5cf00e406a8135009a4b9a91ad235161d4bb60288fdca5d70fec058526181ca4982974c54103c94b4e0b781aa9fbf05d404680d11fbe4b4a948c2c325214b9e7d082598e3a0472127c24f0b620962972c2bb06114b8e08f92e18e420e6a299c5330b1147f68fe84c6a5bf0f1c1d241af9fa206ba96ec67303b54b6e90481daa5b3038496bc40301614b5607080b0a5a703441f680a6a5a302340534fe1826a3f8408f52cf843a021a946c7550e3d3fde099928d1fed4b3604580c5016d4b2e39381b0a593024406c80b0a58f11b423d82eaa58b0f4c28884d4a2a301448a852c3803a009404352c18036008c04351439f9e450a95fc04d1f454af61e980e9089d4aee3f187c50a8d4ae600680a6a56f01441b29070a56b08742c45173827645ca959c2d91e25025604a80970b894ac601d81b10e4e1ca438686ed00120442957c26901694ab620a80b6a557098c05a523b807648ea954c97912ca0cd44e552a781160fb405442a38bb60a8a764c4e11d914a9622f84bea547010407080868ef30ec41b2839704ef0dd43b6877884e309c413b85c4a543124c08f529f81e60b0c087529d8102020c2a8858aa53707ec18445318a623cca94cc6eb252f1d5418452958e7a078a949c03d027201341e19100a5230804184528f805a0302946d10702214a2e3be8fa1000a0e5a944c455089e17642075287813609c4060528583563cc4088507d878a41f277fc0eb1dfd4a0e13981f300560302940c03f07763e82666c08f01691fa63f48ccd02e6334a5c8cb9102fe05cc5c2527f89262faa93ec0991ec949ee5ff84f317f949de2de9276978b2f146158c67058a2f0a5d6c0c7175949e62f2864521c549de12b912f04a949d63068c16a4e7195c3228373090d49c6160813d021d49be0998ff781e2047252fc51f0a42297c2b28a60984f309c7fb8c3ea21b0b14886526d828604ec5e6523b9f421c440884bf9a47606a25c8cbf902e22e42935cc6702fe2e3a934c0450082095a933c0cd011a0292897c51f0a4a44ba932c0d701922eb2931c4e307152f169318bc5057e2efa931c2c1058630b2930c3ff0161309e10181fd184d3f360df8fcca4bf497c0be81731775497e5e2816f17f1497606680d51729450e3869142a49b49345c8817b178949360be924ca4b7008c03580b0a4b3094492bc2db2471495664e84f31951494e128830b2471494604880c0a49f1914767524d82fe2e02621cc4318c207e46284c43840e07f4621521d87924872925cc9b09e6329a924cbcd09e62f2a5dccbc909262ee2923d2251979463e2e4918ea44b147c2909224a48b143c35e5243823e3f8e7f184c6a44b4894920c5650ad6271a8ffc0c51f41051e0a391fea47f1bfc05a523d8dee06aa91dd17d0e4948e628f8525240548de28f8521137e158c4de52358ac615945ae5233805202c2609c529182548c609a811ea45f034c147522d80a201345f0522b816200a408c52298c9a195c2908523074e12ea913ccbd19561a4c63952258a3e1484911c9cf0ac62722910c163243f116c26c42a38546189a90ec5210a4612841d4521b9f9e029290cccab194213cc611521787f248561e6838aa27f010c89f52138c9a196417d5211987e2f4c1618c70a41f13b41e9916308a94836034876706f5482e1e680e507f6115a8b0c0e522c1481e82c8288a40b03942275203842a076a5f4cc8f194e124c5f44e33882a38ca89fc0fb01263d92861cb9d02f62f52812c3e109b535461ea861f1a7703ac22a46c38cda1b0a693c5ed0d992ede33a90c2895b01342568d168ddf1bbc26348898dd61d5400745558b5216c414044b38efa1e7a256cbb5176e013c69780511a9212b42aa88890aa212cc6938d5105e611ac9044d27809e34bc1768d3b00a235242568551240d12ce0278d2f05da34ec0288d49095a15446ab84b30d263542259c04f1a5e) (ReplayFast.packedGroup 6 0x4fb22a3c67f0a8d511e1eb905c8ce3175c33851ed8cce47b2831c66320c5511603e858ca8871764311539d8aee40ca189d39d01ba067a188c3610c4e0c4418954418baa15dc34585fd0c4618842ab82a70742113aa1fc3d3089d4e3e342938ea87b110c31345a38f4a1eac3f28fb50b460c7a7d2c5d90c423e9431353179ede1f322eec5dd2715468e2b5943483b30a841a0867503b2468c98b87df045a4bac99a543b8f9e50d2a1cc5c9237715ac8ea91bb286950de3d884f4a86b17bc214860ea86717ac30754318ad6273281dc3730abe40ea9cac687272944de0789136a85f088418d4f438b9a3d0a9abc5ef08524d5a7f5cfeb0d6150b61b4838aa85719cc90454298bb63fbaa13c4290c2550962f6860ea3af10848eb54238ce640cc1c4855f21021202921c139248550862168416a83b19dc2408485070650729bec5d326f9507e8cf91d506e6130424051d58cc647529cfd39f280d507608b8086a837089c99e431386263f6aa0cc5e50ce1505e26184f4a82b0d0452b54138532402aa08c2270c020a4c13e540588865012a07c5650ff1463e218918ea69f058c9a7540d8dca3b2aa05c5f7147950262eb8feea80f17dc7aa54018bf25002a02c5d90fa5500e0bc8ceca80317dc4fd53ff888618a29fec57b0d1617f41d0855686ff11947b6837f00694fee995907ea7f317f434585770aad4fde2ed8622a7eb1d5c18d53cd8bfa4f329a8c56b26a1456e2d4915b081e0f3422a53f384323c9a9f8c5ed0bee2c0a9f7c05500a6065a165c2cb10054fb614893e0a7d7058c26c53e998fe169a9f3c34506b9420e1ee860f2106105a866c8030ffa1f947c690cca79b17549e653e587aa113a9f1c2210fa14f8611391a2a7bf19e47cb47d58faa4f762298f62a7b717b47b1409f813e05b29d3c6a50d8e20449d3880ea7b314842c18cbca5ab024c96a53d785560b329eac3471a4d1f4e14c87d2a7a705bc6cd5131868e17e41109130857b14b415e8696a7a31f943d284d6850b02cc14253cf855a0c2c17c423384660a129e6c5770c451f462fd83dd0fa14f2e0d1835ea6f70f849bd53c985420d729e3cfd102414f162dc8254a787176c129437fa6820dfc1b853c18bee1b1a9dfc5630fc14ef62ed8254a6c3146c9b045478be6151a9ddc3472209401e80386b4a7730aac9dbc221063d2d6e2b58b5aa76b087c7d750bb855642ec8ca53b3844e0a448c453ad8b92169a933c20d24cd28b69d68a2ca26b0acc89a53b19cde39e49d7c6931ca94eb652d8423146d4eae343865c85a30b4432e5019897e0f2480c46d98bfe1b629d4c2270bb60a4c99e53a78fca3dbc86653a59d7e349a7f8c68d1fe14e8e10581f2a74317b42e5907ea73f114c7a0539d833e066c04c80c0a737022c06280a8a643180499053998c8e12fa9cbce0d1b3a05ec685539589da1b5a9c9c4ed0db14e4604f935899bb060466e538f8c06155a9c6c6870c0e13b436d538b808e011429e53898382094a9c3c51b0bea0f842d35385825a119c08553838aee4532872c51b21c91d2e3a58808a703177c20543778a520dda9bfc3c10dd94df61ee85a68d73174c2fd86b8a6f717ec2d3455d80ae01642ae53798b86094a9bbd32710d137562f58dd4a6eb02140f95373838207ca9b8c5eb0aca19ec2a2536f9fa606aa91ec08d019a05c491e536d955e2edc510536b8aca19ec34b53698bde18429a6c51b2699071e15981c6a6cf1fd49b2c7c90ff14d8e33d8542a6c317d43e8535f89d23e229aec09302d94d6e0f882f8a66f453499b8ebca6b304240b653578b9215ac30753558eca1c7a9a9c4230c1d4d468cf87bd0c1d4d3e26e85a10fc94d3634187e4a697077418182f8a693180c3428558a68f16bc2e18256a68b0114020824e86d70dac1f4534387c213727a1c5ef1e8537562b2861096e32dc42b18b769b0336046ea817519e546862e491a09bb302540584d858b5216dc2034cf79b0a37640ba8cf6a68301641d18034841f083c0f951bfa37e1a5a8c4c1f1231143f634690fc96df15945b7533f84aa4b2413d533d84aa4b2486d533b80aa014c0cf4535a3f2162c29a4f839f0607ca99cc67b0bd615942a290690d2d3b1e29b8ec70a7941d67b1845b20ea203a99bc21d0796163299ac2a12667176c31350938452424a117c1f10d1a453417c855f06061a5a0e3c22f03da071a222c5cf0cce14b221fc445087d4cc62b5932fa25a349a8ccc5ed0b92349c2b591989f5f18148a681f10abe3eba991c7fd0b3e4cba990c2270bb6171298ccebd229a0f2c1d2505387be414a981c5a90c821b528ded1bd0c2141fe83f8f549fb711247ed4fb1a32a3ec43f3530186060d6295dc51b25754ac609d92b0a57f04d495f50518ce64142977c505263147f61dd91fca50b04ec94252b787624ada945c0512515461609e9184a0d71a0c83552e987864c827f0c0f51fc14b9e0fe92e8a5a719e498152c581ea4b9a955c08f25554af609a92d2a31b032c8c65177826a45da0e6c141039946d62fb91b4a2e308748b8516987ae45a266fc5ab19bd06b601d81aca55b04e499151638616458a94fc13d253d4a9e06592eea543032c956528382724a8293bc0cb254d44360fb910ca4cf03749415175827645d289cc0c5227107860fe81e0820b0804082508d8d0a4232299c2170a6549460aa92c487cf)) (q (ReplayFast.packedGroup 6 0x493e149829d1f0146162d5924e96f30b0c8c24b6f96f22dbc9ec4feb9fd614aaa48c5eb0bde2c42a47c147090d52366208c7305862f52a1dc2111f012dbe2b5851f0a422dbaa1bc60d18c54fe607c901ea4eb307c93a8c0aa68700348ba4b798a42147c2c18b78a4fb040493e4b798a3e2dcc2908b790ac632f28e6c3d70b0d46d61e984549f8f147c7e3510b87aa1b22871c5b10b72188a833c0cd027605ec0d44fc788be19cc8854fad8cfe17cc773c5cb23cd3ac625d838d0a8d372e22f84ba99df47343f64ab587a63f1a557d34328d522de2f685cb25a522be2e58f748a8f3ea47b48546914f383475884f31d511ede3db8fa891432e745ea817b18452276677817b1bd9226e1de903e85970b2c3594897a26a3b9a2ffc6611569125624a85ff00a6016444d88799d5a3a7c20a8d54892b17fc24a88a30a163ada24ac5ff098222bc44e8879112e016402a8dcb1d3e12544508fa71f1a1ebc453487990f23fb445948af8bfe1a3c55748a79d96226a43cc8a1113621e444b84f10bfe016426083e121c613d421488af1f5a22dc2fb90751eea3dc444e85cf114e4fe44548fa90cfe20443df906720653eb603680711f5a1352871c3e100b201543d887af1ede3afc7a087cd1dca116444e88b70d0e12fa43cc4c11136108443c4fad8d0e2abe22f948a90f321e4a1b45ff8bfe226a43ccf6f0dc63e9c3179034904f175c33790e28ceb0f748da45ff8bfe2abc45184c11f5a22cc330907b112e40cc1c4855f28761a543f786e3104e42fc33a8878a87719e433d88b70aba22a27d6c071114601ac012802320de3fb423a8897089e496c413816d0842341c6ef81751b313b4603684d48fef3eb43fb45ff914e13042ff88b30cce50ec40187fd0f7e3afca3588b70aba22a433d8ed0a8d717dc4f5543ba132229aa1cc80f0dc64262a06c5cf1f521584a1d88128bff2abca0688b70982228c453855d115201bc03885890cf63fb4a1c88af0bae17fca35540d8bee2abc45184c10cf23fb43638897281a20522aec6030d0a1572557c89b09d613a445b889d155e22823a5c33927f50b3619c90bf0e960b32a45c05500b212fa46fc8df11ba00d288ac5632229522634782b30cb94bc602c92f0a45f081491754879f1a3d9a142c1dd0509521635291b30c724dea86fcf35096d18c62fc8630a0e7437c83954838236077417b548189ce453a9a1c80f1ede4092980c28706624c027c2c45b26851f867c28f690fc151fe1e383a8a8fb0aac33493f4a6970d049a54f398d063ce2a3dc0b308394eb60f7911a9eff14649d64ed38a32173c7bf90048eaf1d5c18f46c98a42147c2c446318d9251ec3188ed2a8f73d5431686c8a61f0d04185930ea8f33eec0f953fb8b961aca7d9c2271f650e061c084889e7317d479c532b8ba641ca7d9c6071f651d7e0498034864318f431a83470ebe0c82991d32b27f64c8c3595477833602640cf54758cee011402182e4953b0ab454e5473892e3e741cc872102393f360278fcca8e3478c5aa4f9b8bfe3e6aa37c5630ff151b67af9434a38319f41ca85f523813c8633e8f20a6a717bc9a950dd8bb643729f1c6a727c551ae310862301d6113a82fd05f0d6d236e8a688daa383158c8e053538ad64d4a94bd2970e3d51a675685111c1d519e32f8649045d47962fe91e4a8cb17dc2fc89e0a8c70c2c1b0488981ae2222a30c67927be443c8ea53bd82c63d9a9b2c22126f50c462ed82a106820c429adc5890c514d2e1858358a59f15843fc51df8b9e3cf2896d3650f4d405640187bf100a1f2433d865f0c9219042a2934b0d2d2ae6324864126b52ade028804f0a8d2ad633d85cb0aca477a553c3c125312a761858f4e8ea71d4c18446d789d61b5a549c679225a4f7a542c3c9075129d615093bc9443174c31a862d202a3e9a4bdc6fb229110fe3398389081247e421f48ab87aa4b3a454c8a9153a2a141f08a20915322a455b8aa71e7e2ad44bd8a93153a453c55c85ed115629d4a2dc3df20e9288655b8aa712f62a4c2758ab914422a1255bca85156e25ec5498421153a4db67d58f8d0f5e505a55bca7511573fb4454d45b154e25ec54984c3156e516c5539461157225ec5498681115622a4a3184f509ee0354a3287ed0ffa426433086950d321ad42af83c1041205049b683391f455196a308ab912f62a4c3408f8d1d7e1b1c2ce87cd1539518e3309088a8c32adc330945b154e25ec54984c323c62a1455a945f8852172c27a87ff0d61516ea2d8ab928bb13ac8a74125824a0c3c17d545b950a2a744bd8a93155f0f84510c5f720e927ae33c86c692f725ec3f58aa692f74e5455c897b156e2a144f58a9d14423fb453a4a218cf219bc1f0945b156a0d1435f497ba72a2ae44f586790d8e203c371945d14ea198435885cf155e3b6c51090bf12f55176a2e9395157151765428f77153914de3398536a8b7173421886c71026203c40a87831ede1b941f884db09f205c44bd545788ce05b23f5c4c90fd54e4e238841093d717a4a2b89eb0bf24e4c55c5459805600bc0b65457a71a2ae42fb8a849f9b07dc7e65455811602d295ec0c7257a3f4c6665453829a3c52a28c4c320f5513e2809120a89b116c7a0544b82c64092a1ec5d928795126078923aa7b3147c9ec4377877a0dda955c0c9255546361d9918c839b05cc0e653ed8682) (ReplayFast.packedGroup 6 0x3a462b86f4991f04cc89b4c5780ae307e326865906012dbe2d985ab292a0d5431146f58cae19142428155008e1b6e36d8086851b022c14646db861a484a295c3cd0a22525c0c180550166011c80f812b22b1078e64394970166011c0f1805501f2060c80f41e3990e11e428f8523079a0e2c1f5949701d2148479a864d0cae12ec0f186f925f614ac5cc41e3990e11e42908f350cae193425d851f0a460f341c59497083e011c2d985ab0c8a1bd45f481e3248a110c36d8b6f0bee307a61ed4ad11dd307e4d389ad1356173c9a841e381d211546478b9903c6329a37ac4790a423cd432b864d09760f34074852b8a1211547fa84ee83c7031401c814d01d2012c2de85ab076a14ac94386f517be495c78b8bdb17ba06fc0f18c1104a5078e5ee873b24d6078a295c14d01d207d404380570a560a84621452b83ea1b2213fc5211e6a147c2918c15082a305c60e83cd242e525c1c58b8707d64bec37c870f04fe11e460c873b170e031401c804b0166382460f8c112982302c604826303f2077c37a81bf181a495c603427f8c9a16cc32b8645177a12148a4850517b2129465640b9919e02e4643851f0a4609fc1e6949707160faca6b9139172509fe64385211e6a147c643852b07a214842c480b30b6616f410d821118ae312c13f8263129514aea6b8c910b66147c2d58521133637ac4cc40b9919e321c28f85210a5602e461e8f5b193a266c4cc85611c6626727adc51f0a460f341c583eb22723d6a63bc13328911c1e39e8706987b147c29183d107160fac05991391eb62e542018c7710564a8c10d8211187a31641318c4c9eb7525c5ce4c3d8a3e148c1e8838b0b6616f45ca8403105631dc4a58c3d2545304628f85211eb51bd61da931e8173147c2908523182e0f3490b949707162e1c1f580390116031405386f90dea1bfc05c825b182250ec604826318163d6e30f8f5a98231c3c0258c1f076e382460c8479177a45245ec8c11181a04f410486ec98230bb46048269182138261db873b0096195c32284c125d212146069257180e080c9438bd905da30449738c088a57233c2958c871836147c29189991c12157c1e892631fd6267a704c5211336147c4cc8563183d14ae1c688cf190e14ac658864d0b66195c238847d0806528c4c19279133e382428184b50db626544c9909f16dd382620f89971c6610c44ce452b919e147c4cc9279133e199c2e78521133616f42d58e0906621acc40287c10a5614bc2b081c91fe62672704d279133e147c4cc85bd0b564c2c12b4deb8ac218844ce4c3d842209fa467cc8729b2233c5f88c3d1836525c60b80cb009611c423e8c1929462ef4704813f183e00ec0bb8c0f0492090c6058deb24ea0a3a61ecb871ffe11f460d48cfa9b2321c61e8cb108fa233aa71ccbd286e3282467cc871962535c46794e30b661934a728503195953965e881751731538ea6b84710c9a195c25a818b0975538632694df8b661b52a6bc5211e69233e6438cb1242e2ff42388bff0166011c32686570cb2194c3228bfb082a11f4a6b84bb2046233c5eb54d783163002a62c493248538ce2d985ab0c4131de02386570a3e148c041808100da01ec0aa8c77071530f664385211e6a536461e8c871962140c20194c4995b1b542774c77a83a195c3228383090a05349618118987b321ca4b8c01191e326ca6f8c7729ae2f4401d8cad08e2100ca518ca7196a04fc93c82490486139461e8c5f09e207fc3068e32a9bf05dca6b8bd09e8b16cc28f85ab0a42160c7a28626a92f147c29183cd292d5366a6c8cb8a9bb326c20a8c8e9fd7199c2e78feaa163147c2918093080642c496b54db80aa04043af54d9830e308aa51c6570a3e148c32283d12945535e23e8caca9ab1c0405244a78792129aa69c64d0cae015402c84baa197014c86554d184ca0a32a67c151299b0f4c26a54cb81f23d92a64c2bb028d531e32b86450901531693c84e4a6170724985547f8a42148ca3f475f8a4a148c020875ea52308341398f80a25f04f494842e38cb2191411f82e3225d530e0fd81dea98316cc2de82812875493e06380d3174d442e2d985ab249e442ca1d8622a21716ac7f787d30422442aa5fc6111ebe4feaa5ed47511250b2e0b782caa97705ec5c454b98e4a06a29fcc6590c8a51d417082e304824fe2a5bd4b514d6289c19b896ca96b52d419c8333157d52d64ec8335130149ae5ee8beb0a822f82633cc67181a05f4935913f17853e3e0a38f8ea96752c464554afa95e305288cd11907860f0464b5119a23232a290bc51f0a46485aa58cc9d0a823132a57cc090a82307aa56d4ad19794c2e2e7866726164262a56cc530a82324aa55ccbd190e14a46204c139826307a919d05509be48caa54c3d71e893ffe7ff94a582f605c45dd5495843a442a7a2c21b0d912dbea4a94a5043a2dbc185910b24723d142d985ab069e189aa52d49516de52942d985ab069e188aa52d49516de529491c8f458b7a16ac7a254a78b7a16ac12b54a586165252a51d1eb0715528616b8254a0bf417c34b549f842207ca7ffcfff177952761068f80a92b2dbca4a8b6f2937193432c82f90b66147c2d585210c4e188c1ea82110b1151f619a947ca9330f5499a549787f60e2a253c5210a46129c1d454958c9a196415282991f020be2609cc13180d524e2de85ab04a6)))) (q (q (q (ReplayFast.packedGroup 6 0x32c490b80b924aa2f4c0d8923905760b5c63c817d00ce2e6c21dd1432595019e40d8bd3017232c41718005190e485c92a81b124720b5c63c817d0a3e148c20182410716310c1e2806705da2b8a0d8c0610172321c6138deb187e096c0ff82ed18c22fac948926f17661c7495e8705180651548588b9a809332a41018c38800b321c658847d000a2f3405c926d05c62ebc0248c871962485c64b80d522322fdc5ff81b121622e5a0d8c0050172321c658921724da2f3464b80d5175e00ec6548c8d22a21ca40d88005190e32c490b911901721484925843b172e10f478184b108fa2f948bb9248887b0b8c21d8005172e321c65892172232012405c8c871962485c9258c9701aa11f4936924922ee2fdc5f2819124f510ee05c8c871962485c0028c9701aa0b8c88c851f0a4611f4201926d24920e2c03f83c500922fdc89e927a800b321c658921701721e6c05c800509e60b8c6438cb1242e44645d780490286147c291843b00761ba40348fcf0e1a1e0421e838b00fe30ac5fb927b092244f45ca4491991645d48bb801517c60e6c17694b2887b321c6589217017213cc1f58403172a05ec9a180a6887702e40028c871962485c23e9248873b1ba47e78436800b0b8c6438cb1242e44645d780490dea02e40a18303000a0fac23e843d08760e7437686ef0e5212445c08bb917a20644a5281aa892301240a18303073a1bbc5fb8c0518ae05ec5c98493170606445cc443b9962321c90b911905c62ebc291851f000a0fac23e843d0e1e0e2c03f80490dea02e40a1830321624b240588089087600ec5fb86ed17f62e8438192a08877050c28f8bc917762e7c20a92a70e061c247ea86ed0f22131c01e88d50876124434891a08e1f012405c8143190e485c6158bcb00761bba21ecc87242e02e45d692c924b900166438cb1242e02e43cd8cb1190e485c88c82e30dea2ebc00280490172050c181843d0e1e0e745ce86e91f9e10dc3b4847d17911da690b847d17962eec20a8b9f03262f42387cc87242e11f42018bcb179210549648b9e887b32c4643921722320b8c37a8baf009202e40a1803b00d21bb43c887290e1e2e7420186ef185610f4304856515c11c3e05c81b182f606c221bc17125a10e7601d803d007220645c0404998960bb491640058172050c6439217008e147c1ce8bc3185610dc3c787910e1e0124002847d179200ec8b9806917f6012c916927d175100163b49151000a0e642b1891509be2302615c0b90286321c90b8c8b00a2124c64d8be303222ff45fb847d17952fde0b78ff29787321c90b80b90f37030c5d6925d01224b5a1cec143098e1e6c3bb8bc301aa034c5d68c8b18b20e7494894b09787131c3cf8fa52516322a5d7d4d7190d1bd664385211e6a02e40a18c871962485c92a86f517363ffc64e80d52232324402880391fb91bd664880510172321c6589217193a035492a8143223211f45e9803b175d0b8e6438cb1242e446405c851f0a4638cc1718feb0dea32a464e8b9b24aa035423e840317a60e2c01d83c5192201445d7c6ef0dd22b8c38694db22e6300a37acc8719620b8c7f580b91c66485c88c851f0a4611f437a8c6d18d62e3c5e184f301aa100c01d838b078a31a402886ef0dd2124c3868bdf22e6536c5fb46f5990e32c490b847d175e0b8c7f580b91c66446437a8cb1190e11f490b80b90d26325c06a8c2a9fe703cc91d4baf80761a4c5e646f5990e32c41718feb00961a4c5cb86f5175d30ae65880b9190e1ba43868693179a2e5c8b990b117fd0b8e7f982070412080c62a82e318553fce6388205040231841718c3e9fd73fac05c80cd190e32c490b91191fe63ffc23e92b117a53ffe05c8c8702f611f45e94ff3996202e46438ff31ffe05ec23e8bc29fff321c65892171fe63fac05c80cd007238cc88c8fff25da31a27f9cc8719623fcc349847d17993fce7f580b91c66321c6589217223205ec7ff86931fe632327ffc51f0a460f141c584df246d3fae05c8e33190e32c490b91190a42492c92a881b24923fac63682091fe6323478184b122ee2f927f9c209017205ec066803900a2454437486f90e1a45048ba4feb8172321c658921724aa13cc3498c6a9037321c23e8cb081571bdc05548199712495c5c740498092147c40d85630ad22064034481b8092147c2908929103615bc0344fcb80aa532a7d2c3bf086e3f2c2634b8d81a603345c64f5b828604d45f24c4b80a2013c6254e33828638260a08c6c9bd707d47c08c26995b4dbc6664bad81aa2eb2571cca924fe3242570c51f0a422b8c2b58ae094bf148452f85630ad6298a653c0f52485307e9488c1e85c711f417146f588064b2205cc0b90dea308a467c21d1e4d1bd613f8bb48db750dc65e452b8a4a148c0298091006a195c32c8189030a042a13fc18d1971078e31092468173321c46780b904fe321c0f186db0a5611f40a685211e6a147c37a85ab0b76147c291838b081a038432685b30cb23f647d246db8a423cd41e886da98af38cc912452b8cb2148479a94dd030e195c326818b0166011c32986450a563f64811452b8a423cd429594a30db738cc36d452b8a423cd429594dc8deb160c36dd225193a1054648452b88e216ec2d5851f0a460f3c1c5840d031603840aa80470db6193432c8fd883c7321c0f18657242e1914242852b079a) (ReplayFast.packedGroup 6 0x49a21bbc68f2549005e294801706ed02761e2942c81370304016802b013602747929375074d1cb606f83c7251e0e9a139c27324ce154c81447138072012c8ff4105820a44ec94f426384c60a22387c60d07824132384c0cb25e51bee10682f68deb04d45fc46ef9fa206a2295c46d08f619720f0c1e112e1144684c8978896747a44ba41e183c226042fb86790d8e203c339866f0dc625e484c897e887b0b0c6c441e1a3c625f40f089770ce619bc4bc897f0b9e426440287cf234625c20f0c64103c21b5c4c0432f9f7622a20e7c56b0bda173c33c81cf1f2d0b9619893c883c319cc4bc866f12fe173c4b88f7512e9073e40992d315261f048e941b19d1e1054744405fa426073c0d8805f24f20784287827f87fe13920f0c1b1000a0dcc32b85bd0b5619141a8835504a2495c24441cf8362017c0e781e1065e0104295416582ca00120f0c1cf0362017c02085b30cb2191429581e104820d4c1728bc5266a147c290858314be2ecc0658c9c839f06c402f81cf0b5616ec0028373018610f401480b1080e147c290847504fe0d6415084918b06489a13fc24304fe078221ec14d0cb21914031811903c209041a982e0839f06c402f81cf00c60cbe1aa81e1a4ca2e9c0658c58839f495c0d8805f018616f4014835106aa1d6a0d8c05b0c9a19640d881cf03c2016c02f802924c2306a0f0c05f00c6065a0e7c05f00b600141b9851f0a42073c60b81e10ebe018c02b8059174603246058241087a304ca57892883c3001402d805f039e305c98d80fb02cb0dcc3228164839f016c06580d71746307c60541b1982e032c06b8ba318164a4418040638082149429190ca80bf2e7402f80cf018a2e9c02d8c0b031a317a02fd213173a031402d805f25220d545d1405fa426078421e81cf036251fc02d805f00c60184002832f06aa306460494af182a0d94249839b25c61dfc0099294865f484c02d835517b106c63268657036212ea0f0cb9d019e034402d8c17021e31620e7cb9d01a232840e780c307a6078422a8b6f2425078602d8c22839f2e7402d81cf03c214442828c1c83c3034465041cf973a03443268657039e12ec3488ca0839f2e7402d800506e6195c32281cf03c212cc248832f17b112ce60c850f1949124627880cf018a016c02f8063000a12445d18c0b182a10f49488365092652bc259839a892300141b986570c8a0cbe287848083c32e74068805b182e07842818c9a83c300141b994c6839f148429183ac83630f1c91441ada4e60012087c3552425016e03180c3000a033406381b100b649745bf843d25222e6c5c5869117260d942a0810f17060cbc5c280f5035a073c1cd87212461073e3488b93000a0dcc2dd849317322e5c28283d308ea4a220d6c05b019a043c5c1806324ba031c5bf81b125222e2c21e8b9b0d222e4c2a081ad000a0d9402980c31702073c2498b9707a60782197c1931731073e9708740835b001428f8521008a249c2948b88821f016c06680c716fe06545cc405b8362035402f800506e6148432280410482016c5d68243186a014c048929118ea3d9462680ef039e14a464e832f0dde2ff42488fcb021e2f2c38982c50eaa06b494d819518d645c492546ef848230d489f910d1795124602d81b1183e2eb2197c0d500b606c41208c35175a014c02080911eca03bc121805f0e5a1ccc388810f22fa2f8a087cc750082043a0e7c0d50362090402d8c35175a4a446268053008202447b280ef048631d402f81cf0e5a1ccc388832f17c6043ea6d8fcb24be2f2c162810e865f017c8be41cf837e01840e742d78e5e1d3c184405b818e016c5da41e19f8a484a02dc05b0c8a4c6c002837300a644fc0b2c6570911016e029804101223d940d89291087a090402d80c30cb20b5c060825b065e1244348812901de00142908bd717b62f745f0926b037e0d940f088a902ca1ce2348c5210a46448a248c1b10122030c060825b05ae014c0208f6501de4a4421e824100be01845f58c51180630fc7e58bd302de1244087870b0e6e4bd2248cbd3048230fc1629211069e31e20b2c005007e147c29081bf0a521b7c0b28b46887b0f5460842d78122030c16b80c088770d941cb42d783620904048805300823d94948806104b610ec38f82d70e7a2fd497a8bf2887703bc171c05f02390b5e0d8825b04864a4412080610e3e1d9439e82e305ae30bc97a8c4885c7311c97a8c2c85af0c641a441b181a603549278b8d18b202449308c5c8173081c1048203087a3152002cc87000a11c46584067819a45cc37d843680cb03cc9424049876e3e82002cc871962485c00283d11e89001605c85210a4a00140fa881b00ca32a40248207040607f462d8c4f048212440d881f280cb206c00281f505c6321c6589217223202e42d985bd0a3e16ac29085250a46019c101806508060e2c1e2843b03e60bb4348923904820b5c99e4691977e30d45ed8c3109e603c4a62443b988609046134065800a019c0fe881b05c6321c6589217017210ec62684f300c910ee05c881b000a019c10182e303ea081c21e849100c20bb421d4491a49a08fca5d8bbe887b16f42d58c29294248e221dc5210a4a07cc12d929103622efc5c48bdb174a5154774926e836308fc86e922480cb01940308bc11716309c91c82bb02f610ea033c81b000a019403082e3190e)) (q (ReplayFast.packedGroup 6 0x3d4c81a421f8e660104022821f06621f7a10fc81d043e17e440086cd0ba619e483f481d8cce19a4461421f90021b34000884f0cd2176c2e98041008a1f74150900910aa094c155821f27e920062ed86cd0ba60004020804510b60d1c4278335232a0a843fe82531f1a3bec10f881d1002218a42dc0010082011442d87dd10a9216e2e388690bb61a8c02080450bf2220c150900904a6087c76983df113d1b3639988bb0d9a171c43485cf10b60d1c441889890b7000442d4883808201143ee4869800201040228869068e2292366c8830b1e173c4618041000201142e388690d9a203c3ac88bd114b1f744524883917e21f47ba8882917f19a433c909d117d22ee39988c7111a011476c892b0b9e22ea462c22b24d118c6110863090b7216c7ba8862913322647ba889e9187171c44348bf800244147aa85f710b522f61a387e6917700044368ed5115a22e6110834728f91e4e7cb87659e9a465a39cc12f05ed1cbe40987cf28490fa62f6861086cf013463b40f78bda3b9a000cffb008a011c470872f00021d941a089050cc603dc4868909039e220a000c0f70e5e00041f48367125e3ddc46b43e981ee24f47bb88ec86cf00041ef872f01ee17b483a836711ee50e49ef43678086011c07b9461098215ac331845f090e192454983031e9d00de2f6945a8003000407b83e9006e230c2ee86730b8e23245c98367117900de0218041006e0084022804700ee01e476c84df090610248008739083e14142c6892b074a3434a348ebb1b423a5c74f813b019a15cc95b43e98002010c0208045008e01dc03c852707d2137c2418409200214142c68fb91d750fa6331851901ee19e41f484c109921e4c3f691d51ff6231a3c9c8bb01ee1a8c75f8793117a116c7ce8fa90de2046c46282a921f90fa602180470906138445e88c90b9e0d9e7ba88b8800301dc03c83670a4e00047fd858c800300041f488bf06ce198c07b86790086011c8a688c50ac63ea440894390f7e232434a8f210cde130480888ba87d30d9c1f488d30abe158c8a6890691ff013482048e9a8d63d3485a48d386ce149c000807300ee01e47fd87f38b1a115c2e8c041008e343c74c83ed1d5d0fa61b385d10cc603dc33c851900021a8c00d802107be1fcc47484c107d2234ca3085f728d63ddc48f88131022248430085d70b4e1efc354821f0d2a17142b18521123523a607b88d30086011c1ef85f71eee41d449088e90cde4042468cecb1dc651aa3f9c0f706ce23443f98ffb11fd23462e885ed0ad6234247fc72f12791fce07b86791eee1fcc476cffb11b90d9e022804706ce238448b4367808a011c1b388e18ce6429a3a7c74f0ff90d9e1b3800101ee3fec461892b0bda1734468c4310c1e1f5c3a7cebf27bd0d9e02280470abe4c9c3a7892b0aca0d9a3a7c047008a4c9c00088c30e9e5024497474fa16a1ff475f80f71f520d9e8a6892680033fb40228ed90002157c1b3892f0ac6453449c43678002157c0228ed906ce1d3c2ec8fee8e9f011476c874e919b17dc8f3436781ee157c1b385cf0ac63dd48a688d886cf03dc46b8f750b960d9a3b4c565124d1d3e484856b120900067fd80008e87426c3f74001808a01dc03c8ed90b1a010c6d180411a1e3fb407b8001127a24ac33085cf0d62242442187fd02ea521a000c0451c56010c6d180411a1e3fb400080431b46010468788471d7605d40bd8de7030e3842000c0f70bda19e41f5825b0cc2172c32791971ec2200c06781ff05121efc3a287430d2e1cc47e780010151193e33082c50586417a07bc04500ee01e407b8ffb0c9e232c76c858d119a3fb40228ed91262198c03b80790b1a24fc4a18075008601146d18e2b232e200c3df874f0ed1193e397864e919b03dc33d914d12751da644986770086011c34a869709820c0c243865b2979193e07b8ffb127e250c330807500ee01e448883df206a200c3fe87bf1f1a193c339858d229a24ec2f5901480eb01d40398045008e01dc03c855f0ad64c9c499464f8cc2010c02384d708b218d43b445c7808a011c33985d50a7915b628c8fd681ef2b845bf88e10cc22e3422f864f008a15b446988cd11a2407445c8ed901ed15b65bf88e10cc22e3422f80450b8e23a447f856d203a3b6445f45c796fe23844768b8d08b2011c330864f008a03dc993853d0abe171c2ea86b11e7a51b44844b8d91da01d4021804700f2121c9c684d491db2dfc47086410cbe19cc9c680f70adb23a447f88d3122e116c8ef40f7a71a03dc46b88ed0986517c1b3cffb125503de35085192132200c3fe88070f2a1efc7c686e5171a233446884c30cfa116c790912b0f9a126427b87e50ada158c1b3813501ee51ca5c6d099100a1f3c2e791a31fea2e3448448e1924223849c688f7121a51343d2879522560e547dd89389727171c2e785cb271624aa5c6c62b11e12e0e22d91b295c3010c0238f05206e19043278ae109fe121a5bfc0750086011c03c866f1e0a193c34384d5090d2dbe2e990528913196c2444ae18086011c48ac6410c9e122246ac65b090d23066698d6d02e2358a40dc8a50bba22c240cc66123c11e6e04580c529aa51523c8c5550fa51e3e02280470bbe1dfe2c585388ed34204243476585224d123a7c2c30d2d1ce602180470992120a2eec66d0bb91cce156830b28e91cbe1a282270bca) (ReplayFast.packedGroup 6 0x212e33c9330908f0f549774843807e4ada298c6770a6120f61f684368b2f0cdc803431b8dc61d6415591950b2e0c6a303c60721b52076000838908c63e2c7b680ad081d1eee9ef87bb233d098e0fc905904c5206e0a181410d3116261e883890b111fce7d590030b0904160df81048fbf13a47a447dd800244d425e47c780023cdc7c9475d855a1d723c7c57d1e751dfe00088aa8ebb1a3c87a439d80720e72032c0c700c91cce0638cac872f1c143be80b700220e5a36bc1ff04c24bd2335c36507620de2327d2eb24c2120a2eec0cd01aa341a2e8c11d26aa0d2204ac0b1048e02522e3c68f025e12ea2c6c3952255161e03f807d0b1514e62a187c7082d114617b90e105f510de0668436887b00ec01c8cce8833172433e84c323750f6e33e84c323a9099e2f787cf0f16108c841425d87ba17bc20b421f88624db20d8cd8b02f633e203cc02d006205b203bc3bb06e901d62f3822d015a094a039c17d24e1011e01e9100803b05c400e40458272047a021c43108462a02020c75d1f6a1ea440484dd0b2a1ada010c00100aa3fa200fc57b0c41007601c80cd257d00063998000803701046ab400180ea19ac21e80010086011400e8fbb00e6007c010801b10de21ac2e5867b1b46193c715401f808a011c29d93030a71006e039801f00ee000403a8fbb03e6010400d407380ea3eec2e3807700f2087c2c340419d0a09a471c402180ea3eec00e85c70bb9006e00d8073000203046a0801f00ee000403a8fbb03e6006c03980c10cd6010c0228d2d1a4a344c13082c5058634d469e834f1a7100762e3801d036224ac03a8fbb0b1900762e3843d127a06c449585cf003e006c00e802111be01d403b807900823eec1d38587126a0974a4088f084bb19ac3348043008a1fe41ca87c51b26388437182c50d6501062e381b11256007c00d801d0042237c000886d0bf601cc03c8455008106c60d885c7118e01d403b80791f761e3a020c047008206c42e388c7087a24f4350800110da19ac40e85e7115a102c19a822107b63b4a0d8c0751f7606c42e380751f76087e022804700ee01e42f0877e836306c446c85c711ba01cc03c83eb08a201dc2c388d70ac217420d8c0010b8e06c443684230bde10f443785d307ba01cc03c83eb08a201d4335801f008a01dc12e90d1100a1e2c3e784170c1e0e342af821f271e07cc43585411c2509760238e92843f000402280470abe14a49bb41b180ea19ac2e3843d043e24f4334825d0842247c13384190362139c478901b121106c603980790b8e0fac22880750036000406080410042011c84783a703620fb4664441980ea000400f802100ee01e420a826909d6423c0f983a71c69099e10f85c704ba108448f80750082011c2758cfd07da39ea12ec5c700e601e41f58451003600040608d4d043e171c21e893d0ba619ac33486a100e601e41f5845104ba099c64f87d10ffa40d212ec5c7087a24f42e9807300f20fac228866b1f6222b44218339067a398a10fc07300f2171c1f584510036000406080450846087c12e8c33186e348c70f85cd04ca099c7a187d10fad09760218d990cd60b0c72c866b058a39b421e804106a2211c683817b1c15087e2e6866b0d4219a435884230b9a17ec1ee807300f2171c1f5845100ea006c00080c1003e01dc40287fd0f161f3c309860f0abe087c20c8bab071a1f449c7825d03e634a210fc4230b9a099412f8c7f0fa101d633585c7087a087c0398079128624fc47286690b961b5c492845508521f744659035100a1f3c03a94348fbb10f410f89430b96000443985f1008201140239197100a1f3c30982870bce213a3b4c5c308151b5e10f88e50dae1ff47c6876880eb087c03a4769843e2444a2687eb11f51b5e10f85c7127e10f44a1866b0cd21d2c425466b8b8e223410f889300e6008403c866b110a1b5c4408fbb08aa21f41d2888b08520e5474d46d7843e4e54449466b8cd6087c34488928cd7087c36b88928b8f1f7c19e821f0cd6478c2e389308cd7478c3ee87690fbe087c45a8221055610f410f89430b9e19ac198884b0d661ff477d831f02c624423eec21f0002478c4394769843e478c449443d868a10f434486d50b5216e493445dd8b1a1da221ec21f087a3fb4465443d843e177449887dd087a24fa3eec3eb236e1774039807700f218242b587f2836306c46a245e58cee46ba2c6c56b0ac624d221ec2a110a9087e431821f067e1794462421f90c61ccc21e821f050e215221ec6790fba216c456888d10d20ccc421421f90c6177433c873310b6087c1a2843d1036221c4348333107910f603b87dd00f2218c2ee858d0cf2216c2fc80430cc617242b591990c2246f41a387db10ee1dd421e852c90c7087c44187dd127a216c2fc8041008a011c44788991a4e24bc40985e10f9e14e42af86110c2a173420f8ed5119222c42058863268d223e10f888e9107087c1439345067a220a44fc1751bad226610f9199111f0d1c76a88b09107218c4584869855644c23eec7dd0fbf010402287de8fbb0d1410f8041008a218c3ee88b090c719e4198885b043e44c41558341111d216e10f80011dda21ba42ac345268910f615f843c909f4de4205481d80820114115833d23ed18c61a38630843f087c400c6610e9e465a366c4311d51087e10f86610cf2000443685f90d9a))) (q (q (ReplayFast.packedGroup 6 0x32b46ac81371ad532660698c9899cb326406b80cf19d1337e1408f80891319242444cd38d121142463c10b118d3346a158f328fe3034c3f846fd8dfa1fc2645c13b191531d609a93c703511bf606b8c748a530ef429486fc999f149432e4ccb81e2460a664c03d0a520ef49064cc580ae083404344bb8976361c1018d76897708041048d7c896b12d425d4cc381a203546764cc18996021a656c13d027604cc6d34ca998ca318c32e4ca587720de2052cd2119da022c0524bd180a62f4241ecdd719ea20f47234c9f80ae021a64ec1bf2985326e64d8eaf076e3a6a64dc3c107663a8264ccc99019a03546784c9999ca03446f94c7f98fe346c0628ce4991b323464c80d10196330264ccce9018a3472646c0cd01aa031c6624c8b828204d46ad4c8780a6036404347f1a1521fc46984b5b8aca2d6a63fc0cd018e330a30bc3d709a9185630b858f0c2931e62e58661297d02966768d75014a36b263bd0050cce44a209fc13b027d31d60648d1c878b01641e2808698db04ec0d44c6b8192033c6604c69a9aa4b32630c2650f3504fe09f81331b55317e05b86ff2971317609a81431ab9316e6d18c591b990126028804897ef022490d477184ca30d2388d16124160f4c24340138026530a2aacfef05321552005c13b22e62fdc388800b0ee20dd262cc4d5091a315e3a09107229131560a584d4989f00fc83848ef892623ba325c6550c960bea626c71724dd31261aa824105c1311e25f830d1209310e1dc8fde987f16ac2dd840a8df31054953918b0875029e06886e10dda1bfc37c92cd0842029a61cc67705aa197261bcc371c7607fc70d4c378402081470b4c3583523f4c05a47158e2a19aa619c20926fd12d60c884b4986304cc94b926e985f430401a47e9918205fc3f44c2d8d1612ea615d0d313d530a60bb8179199d230667388c092f705c40b78cd8814b25ec0524c278272447a60fcd37082a392260dcccb082a340a60bcd15082a365260ac201040a386244fc89f19e91e8626187a12899304e1be803498231f6c6ea4785885217bc1f084170f0a465a605c66128bd300e1678f1297ff116c82d944c97572eaca3543ef8b9a1f3c3c183ef2076183a5fec6770a421a348a34bfb91963c625fcc15301d21dfa5fac51f0bc217125f9d01911bd0b4633b82d097d7117c2658486920f014c4834be5877e329a5f1c6490cb612021ccc415254e462c1cc48cf80b20f2c4674be187f603941e6814d25d6496c043802d03ae48523cec1430f392f7606f805302ae1dfa5edc6a121752f5e0b78da097a713cc6ef4159836605625e8c0dd010d2de66ba8d6719b22de46af4bcd8bda502a5e5c0db01ba0d7a5e4c05500ae0bda5e2c0570422021a5e1c18506b92f068b58eac977f10c4210899c977705e46864bb99382262421189968087010c539842914d92ece6eb8ddf0c1a379a3eac1630fa92ebe96092c302d9246e3ac8f6f02c64cb426c85a512352eb62ca862f09ad2eae40a86e51db92e9e1998868974b1b040cb4ba38c3e0d7a18ec221068e0c725c9d3bd0f52201c5c94ba186623b223ffc4f90ffe1ada247c67d1e8e1efc8728543091e1a520b4c2b902d20ca2296c6630eea1efc296869703920c0c1704b9f810642aa5cdc5cd086250ca5ccc5d323623eaa3b2c76527b52e5e155856c972b0b640a34b7982e21bd240dc0f316f1167602692ad076a40fa18dc335063510e606a86990d2a206c21c45998b3a16649e848bd8c5a18d445e4b938d6e1ad42c7862d1f312e3615682e08e1f081c3874b7f878e4c52570c4a109dd2ad61c6947a9287051494c459782c6165a49fc20b26e524f62728c98927751dc47b49399dd24b322bec1eb0afa3fc249ac66f090d24ce1ea8456846704bc75e81f10c0a43f41d188f7017e08ca498c1b50366021a1c2c0eb1aa20e1422a492f87ca0dc2495c8c906e1249e01c803d007e00ec6bd8cd1080635e2166c669059924962e5910927b5247e334891e8a5f00f401f85cf0a5d24863fc8f692055247e01e803b066a4f5a48dc63d063d245e33482ab059914be333852e9223003400180cb217202da486c13711624a34007490981a61bd2171c0f50dfe1c5c1718ccc8f131a0c1ca85f507c2116c3c48416800300047e5490780022ad2482c00125e1225e0008896887f000421f431180020c4247dc00128390dfe000837e91ef000489a48f180024d02476c0011fb523960008fc48143000405048e18002425246fc001222511960008464852f000414b48dd8002337a46cc001203d235e0008f2e81cf000407348d380023f0a465c0011ed923260008f8a918f00047b248c580023c5a461c0011e1900d60008034810f000404348bf8d564eaa45ed02f09b122ee8739478916b00041e98fb6916304dc08e4273a52209ca37ac0f50de9005e1018016915b00f47e648ab8b924d4a452c66323812266352936480cb05bc032425d88460972384c04b0e11224e29294888e9719a43a543218bf20c82425c663109510ee1d8843a911f07dc97a488d818e3332445c6892611221e0629454910b0ad49c248838cee3f22440c67722c50b8633b82e085cf19dc1734295852a07a413d487d8cee47b243bc67720c521ce113933e90df16dc8ad486d8d4a4332435c5ef2841218e350937c90b71a949bd48558cc64682427c679265d) (ReplayFast.packedGroup 6 0x103e2d685bf081d37e6304835f036a36f409784cd09960bdc5e28d7898b7490462d4dbd87a6364e07484549b0f065c252819c9abf19049cc4d31978a09f2694c079074d24e66858d9d1aa6372449c8740991f36cc6478d829a4f037c8da4d19894612a40cf4d118c923d3a682c6ad21a9000e0019230965f179c597840e999f1d0438c8fcf2735332e097819e8ee3022c3b84cc79d32361c723490d9a4244e467640f39b3a396c7278dc91bc6389c07982c3121931fe75691571ca12e7e3399190968f3d5c7ae83e8897716a42d8827c83af075c5a344079a0a349c2d685bf080d0b4634086c71f0e126a157c0fb23ea0abc0b641c383ea12ec16881c28c27464c3094b099e520bea4bdcd11198e05d468c48d9805607143ad486f9c1a342c0b88de2901703ec0b6453587ae14d42c146d587ae3c72368cd611bed1a760e9853c8b732aac1998a5c8197032c06b8d368087010c8a740d1819e034472541b1836237ea282cffd12f6202c6b3446d99b605ec6af4469973e31fa21ac17f02fa3362202c50b08990bae09d81351abd0b561de83b71d15095e03e915510dd010e355804305d60b5412b84eb08f2054407d8119012611d41418da7299e34c489f8d850b5e425c04f42d58086095c89e84eb0505095ea70868905d611b4355847b0cba349c27582eb08da11ec23c81510d56353430b86d50b5216e481e825705aa333a175c60905d613ac6c942eb8086141404982eb09fe4984141818725ae11a4239913d07d60fdc2028fed0da2090c11c80432856061c0c8869d1a5210d45848dcd1d42368c6de8e99026a332a21acd751c2236b47058e051c022d6c2b98133086a210a368d4e306ba1aac1918d630da21972175c0430c12061c275920f1bf20bac28283cf09aa055c46c4df989d6010c141913d0a0937ce87381f29bbf343c708817b1b451416282860909d6483c141886f21f114162758eed0c12010c0c384e50a0a337246cc8d906b537560bd8cf49b7b39e40be8da29b33382c683cd0702f6366266ece0d1a163aa466e8d9c808713ac0214d878c1a3a4a6b6c16f02fa376a6b1c5e7047a171237bc6f7086d1bf637e8e5298d7356c5d98d6302de35b25cfc0d318d52de65bc8d871f2910362f3840d08e2102a48ac17502ee33e2175cd85122a1b52021c609241e010c6de80430c123eec8b490331a520bac5cf8da705063fb41f58dd506b623941e78b091b46379c7088ea11d3204ec079816f230537565cf818b06aa35346d5cfbb1b552e7e8738689173d35de2f38254973f010c30482eb1a9a483c6bb8da705061aac36a85b710de1b041ae8b9f079e3614234900f08e619741f388f69b7b11e423a8d8521f10bae34482ea9b0f2de40b7880b82f6338a033cd0f1b4638440338de685d7010c4058f050c12483c14186d510de0bac46cc24306bd21be9c9886e85d716cc355815709aa0f3c2088d850d8211cc23482ea901735345cf818b06a241e46d547f19b9a36cc3068dc48dfb38bc2a08e488a0f183474244578fe21bf2195cbc505ed03e61618c308087010c27f847301f2115a021c4eb01f21824282832b1d0239cc6f18ea90632010a22bc4e510163b3a07cc50708ae13ac1a7835302a2135483c8da71a9a11b412180f9032a36aa07cc197028e03e446c85e48a0f18242828dbd0a0e13fc6bc83d71b0d374623d8d269b8333d4687860d1a0d36f622b86090a0a35346bb847b0d561a246934daba1ce334a6d3c0711da10bae17581969b273eec8b44457868a115a6bdcd7b1b05115e22b84ff09c9115e27584569b13015446b44578c12115c1a98505048623046b94b9f8a0e4562282c3d30a0a2e7c26a4d879f7641741af4d7b9b4618346cc445788ae141c28284d10c123eec1af905d1af1115e304828308ae3eec8b48d799d52393c3068eb888af0f4c22b4d778c12148428f91cd29c535ce6968ea89adb360c3068da2988737e46fa8205188535ae7058d9902de377a460c8c11c1935966ce8e0d02de378a6b1cbb31ab605bc6cc4d619b0605bc6eb4d5d83160bda6adcf0b1bed1026204847308d211c461f865c8813059420447698b621da26abc04d1b8134162d585bb080d304e4658c13125530be15b8169185d231e32c8657118d33760bd8d2c99af34143cd8d4a988735cc6758df91c0e37446ff8e03027a01446214c2985a2333a460d00d1aca05c466b47e98fd223046148cdd1ac13536042916689fb2db45ad85cb09fa1ada693c52b05a6349a6a2c21b17a102ae0558f2c9a83258c4e1833512ed34d61278d391a6934f666282f69a7316ac2de82549a6b054407f91450a5534c698680b0995b16a49e2469da0f21a72645cc8b195934b63048bb9177e10a44c14d2987920eaa204c46b0811344e0b78d129a4f0544827469f8bc23b1a34ec6ab26924e3c78d8f24881b179c206462d8d3a18b434f4c4d989a1c2a692c5c90cc6466c8ea4d238bda52421c0c6730701347617d88f706fa12225a3c67322fd092e12592f8965f16bc9bc492b925600d2584cb6d0ad615942e58661165e2d1c3158b089a374b7496d425f84be1e6a689cc6d1e6245ca67ec13d247533c62e591d919d12db62b2856b16d933a633493fa99cb0f5c7cf4cd5807600fc01c8cd4999f4b6c0e18cce99bf0ba432e85bd19bd326664c8ce499cf0ecc1dc8dbc995b)) (q (ReplayFast.packedGroup 6 0x3284101814100b62d6c218843d1c6632e2099c6090a421b54260841f07a645848b284751fda147c29083fd218604ca033c34500cd095e097831283874bec380888681730d9c56f84291591019e0068353069e0dec033824301722f2c02984cb099a0a5c060809909ca35ca05cc00d00ce090c1a9837b091a3f9468c81c3094a139471080b8838700341a98cca8203132c26692c08173354c74e8ea9082a24e2033c4cb001a0dec1a7835302022f2c029848d00ce129425184a10326133414b8cc51a8a1b04819855b017211d423d8479080d02e662d81c319862de2033c00d069e0d4c0808bcb00a60fac30484cd052e33146a28bd10d820304189903304ae0264254855900ce11d405c406780ce49045eb8ffc881336840bd8d0c8387382c6e285dd1a0e31d2080c4cb094e128c252800d06a6065c121810108f211d42078dd0820300341a9837b0486323425084a3094a127c1f5834f0c12123464584fd0a524e5c23984711a0a3354208801119ba04049c88409191e177c1d980070ef24ca464d81c28a53183448644fd991a41dc3068d07182e05ec60d44a7801a0d4c0cf800d029636221bdc4cd001a0f4c1bd834f01d634f21bdc00d029601541e988d685ab192417c40b989523882006c00d24f21dc4006837b29c60f4c23a860922c21b6c002851f0a420cc426082d5197a2e7405c83bd09fa2fb48bb8bd485ab1824a7183d322c211c424684a5094e11341f58dbd18c632f46118bd5192604ec16a43fd8a3e1484304924127b10dee3048771001a11c432285ab0a4214d2023c2c31c31003602383d7001a05540da8bc506a21ce21b3c43115bd0bae6a1826104ca34ba080ce930ef23a6a05dce3d1b6630c46c140a987660e62052c89f1b05003605d80470ee21824006847308e202a4052868b11e102963b88609008e02ec006847308e202a422f83d722c211d424680a4815344f403e824d049214f487840a588e63414238809307d60c8c0b69359195203bc0808bc717de328c6128c8901a648c4026813507721c6438e876d1f420dec0fa852721e1003600687810ee102260f582f6801b1dc4238845f08e602ec023860911e21a2c682800d082200442f39390802316b42df840a801b182402380bb0ee211c423988f10d1604bc22f8d0500f214fc1f584cd08ea123470f83fd0a4e11a48da806b1fca029429482eb06ce11b40548089001a004444b92e307623222054c36708da048438c8fcf0eda02a43358d00814b0294175860c91e3160c2ef853488ef23c495240bb808e02ec266835f07ae08746438d8681771dc423884cd025e011c1eb84750c12066c250835f08ee511c10e8d8727de22145ee808701760d142728411275a0dfa66dced921e133660ab835e87fb11cc2388e1f07fa47e44834bd797ae3792667c36507620e6a306c60d035130a66ea8d828c1b1c9439387171f9e183497d8e3b1a2d183666c874119b514a66ba8ced1b5a333c69040478c1218346de860d008e1824226413389fa3842023c77108e2117c239860d07a611d43049161091a0fac819845522aa030c681868b025e04cc0238cdb1b9a36fc5f7846d0a5230a46d740478c120f4c8b080469a0718343b884cd08e240cc246812f07a611d430491610266316c23680479cb2011a64dc17b1a0104ce0998dac8c1b1dc43068781868a1392306ce1b07d61dc424687f118fe12843c0840308ea35ec3a08c9b198e1c643b6837506ca3a6c750860d1c911e0663f87f10ee2370426584cd08ea35ec3c08c59030e2ece0ba8bb28f0312343f88d7b0e821c5c3928dc120ce356a1cbc741072e1c7221ec0510dd201a43b687810879001e25686ed000e1b843818777016e10ec6a34c8f9a060d9c89c8d4885ab0b5410380d300a2335437086e90eee1db421e8e96913734040bd8d90887b0d948a9839a86cf36540bd8d02826710f40268ced1aea38446fb8e0102661d0410380cf1135011e09a804d1b0633d47298e470e8203340bd83bd0e3a323c0238367057638640fe8f331c5d3966069813507d618248b08e631a1e368c0bd8e589cc7034c09a804d0c1245841fc8cd507d6081c7318e7b19b236441de86e90dc23f3c38b811f001a02a273dc135009a1d040bd871d25ee3402731c0d3026a18248b083eb07f2398c72c8cd89cc7081c06981350e820d9c38b83bd0e4a3cb46804e59835238ee39287270e2e3f3c95c811e9c7303d4377811e9c6b03d491846f78dee3cb2719c4a1192538866598dd09c3f45548784e1b894a31fa47bc8f705f5385e352938698ef173c63b4e13826a0482703c5cb28691bee18686fa83ef07dc88b41138266044a1c0c46107013816344910298bb04ec62e4e038c7a51ca3e3cbc90f8d098e0278262859719a4165487d8cf621f229cc5f50a710e76066839c8e1f035c38741cf8cca073a6fcc05527f12b7e583842315bd141e2838e7c8ee337e43b8835105b211ec23c8147256618246c3819b0946349c20392c91ae721bc6b947719bf20d443b84cdd9c0a1de470047718c1237e4265845f0ee2055c7018e0708ee08745cf8c8719b9381e3b88d791c07182469347719bf20d4470187711b0e34640b2845f1bf218241918d7908ee19cc659865c9c071824265915f0ee34e5c2348e811a1636747068e4f1aa604ec3b84dff831639426abc0511aad) (ReplayFast.packedGroup 6 0x8bc595831d16d20dbc5b186010532296c2af856316be1754819862515ba107c33a8b0486df29743328b6916561a041578ebd160a4c6483e946b06de443c3de431d96d21a044918a0f068e441440987c9063a0cc42dc90ef054222048e5811721d607545af81b5010e15ec5b1946f160915ee2fe868d0af64c741e392fe863b283c1a38681220a203c3ac831d02c62d0a117c22f0c5e03dc44489dd066e222433086b30ffa3afc7d48b2723d22cfa4eec58f13ba174c2c7833715722b0c576828d16312b0e3ea8ac32066157c4908af6958750440ee8ac30a8f0e542a34ab98b9e163c59287d51679277659387d5167d22260f894108f7b45342af94670d2e121c1818147171518be5ee862f068e305a317c661066e4c8c155862f182e18c411085d30b9e165c5698edb167918be4ee8a450bf21f5452743e98aca31e21c8c69503f205141558391111103de07b8b69155a08be19b8b4481ef08bc07b8b2915522c3c2f987d5168103de1178bdd07d22aac45485cb0aca03dc19885b923960ab49a58aa5050e14b460843e9845e2dbc5958b630aca296a07bc66101ed08be1178b6515520cdc68b422f845e2aac2e588b70b72472c440934b154a0724143856b088a1ef41f4422f96de1a3411783310b7243ac98493b30316283c1a38e82845f2cac5ee8ab9055a4f7c40887950f7e2d745078ebd045e43f41c6862f0236127255ccbdd055e29743328869141e453475e855f079641f41d28a9308c20c0c55c948f17152dbe19b88b696bb3bbc5a14adb8cd22f6a52dc92116090abe15791e3055e010c2608cfa90db2aa45a0816316522d945548b410cfa198419b845b10da296c5b784d915b61ea440390051db62d72436c45b066e0aac783886d20e530c68ee90fe97bb19e45ee42af98620abc150853d19b2135201bc5e3006d30c67768c1b1daa30c42778c7e968b33cc5968b69168a43fc22d91ac98630abc1988c3098ff3adc157847509ca0a0c6a68d17236a205c73b82430492336c63f4d039d5211d46cc4d0189c626c4a2d898899bb497c6074b618c020a4c9994b079b1637ec0b78dda945b404c6fb487988ea3ada2dbcc291bed16be23a8e72887b4cec21e42af89820554157915924a2185c1aa86290b5e010c83c8b608b5f13bc15783510b6e0d542d78ec08b6f0abc1aa85af098249440aa8617055e0d441aa86291dda34122d7c1550c2e49443148d02855f4944157455784ca09a471642af855e4564150853c855f155c15781550c2d155e66e8043211e13045b042af99ba3404683887902d20adc0b591591b4e0f241e78c13125616bc2e185b7207a0c9c7708651055e155c51648799a0e06146808cdd22b20f245b58878945b2d6c7558d9f1cea39741608a2c90f321e44cb8aed160e2a045818b050cfa4fc419b86611dcd345e5b38b2916ca4fc43408f991681341e6808ec11a0233745b584c11a0b39dc6f28e830b720c645db8aad155251845524d0199ba0d4c6808d03830a45641e4887918fe2c0a680cec506a6337463f8de5168227040b18aa899bb33741ac84c109de010c7dd82a116c133ee7dd8b6096b72d6c91a4cf3968a058c55645078a0e390a5d9cd7b1766370266ec4ef00860d4c2608fbb16c214f48ac4b6196522d045818b610d060e545ff4cc3979223da650c0c5223d326e62e813f1ae1324615093f6991f0f2c94e8bc4987f00141b98c3e991b085417b4c8b813a075c1e244558986290a03dc08300f61152639cd971cae0b047354bd397a6374a5e0cbc11c1d31a62c0857f010d318e04794d098bf3e0c79943d187a22f12499ccbb230d187e075861f1265316e0458c68806f26944e08989006e26c2618d0eb0b71202e049880a90ef15ac43b4c25a0aa0bea60dc9c3138a269484f89b08b7335042dc8d41066e0ce450f4c179402283c84f8a0697df157c564469d8bc21a720e8c30b03a22e325eec67d16592f5e120835697972f2c6a74bd181aa1bd25e5cd4b09e6347a5e3c493072d02ae06680aa8d7b34b435e4bbf8c824c1a1c2c38508992eb6a5a8a27066e29aa5cbca2312d2275419a897c971f01fca224b8b83e20bda5c4c677228d2e160638c5e970352d44b64371879a0f1c1b84b79861e0c340434adf8cc2433a564c6791ea21a5a509c6630d2d24ee3538b969273173c8f34447888e11040434229845200d2494cf7123d11e8e3d19406921b0e545a848f18b5e16dc313489f80ea304a443d0a328d5205e6d08d0d02f6383a208c01108224e423c0c44701d91de60568c128d9f19e436741759b1a37740ba8cfa8ee30a841bd867e8d7b2efc4c645d78bae1af2380c20703fe07e470a46db8bfa14f49ad46d58b6616ac7a286208cff089ca1486011a6118361eb83d30c4917761d983b91d0d16fe2df8df5019e33aa2dfc0d3019a33ca2adcd6904c235ba29ec3d707a618a229ac005077a0ec46484529825e07a417b44fd861a0d7a254cabb14ce21a450943678bb20d9a003c415000d129e7da8816887b24ec17d440f8d6e2eb435a44078d4619fc8328fa886f7180405e90da86cf10443134297a00a173c44c8804851b3dc47b986b4826709941464105971e2e145c08b89020a2e2a033d4ad125100360068067047e1824198834f06a64f642b88297026632c214bc005007e147c2908609091a31046398c2327b2))))) (q (q (q (ReplayFast.packedGroup 6 0x19848f48a9f15f62d3c19b85f712420dbc969855f1692174c8198ad489bb348c34b88a9045e137234bc337124913767b1880f0dc61d2c53f8a1928b642645368edb1505010602090170d2e2ce459d8a9915ea2c8c2e585ef066e058c1f090ff100a1ff43e78f8d09ba18e444c85a7276a281234bc69716422bcc59b8a9727be1b0e4078f6f28951a5e34b8b1f152a2bc4355c33705191a5e2e58697151a3dd453e46978b960cdc31893b30b9627d47ba89fe8083010401b45a594ae2e9c505451d8abe50aa1bac7fd1f1a200c350837484d7116c0b189390dcd0106020851d04d62c5c55f8b7d0d1a4f3c0f88a1504422d642f786a707c21b9c3d38f7f23962dd2135c26b15122aec34b93de84d71a040db826b2056203c7b786e70d1a4f3c0f881dd06160aec0db8a0b068e08843678287282a0d5a135cb130d1a4f3c18585ed03ba07c44fd83471eaa204c39f826b050e3bc228ec0410a3a2c5c55f8a6b296a1994155867d16b2116c0b185a48a3b1a0428e8a890bee1b1c34bcaa1101e116c7b78f408ceb179c40e42bd8f7e19942e4856b057a15b22d2c5a30dcd14762d28b130bee14722d2c5ed0a3b1a043638811101e3dbc28e86e714ae2e9c9d98a0a8a3b1a043518a3f15fa1994155837588b64d3a020c04106ea16945458abd0b96198428e45a586ea0cdc2d28b150c5f19845ab902f2899169619b85cb0b4a2e0c33e86610d66200c156862f23962d32317c5cb0ad60d0429645a58b960cdc57f866105910dd61ba862f2056203c7b7944d0b4a2a7a317c66123d229fa1bac681066e0dd433091e915f617dc8f385cf23962d221bac3370b9617b431887d506ea40ac2d2c80f0dc646721bac62f13ed01061ba8041144e2a2c55e86690b9614763158aa280830dd40db93b3066e169422d816300821474a268b830b9622f449c8a688b4b0cdc52c8b5715fe283433482ab0b961d2c11088050ffa1d5c3c1815b0b4a359443781471749169626f8ad907ba108c9f183f102e2308228eca41277227f21bac51d213e0dd445b8a9e8a3b147419b86810cea4ecc2d24675866e2e9c31885cb14a9169645b8a088a3b1a040b187d5218a2f3214bc519052d117619c833714310dd619c8337143900de01b91e301ee265c4d289c106ea26fc22e8395281e3fb43e589890f1a097222ec0f706ea11744d244d9a81e1ee435b445d938226fc4cb89c30b9617bc330940f0aca1f147a387c90dc61f6c3fa86b30c224c049b540f79dda03da1bacfbb006d03de01b868901ee3fd401b434382c60b242ca84da81ef3b5407b431da1222384441424b8d82064c0c6850481ef03dc01b824b15562d0c0b18b6512462cac3558689160a296c3d387c9281e2d8c3018bfd211e099c44593cf15ba06540c881ef07ce2322164c6b30ffa3e340b184db09b2169431e8756855f147422e87e48497198407b803704960cdc5478aa91536172c3158a808497092c330886d0b961acc40287fd1f1a1f2434482ad1fb21aac44593cf03ba4dc4157860317fa423c0f784590322065446493eb15ee099c1f38ad2855f172c33088a3164e18ac580424b951e2aa454d85cb17062a0207bc0370b7203dc43685b9049600dc81b85b9055e19842e593fb0592200c1a187bf26323af4230907d0f7a18d433e93131e7a2c6207bc86d01ee092e5958aab14ba2d0c33e845b055619940b185a314b503de33085cb01ee0b24125831c85932914527862b146d092e33093fb0ffa3bec4018749100a1f3c3e485f10b961a2435582ab123e4edc0b18b191202240c4518af70cfa1484301826715a60b241818307060a19d463c860f01ae107c21380690ece0dd459e83891db2092c339869d1e6e232a125c5e70496102a1bac67d100a1f04401893b233e11741ba46758abe15ac8198b3c859319849fd88030f7e1d241648697039215ac76c8b3c8687172c3a58669100a1ff43c587c91f1a0d0c18eca8f063a2a021a1c3432626512c58c43438b960d0c3158b3f072a1fe4967825d0abe2cf48198ad28687488457b40f79402281c5c189f8806f00dc1a18f7d157100de07b8ab9138a0d0c19f803686870d0c55c867101ee25dc4b182ab06862ae44e289a50d021a8c332866f0bae26c44ee8d00868703dc55c8675138a0d0c01b467581ee258c4e289c10bda269434089b10d8e116c4088ab901ee27144d2868112ee0aac351856d137a19b415786651a024d3436189bf066219d44348950957303dc60d4aad8b461372552c45b23a1296e5958b431f0a2c1250fc4612159083e107830081ef3b5407b42678b9a099a507c3950a71277622d859892730aac33285a38d4e168a451cb19167e503c57b488990224f7a373c1631f0919d675e914d07963efc1d240f79dda03da117c5651241045e150934a81ef045c1178aab151e03dc2dc93ed15022a9433085cf063b18ac54d40f7822e08bc55580f7155a222433a41178dce08bc55588a3155a03dc156831d066243bc87582a11102472c08b81b503aa2a94043857b115221f47d4431d9556198418e46e7845e2aac07b85b9143e19a418ecaad13ce17e4555831d0ceb22a47d486e715350dbe3408938863b2ab454786811556479c2e985cf14e64e74552422f81ee08bc595831d06de18bc5b18b69165619d48e58b5e8ceb158c52d462f8d1a07c49e7436f81ee) (q (ReplayFast.packedGroup 6 0x19942618f2111a21a642af8a7906062e9c4f9914d15ca0e5479c948305a105763408a89066619942d18afc817302d40ae84d9162e130c332867d09e213bc5ac80b9289a2ffc20f84210f4a3e341c6839515d21e543df87af16f617647ce8f2109ee17f408d855f0346189475e831282bb136405a8b1716fa10a405cc7a116b102d626c86a10cd20ce405a86810eca422485f88030ffa1d243df8ebf1df640ac7d486c70d96167c2fc828f09863c8434c84f709ea157c1828307034e0f041a482ab123e0c7c157815d02c205bc16680b900d21ba43d686df039615d21a4c8a9229a5192147c669217e200c3df88050f820c542618f210d3213dc27a855f060a0c1c1a481a707821d8c3bd85750a5e1bb405cc8db10b902d626c80b90d2e02d430486690d4213c485f880510061ff4403873f0e921e543df8f8d1df61b94a2684ef1546243c48986330cfa130c34c82ab09ee13d41828307055e069c1e08c3304da1d8c506870f069a0a64720426d923e1b8438b82ab067217ec11093b702ba05840b786dd11620b3424d81bf051e0e541cc826c816b2a2c05a8afe8d2f136405c8697062a19a427890bf10061ff440387bf1f1a1b94a2684ef121e244c33e84c31e421a6427b84f5060e069c619876306963a0a34bc609067219a447388e30cfa130c87f8803100e1efc37284f709ea10e48238afe8173136433490bf10061efc3fe8f8d100e1b9405c944d16ae197e2149416817313c458a8f21282e0f6c2af80b920662c32253c347094e50ba2c2c55f1c0d107653e90bf0ffa3e349de8aea845708ac19e841d1d824b5453a44dd89ba16121bac55f06e918ee33c86650f25168e22d82ab02c6168a319cbad0c6629ac87f867d098619848ee4633975a18cc33e84c30cca1a543f786e30d6a246c5ac4633957e19f42618665186118be96488c08c1719842e582c88b4b282c5d38aa08b47168c90f4047808e38f22cbc08117920bdc584820b00ea3472094c079179205b409488f68afb179c49982548adb00cc1d44375a0660dd22b3c55f20662c2a26ec7870dc64caa20ec33d27910a162fa83950f161f2420e82851e71136676a8040838f071c0f6823f1df209ea24ed03315f1114e9cb91f510dd109e2b58d24880f146c20344138abe42cc56a4041806e46dc020426b8cfa09aa1c8cdfb19f205c46ed437596da2dc2190c6610d2902d6330867d05560dd485f40418082478c0208037022e02d2172c227052650448c481dd1e722d42117c5cf25a5045ea0982990c02104c18780710ee102d601b8041202e02d41728abf1542045c54b845b0d0227bc5448321045e22a41ca83910f4e1e2c3e4856687232a5ca268a88845f28942fe822f09b229e2117cfa7045e2ac415093cc845f1e94346857d0bfa22cc2b682a9024a08ba190c45b0d024e7a172c0b5006e01041728b3b162e2d640db832106620ccc8758a6a864319f4135811714d50b9601b82e502c60e445798a0307c20d1c19086790f450e46a00868108a627ec26e8eee85cb00dc5908afd14161a042d282e5066206dc87542e58d024eec407875910221e541a38221285e18f4340830b20160a1c36781dd05ee4f3c08d868d121a127205ac037008202d42138aa315322a2c1728390884f109c84f8a7d044a3dd47bb83390b9e29bc50d8edb1521159e79c851984d2435a213ca7f044a0b960db82e4816b0cdc213851902c602d45028af507c2198414b8b310b2e1ae42b38ad08b2f18e4319863b1559159e22182a111e23e4205ac0b508b6058c19b867d0cc2159c80286b3161a16540ec91ef127229022b3c45b02c646b228cc427202e2c8c57f8a0d0bf6088419b90ff100a1ff43e48efb0a322d342b3859715b2110c8908b53234e1fe22cbc5d307ba1f449b08caf289e2d4a2b3c1b703b228341108a5905560c7c0ad819b033a051c36085048a331f2428c946f10c62d4c56c85fd09b3110c99a4427866e109c146909f13ea198411083470b2d125e76c942303a619d2213c427066e0892213c33715d627dc33e8347174e28d41a08e64882706dc27e830f045f23b499a4225a8d63d3487f4223810e234c3c740b5866e0dbc3734041806e517402080b5044a2ce459d8a9911f223f457a8b351a460cdc0efc51b0d42172c33085650cf64fec63c880510061f243e787bf26e2150c307936b0d2a07e41c7842d0826051437585a70e7a088411181de844b02d4020822515e62ccc54b8fa90d862c82112c0b5008208bc19b8225084e2c7c1468af0884f0cdc12ec6611f5908be54a8a7d115e2a32112cb1d051a2bba05ac041045e09745bd8b1712822afc5be8b59072a17d4341851b08b60f8437387a70f4a1e2c3e48795083a105c43587f9092e127430584270ace4a1c44c8e170e06089405a425d845e010412e8b15157a0cdc3174391a89a0dbe3d4880721fd09761b78a8b11522a8c1ca85cb289a1e9c3c587c904ba4b3c3fc862b14f62acc2af865f20610dbe19b836f0722172c26c43918b962e0c5a9436f8b96348c3508b1111ce238c34186610aca31e4359880510061f243e787bf091e4dc42a1860f07224daa117c36f045e2c4c2fb8abb16aa114e9ee86e6845f0dbc0208453151208bc454445380820dbc6918697045e2d44373845327bd1a5e3ea8afc89bb0ccc19881b721d628fa1b7c04109ba) (ReplayFast.packedGroup 6 0x12dc02c88de85973d3c32d868f025e0b2c25f43db8c82191c25c4003809a1c94394871700061bb21a6c079025e1a3c21e412ba67604bc347812a827f04fc64d81391ab10d261a683491d4a0ef474643c5878a156c13087411b510f166d287411ad10e6664785510b0d0a2614492070e8a013c398876f1bd237c400b8dee869b0efc1a6412ba8ee04aa1c7c68b08ed0dd63478338869b0ee41e08e9486930eec1e18e908257516446f812b02d90ce609791111e9d037e06f8f0e866706443478ed505ee484c2e3939100f2154c1d3431f861a0c3c1e285c686272e44607427385ee09cc2e3408988be1a3c2e38b090112121a183c68f061a225c3ee85b319bd03fe61f801101fd0c16097819681133cd404483c485cb13cc5f242cd80f20e9c1e38f3508221a4461f42cb813a1222089cc4d022508e611c9186855f0abc6ed42bd829a413a157c9151b150a3e30093a8845713bc73b415f9f42057638e88b0816b3bb426c80b502ba057c5198a4b0456291c521866104ce29247fa8651051e43fc19b90e914350a3e3fe8f8d204a512c0ad8ec51435099e2b291971ebe381a115c6851fea1984524822b0f0a465c1c68805271e1f3c2c2415f82ba02d426c815f147e099c5328683072a295c2618bfe84cf1a147fa8a6702c2295a0afc15d016a13640af8267051e51343d2879502c2478c2c68a62851f099c52984550cc2229483d8a51145640cc2af93671e41099e3428ff5045651343d287a90f7e201c84c816114c2198480e8f21234e28ba115c455181629520afc4d902ba02d40af8a3b146a198480e8a290456098e79088190fde165498b422b8abe158c8198a3882bf1a147fa8a3d146a19f433084c30b96116c8cb88191006157c3ca9085271d057605a815d02be13641158b2104ce2ccc13191e3166d098e33d85f507c223d421485650a720e3c76a8a970666246c3c387b10f8a1f6420d84f509f24dc430a84c5034e098a133cb211daa2a5c155833302c6512c3d58fb527664edc501422b816a05740af84d904ce0a3c8f1822a851f0ce433485ef0b961d2c214945f23661ffc3fe8cf10c7a3e3481286930595099e13391e3163d099e19c85ef0e9610a44028cf10abe15ac2b28b1b163a180c342826720662b2a115d0bf0ffa3e34812944b02b63b1454a415f95e62bac0af91e315e1057e2e583390cd20b2476a8a7c82bb02d40ae815f045509b627884e5089a229a135c67d0ff241a434d422b89b23b54136944d0f4a1e5411586851fea058455d8a2304d509b626c826d28e213645a88665098641aa136c6030d0a3fd45aa86650852505c20c8b4b0f6a1ecc13387bf051e2b5a115c16123c616345bb416188521e820afc4d9016a05740af8161045642fc40287fd1df6200c7c6944d100e1b943df87950e921cfc33486a10d0a3fd454f890b055619f42618321055e13d427b86990abe109421581a5060a09b48a68a0882c342fc40386e50cbd057e26c90bf1006201c37287bf0f2a057c0b0822ba3c642fc3fe8f8d289a200c3df88050f922d3c33e84c306421374a37841282c319a433e84c306421a642af8303271e42dc702415f8cbe13620aec0b502ba2bf422d815f15120ccc0b1921f0cfa24e20afc15f23c62c4a0afc4d915fa087c56384c30cfa116c352815f0f4a05820afc6650eea1efc15e85670d29057605a83390cd242fc3fe8f8d02ba057c166834323c62a1a0afc4d9217e200c3fe8f8d0f7e1e5419c86690456057c1a1867d09860c8489585ff05a3157c1c6938f115108ae27884e509e2182422686cd15820d0c536415d89b242fc3fe8f8d02ba08ac16690f7243d0b368f18afa845742fc40187fd1f1a1efc0af81619ed6487a0afc67d09860c841ed855f0939057619c84d909e213940ae91e3158a2e6457d415da17e1ff47c688030f7e1e5433486a10086057422d87cd243e16841f1815f0cfa130c19086990de217fc2b883071c0505762788609089a2b0421884c31d4502d605a815d1466292c5268ed514360cdc1468a4282bb02d40ae8a3f14d640ac4078f6f289a295a0aec0b509b205740b0822b125240ac408880f0f7e1b8c84c8a510cc20a3e8d38f208457136405a815d02c22254448867d0cc2130c1478bad045643fa147c6610cfa1a8414786b121d2164452c82a908b64184a26428f8cc2130c33e8891112a08ae40188070f7e1b94790869909ea13dc1e082090856069494c416187d6290443d887f0d02058433084c3211213d427b84390fde421c3f64161a7b62494407833108ba3dbc760815b1ece28d20aec4d9016a0584147902b1026203c40a87830dc61b940ae8661044a1d9419b8a2f0456285a147ca3103971984a284161948221ec43f8a290d0242d433084c31006422427a84f70f7e10cc21781a51e421a64104929882bb174c77a90fb02fe3b7205ac0b502ba2bcc59d946b101e3dbc0b08a9728962c820b0caf3167617dc7628b2102b60f84615415d816a42fc3fe8ebf1daa0574a35841c82bb42fc3fe8f8d15322bd4a258b2281730a641af81b30ee102d626c80b9016a3b540ae902b1026203c3e48f6f289a05840e582e50d0240ac4078f6f289a16920e5d02b102219943df8f210abe130c34081cb28c240cc1ba8ab1229a2e9c50841cb8abe288c254914d06e9058681588110f7e204c3e485f70d02))) (q (q (ReplayFast.packedGroup 6 0x249c0808349175e0e841ed87f11ab623fc27985731d69009e05a808900c6054c1aa8351036a037c0c680ff049e4c4405a845f036a0224186835106aa06340a98ed5055e009c265831f0b8e24d416588c3078e2ecc5114027855e3b540448b79118a009c05c8f0110e20cdc42c40ff816a117c044806302a60d541a881b501be22140c68ed509d213b41a680ff00e2132c18f85c7126a2fac1cf84e50c9219cc1f384bd1e66236401a40ff88be0c341aa8153091a2de496088c500b2496c93092d904f6171c11e8fed092a0bac438885f10ca1aac43a40df861a415422f8f29005e00a496184bd09960c7c2e388cf0742346c78f875b049d018e05a812f01120c34187819701be018c1a282a506b9018e097819727de13a41e880630bce0a8422387d3266a1b040e2406388be13a4097819707a2221427685051aca092c13f8403190e018c14890c709960cc4124911d0511037e77680b501120c3c79484bd20aa00c422f812f032e0c3406f916d0b8e132c23a8c8710dd037e05a8089061e3ca425e81dd20aa00a422f812f032e4fbc186868f09d213b41e0842b09ca11d423f847d0b8e037c07f86c10522431c1988412885721bc75c92c9190e1b0481984cb266e171c5ad80df114d104e82a802900623ca422f868f0606139423a847f08fa40cc2e38ca9071a037c07f8c870d820e8412d83db29c6356c3f88cc7112e04d4026803f197e1c3c65143db961e3ac45be911516e50f0615085db0c523fbc77f42a585221b043f4428987a23b643688d6b01ae089c12d85051aca100c1fb83eb027e47ac3219187230218142c18c6b07821c0414482a503410f46272862e87830f041dc8e9886ef226c70042c39cc2368c1618e2a86cf0d9ca018dd286cf05cc0bf8ce2867f3ef49dc43398c52189c1e585fd074d0cce34788f6854f0354979427391623ba46664245a7b2523452f41b19ada05dc6e94097836210d467681811ae902260448097016a09140d981b5025e1a3c17b833909963312122c089087905660b98d66811302d404b8089053e09141a9812f05ee08347a7865b0c920ad45e4827302b20cfa139c12f0c96484c34781191ba2020c1398333032d022604b80b5025e0bdc1068f4f0c922f241ad81b3036a022449841a196ca2d9c1128b0282530e2433984868203389474984511d5d03ce03d811881370b0c6d7409786b20d1405a835f01e6026c1538097036a06cc0d0409b9daa0d7c04d818301e606d40db80b509ca1a3c09482f7067201d4105810081370d7c04b80b501e60a9c0da81b301360686097868f1e9e0ce417b868f254a1224482839908ed026e07991f106be06d40d980b501361a3c19c85291981026e05a812f016a0d7c0db80f3036a068427285e70d1e192c17b809b25490d366ce8de302ee39ca19fc0870113132c04440f386be062c0c380b5054e06d40d981b7272a3d3c5e482f7110a0acc324808915c2132c498820b113e1394079423d847a392a153c0b508260d7a152c4f327a63782099cd7b0e821fc204bc0b5025e025a07cc45f099612d4320915d17d60e0c272409786ce02d409980f9054a0a9c04b81b306a61afc1ed89051abd025e1b38097069a02d2165c059036a06cc4618931078e18a207cc133016a402c1b3835f036a025c1ac833f28a6117c7f680f907a20b2c10887388267025c05a842b23ea0ddc02c83c9026605644694133812e0d7c215837706b2402c02c83c91262115496a81f5030a18242728e4f1aa6342c0998e8088ab01641e489310bb21e3c19e8d2886ef02d41b3837688730bac7218e2f04d234da215c36706ea02d207cc45f09721a2c07c43d182b2132c5d74367812e061c150835e838b17f40bac4a906cd03e622f842b0871025e15080b5012e07140ba80b506be025c1ac81b7036a06cc35d845f01f2104c1658bc507a22faa165c629287e113c1e68934847b392469b8e470df2375a0e2cd110bad05d67f6809681f31ce405a40b985d6029204bc35f036606dc05a849b012e063407c8175259212dc2ed81c501723d3c165864928823e0a0bac5d900a606d40d980b90d8205d40e28f4f0c92115205ccfef01721f4a07cc35f012e062417b4097816a03e404b8ef681f302d41af81b3096e126c30480f882eb17641298b2f07a2438a05cc3d5017103e60ba8cf6812f0d7c0c580b5093a442c1ac849b036e06d40d98fc10492131405884b7186e00ac04b80f9047a17f4a4f81f30c52021422744c5816a0d7c24e818b00ae126c0d984b707ce1a3c68e44b7a5fa0462254c5b11ff1127605a8ef71aba0d7a24dc35f036e02d40da84e50bb2126c097868f06ea192c17b81a1254a14f405c809a89370d7c0db80b509ca117c9ca818d0316126c2518ae108e224bc1f38cc2893702d41af81b50366062c7a786490111011e05d80471b050d9e31485db06ce14cc129423981c608e21a6ced5069908e611c8dd888ef165c64541c5838a4e2221ec0b51daa1a3c097819b00f210f222ec551293d115662f820b27fa24c2228c203199103e65e78c6f17ce03e461d427786ca0ec413b839a88730f6c8574159899a05620bac1751b0225ec1028c6329a2022c670443398d240ca217c7eb09c910ae21583db090d10ae23890de883b3cd42e344198d1e1142209d2fd23f504fe62e813e847b08f412685c487c7) (ReplayFast.packedGroup 6 0x28a0bbc35d00b7016c0b280a38b6616ac311924680b706b41eb86c904220004290851f0b0604cc95a9132802300042de85ab0a4a026412940018002140465c4001800211d402d85b3000214342d58011295218840518101248d028ea54850d0b6616ac310806582f6491a008c05b0b66000428685ab22de2284008405b800211d400085ab00b616cc32c8065048252a41738621048a00042d985ab00b60194a54862109fe143410c864d0a42028c3af82911019028e0bb80a280cb000402d850d0b560d842de925280b7000423a8243000214341af800100b601943af81570b6616ac8b7864d09fe13c42de8521061a20341408c87099e1364051d2251969019600084ff0a1a13c426f92c917aa307460080651761016e2d9851f0b56148431385828023147c2908583248d0006008805b049e06b40c18147000219342dd85bd0cb2028c18582a325220be202dc0110cb2016c127827f028e312417e427f80b600442d9865904fe4cd462483550482091213fc5bd0b56494c16c424f8022140c32b864d0972016c0d6814d000a0dcc2d9851f0a42148c99a858305fa235c1d683d880b700441a8835305b1004628b801100b606b40c883008123308c0bf8b9c8023016c00881ad2426495ca53405b802206b489f827f049e00040a3809105760a8c1208df905da308c6558c4118a6016c0a188ac8547051c18582d8849f484c00881ad227e16cc2d5824f0c42491c145cc2318f605cc602424f802206b417e82a30576147c2928241049e017c2de827f0a42160c3fd828a85fb16f42d5925905b1078e2d985ab03c5004628b8011035a0bf41a783050322484a182c011035a0bf41a7851724260c062dd85bd0002065405142fd8b7a16ac16c925704a500460d684df00210b662d9851f0b5614843138490802319342d986570ca6147c2d5852104864b243138583244e0b640a78b95016a0042165c2051285068629a82b1033e068460342b1856208240fe8c44856331c40fd8c5080cf00141b9851f0a4252ac03342afa9562722152c04313190a26144929118950a8e92b85bd0b5648cc0718250851731044568c52849f3d6c127426784ce382460c428980a2012c5d4427f800a0ee41dd8c9684db124c37c4267828a050c606424f983204e45ec417799ba497c5f88177177905e65c88313170e05e45f8424d800e0594875424b953a001a107c53d09a907de7958b8d05ee1a349d141c586162e320d8c9190ac62472099c5b30b5604ca0c0c5b30b56060431141af80e201bc364417b98462f540bd824317390686604805f000a00fc91686eb0e7a52bc0fb419f833e303409b8bd8833f04d40a08bde8303525431341759cfa13cc73f416b8cc2099a099c4a5026505961a0800682b32324242413f88fe413a099c60d18a904069268b87181e06045de40ff841e0bea07cc0e91e1d03b617b82b103e503960a38e0481bf2f4c6f040dd960e06c40ac8d7481b30ffc22640b987fe481205ac07d010248aa04cc77909c9025e1b3839081271a3c17e40898d0e537c45f407599a60204584401188fe3ca466f8300800f00440da800680c730bc0b58034800f02240a98007016a04bc347830d0077117c95289050971004605a8089000e00ec008806327cd004605a8089000e00ec03184c90021018e0ab8219025e1a3c76a819b033e51dc06e890528ae12fa008c0b5025e00ec008845300c6014c044803b02ae001c05a80d9012201d45e1832321d25164232868f188d0046031803b000e022405a847500ea004476a830d11ba055c18689070d1e2f0c006809908e2014c22f84cb08e62de404b80b9020e0ba4159838f0126511c6ef40b98cba13942d6841081271a3c9529395091a1f741b183a30126158c5874097817a1a3c952847308be123415186290bb616d436d854b224a224c2938f8306c6024e64c85b706ee340c65287730ed61d1c38b828b08120f12008c0b50076018c044805301b2004203ac0070335018e003819e807702d4003806300760264024406380c6141400381470335018e00380b500c6024c024c12f0d1e3b540244063800e3e2405a403b816a001c01d4049a8b20f8a01dced502560c12013c1fd009100462658b78800f3bb404480b509d2009c7898187000e025c1a78ed528b201e4187830d0d1e064c0c8939709ca0fac2f3803b0022107c1fc837700c601d41298ed902da170407780b9175e3c3c07c40b988be4e5c2db84ad08d212340358b8f060e11cc09f80b908da48c438f87190e3a1cd43b680df113a05ec00b8d0e81bf366c6d192931afd02e66f68e1103fe3322031c0b508be0cc427484ed01120c0c9018d1b0252157c260800d03421fdc31640118bce117ca2c80ed175e0e0c265876900224144901825280771e045d793fd088205d2003ceed016a02240138ed526ba0094187830d0d1e3c4c27480070522235c40683a101f1001e013818706ba09241268331012602d476a807926ba00943ee81930322022478984e909da4d740838025061e0c343478303091a018c57084cb16f2030c07280af09ca05947278d9d1aa638346598e271d523a74235803b027607fc2ee800680c712b40ee935d08ce024c03c868f091a04fc2e3864f22da115c19c853700c6068409981af1ab5018e1c6813f26ba119c077848d114e09b420183eb015e)) (q (ReplayFast.packedGroup 6 0x894337845f0d521a3c13f812f002206341e082bd052a24c45f584cb083900461a282910bc60d5c1748010844b13a454e8007132e13a454e83d1062a0f642dc822487b3001c4e143d1953a13a427683c5800e27121e0c60503e2156488d8b8b043a0f2c07381531186036c13d43ad8bd60fa2032c45b00c90e6e33086792741099e13384f109b226121c8c12b0a25099e4c280071dda2b3c56584e504ce29bc19b83411ce20ce43058acc84cf099c4c2438fa832001a1c1cfa9161d0dee1ca851b0d4e116c1f087e325761bcc3c385190b250dde3d486e50f32487c27b84f517a23e721a4c36112b20d344ab8345129e0d244a8866f0bc61afc1bb894912aa27ac1ef843110260fbc3e789530ad646aa1a6c94f06c225644a391a923d225341bd833506990dee4a7836112b20a344a5437786c225642fb894a86cf13042e34361a3c625549ca894f129a0d244a8821f12923fb44ab85cb23b620621a4c3490fd625321a6ca9d12890d261a4945d12b10d268e3909f129d004e09b929b04d21d3438b8737002622c219cc24d051e176c003818b0542424c199c30b03ed0c9e1858006845319c400341e38cf219f44d741d1845a08a20d7c4ff025506b61a38ade830345344da412b89c204aa09fc29127cd04ae0c0812b0a02453a095c12b027e26e4278824b09b105ee9d287d682f31a0c507413f830204fc280844908962de45d18f08827f137c217813f025606b44db413f89e21362095c13f0256276426f842f133e17dc0bc412b89be06042808ed5025604fc0e881af1eee078a09fc4df02f50006000813e8473000411c42bd80020af2191c0010af90c76000831c863f000461c431380022e22187c0011ba10c1e0008d62860b00045fd409f8002027a180c0010eb90256000809485fb00043e342f9800214aa173c001258d0b86000932084e3000413841098002042216fc0010c39040e000810285b300048c042c980024362158c0010bc90abe00082de85470004200429d80023cda145c0011e310a260008f10850300042e2427f80021972133d097000d094e2e594248303137c0c0424f8abe3e6a095c12b26bd09161b2839a84870cdc164423f8b96174c4c641d1935e27644c8901d13750686896944c830306848f181808343145c27481a103a2263c4dc83df137226b422d84d70f5220544ec946b133d07460d081d10cc2078ca35880f0dc640d40d7c1af130d078e4ca8993203a260a0e8c991137640744d741b192e60cd44af41a189e21364274851680c70adc031419f9e9a40d20c0c1a1030205ec4db89d513ae427c0cf4181834206040bd89d90bda10bc0bc4181834205ec0c081ad900226ea0c0c42f02f619840d785cb030206b20d7c991213e26120d6d01b135d06862758516833f10bc4d541819eea02644c1417b89e210bc26c41799372263ca2d89ac82ef0d04877414b8bda17dc4ce413397920cca087c5f9094d016e26f805a821714246c9410582e244e2080c0c518b5029e149837a81470d040e840999eb228847cb409199aa310a036c04b014d01aea458bf280cb01949d34067818e30d2004c009122101962cd859880bf04e42ce405b8bbe10fa008c4bb10e50016100881a800332c493c80010022195c326805b0a1a01c48ac948b030e00140b28007240231ec641849506323012008d2790021016e00094d3035e016402b80550a4232ac5f694ad11de324a008c0050002008c008926100b50016000851f0a42212441f8841000a198484c867b0ac613048ee405b800201b4035806f00e216f432c816502f20c9c5d74005a9a606bc02c80550a3e1484418883f000a2102008c011000206bc0f1816500b611d4080835c80b706bc02c80550a3e1484a69921911d606c45714011800206bc02c805700aa193432b85210022522c02d850b17d230f202dc00100a6016400886570c9a522c2788bb529ba13644154011800206bc02c805700e213fc28086d50022538c02d8067197a31ec12080912449016e2808001035e13fc03886d50022538c02c8057047e019a008d4d3035e016402a851f0a4223cc4968937000b158c571400199720044000818b021d00060008099020a016c04c80110002495c00283730a3e0ff415082ae80b7026402d86910a6a0044144800108ea0194002803f0cb2001c15d80a305c2099c120817918ce0a44a4e82b10322017c94c40a38002495c03294a7227e0a2a02dc09903c601942d586451d9e0004032805b05150006051801100ca1964000810b1e4646e2085c011014606b407581328003000432b864505421c42051c01100ca028c080c659000e040412082e680cb00441a98011013201941a7810588ea489a032c011047e059404c8005007e042c34882890a6a0414032834f0532442c6f5819100be067c7d181a082670f4c47241058132004411f816500ca0a4c6f5810b0486524c14e86910a6a0a24002803f035a22d4098814b02ae017c463810517ee1ba2085c1650147078c04cc5210a3e004415085828023026400885bd0b5649641ac409982ca028c28f85210b060604a4d405b800244fc61f84e48023004402d9184802300440d68177243a000432b86590a4a34e40c5818702160262008c177035a487400085b30cae19642d5816502f6183409981870216028c3648217002105ee28f85210b06) (ReplayFast.packedGroup 6 0x2e1e983cf079208f2004ce2f04f609a443040038006375c18383b08007000c6fb8dff1b6603d40058e511bfe36cc0528137091a047c38f873d00120c0c040807d010a06342508d371c86409c10b8bc51c3238bc1348c9c8017000c6fb8dff010201f40528303010a002c19590268017000c6fb8055010a4562001c0130006002c028c3ff1c9d002e02f8d37018e12b405281410026000c0ad800903ea015472580511c960fac0fa84f31c9e39342018e47077211d40058d8280a300dc246806d1c9e3584201805108ea1e7c7268e45098d01b624680c71fc2042a02fc013000601b402f86c080db0fdc727405f80120294181808518ca0b2416c86050e720eaa028c3ff0806392c1538e468027000c1f5815b014a33d40098df7145a050437b4013878233d400480a503ea34dc0288df71bfe36cc09b80f500261c4c0ae40138026392c1dc83bf1c8e393483e84a11ca1014669b84ad19ea000c1f58009014a07d4040807d00aa0504082923d073a10947258f0f0bb21e3c79a8e47077a0eec7298e4d108e3942001c009014a01f4042805500a234dc068844f1bee05040ad81f500fa0214725805f000637dc67a8a2d00d9000e6fb80b1005a0e942468003021736cc2588e508007031c0a080f52462000c38e81cd05fe38fc1248e1881a3014469b84ad001202940fa808100fa021402a8dff1b6604dc07a80d119ea02c401692051c96032c02f83a5091a047c38e92f305fe391c70c821719150346052810b018a00e40528dff1b6604dc0fa815f00bf0ee41df8e471c9a11c4727405180a20f046fb4051801201545bf8e4b259233d40fa8e51032a36cc15e92c48013029404280551c9203441ed8dd7001237dc6ff8db301ea014438e870500be33d4728818d1a6e4a9c9028e4a80bf394401c80a51c9200246fb83db1bae37fc6d980f500a21c7438280d103ea063469b80c5254e017c725923f1c9901466ff88b11b6500261ed8e4900a202940fa8141001233d48098039019a0fa472583b31f450fa6042807d03ea029472480d107b6002467a901307d234dc02a931487d305041fe83e91c950ff61d9806c87d3015422743e38dea36ca004ce4f014a05040d180d11c9207d4042805501724b242728e4b1a6e0f8c1d98c1f00110f8e0688e4900a202940fa808500aa02e496494191c96115c00380b5076633f46c143db9c9e0f6c0688e4900fa44f41f183071bed0f8e67a8db3019a0f8c2498e4d08ea360c6148ff687c702946d9813703ea384c63a871f000e1d5497243db9bfe0ec60528303279637da1bdc4791b05046669b81951ca103460688e4e8217004c72540d19c92014405281f5021633d401c81191bee37fc6d9813706f6392c06883b31f420c1c38e8dd701ea22c21bdc0a5023237dc6ff8db307d639241fc8e4707620d941838dd701ea22c48248718860f061c7284119821633d41f58e49014a07d40a080cd0232392c1fc88431c8d0466724805107660e748bd8dd70dfe04649668017802e34da08cc017183d042e1f58e49014a0ffc2018e4b1c8e042c08c8df6821739240528dff1b6604dc08583c1019506161e08c1e8233050406a810b83ea210a05dccf51bee30a4516817f256638fa052c30d1c79011e6eb801783263942009c1f51bfe0c0c0098cf5002e0d64124833d1016011a00bc0850606004c67a8c65014a37fc6d98dd701ea04dc0fa811d0e3e1c643aa87350eda0c2415d80b507d60fd41fd8e471ca20d6412483071c32042c00b86191ca502966ff8db31b0602947fb4013823237fc6d9813703ea020404280e90176394c10b8bc51c3238bc0098dd701ea047438f8755225e360c23e8e4e80270c0c6ff8db3030a34dc721804700260aeca2940bb860607d46ff8db307b6360c05d837b1fed0f6e23c86931c99046618181f5010a391c08c8e53077a0f6c00382bb07c602947278475204d0f8e01c8dff1b6604dc02681851a6e031494c43db9bfe393c6d986931fee393423a8d82878306347284119810202140748bc51c5e37fc6d9811901ea03c46eb8d83030a514c69b8e430576004a08ccdff1b66020404280e9178a38bc10b8e19026e07d408e871f0e7a1d54447912f0612096c6c182bb023200a472182691dfe34da052c055014a02e4727437b8576001a0c7c3d517890156727805507b639320b7c18f06bd01560b78db300aa13041bd812a82df393c0b78e4b0a0239420b7c16f1c9a0efc1f18d370782393c278812b00b23924249918d248505be0b784751c9d0f8e02983e302dd0f9e23e8e4687c70f047278475025505be0b78e4d1c9e0f6e27f8e5082df360c1e08df701aa107c72784f109820efc28b816f1bae064c0958d3700b2392460f8bc682df360c07880d502de4a121ecc2db19a10f16084935c8783393c1bdc5031ca1063e176818f1c8638bc69b827b04d20d2210ec21d1b650af61df83b3077239347248e47094241f210ec1911ca106ee10e88c2824f049c34784cd097106e60dd81b9010d01b6045804b019a00e40368fdc80cf099403342478256145211cc24704710a562768036844b1a0c1bd401189d213b400882250d520c041e24011849613a454e899709d2258c4d883e128d6204c2fb8679044a13a433786a700220d241a3822110d20cc42f186bf13122ee422689c10b9a4fa2008c4e91072)))) (q (q (q (ReplayFast.packedGroup 6 0x8e2e7906c8037006c77688488037006c4268023108a17b42e5802502b63dec419402580ae014c5e493ef06aa000c13d82eb0699008e01191f100de210400d884d02b61edc419402380e220cc415801b109a0094418946b102a1b9422f84e90046068c02c88391dfa171a012c01b109a407449088290abe158c819883e804700940118ed502da4fba038c84100df016402b85fd2235006e00d91e31089006e02b801b1f66207a00dc06f0aba1824038858b1082159402b8053003501b62f7942680c3088411240558a0606ba025c1751bf900f6008803c808f1e9c4098ee4807b3b544bb40178d1a162a009d055042a00bc68d400b8e2a0442004c04f20ad000e01e8d37008e00f469b80171c9600246fb801319ea03340058fcf000639340258db3026a015407a8171086e0fac5bf8e4900a31bbc94140178026002c7e780031c9a012c6d980091bee005c6eb883d05ca1234249907d1c91004e0018e4d001237dc0098e4b09e60182009c03d1a6e014424680031c9a012c6d984931c9241f4723800b0eda01545bf92df07d6004a030c05500da014601e8d372592000c72680091bee012c6d980171bae0b940288e4a802f00f400b400b8e3200246fb804b1b6600f469b800b008d000e7278475007a34dc0048e5103261b440048df7007a34dc0018e4b1ca2064c6eb80d500960f8a001c0091bee012c6d9803d1a6e000c483815102ae360c71e80f124de1c7c38c87170eaa1c34392912f00e6419c70c8e3f049233d2025c119007b018401e8dd70012012c0b78db28097393c02584751b0601847fb404b8096123401e8dd71ca206446d980091bee01840638c74809700f46eb80091bee393c03e8e4b263633d40458e4d028601845c28081007a375c0048df71c9e01f4725931b19ea022c01c8e511c8606446d98e4d02860184025800300aa13bc87383611f7609a49928e2f1c9207cc24981bd1b5626a409092b307261c646c180f10dbd0206004835c80fb00246fb8e4d00c2031c02a84f3077e1e74036c48d006d018601e8dd7043a00246fb8e4f00da393423a8d8302fa0182036c03d1bae00246fb8e4f00da38f405d931b1c96015403e406d801237dc09a80070576393c01e8dd7018e012c02a806d08ea393403e8e4b263633d40bf8e3f05ba30543a9928107cd01f609a84f3077e03dc2468fe3024101b600382bb0226360a02fc48d1c7100f603e805f02b602cc0048df718ca390c0cb82691c5e0bd41768e3d028201b47278007007a11fc2378b8d05a609fa036c0091bee031c0ad80b3033a065c02f8e4304d238bc04087250ec2015471e806d025e13bc362834a80db00246fb80c700fa056c059819700be390c1348e2f01021ca43a887271f9e0c6471f806d182a53241844081801237dc1768e3d028206a203ec15b001237dc0638d830da201f4386872718d901f66c1800922e637da02fc0091bee2234381871b00be002c6d9406d849245e467a405f80be00246fb888d0dfe1c9406382ed1c7a05040e681a900c3059471f405f816609ec71780091bee2234381873b111e38641a4803d82b600246fb80071ac205cc16e8e3e801704d489340099bfe36cc7288187031a375c69b8e4301ea002c717827b04d20024381871b0e7622c4937888f1c7a360c70c82db0033001c1a440099bfe36cc728818d030e375c7218009001638bc00c8e4d02aa34dc134848d00aa333406594cd1c95006669b8269091a04e424991271c921c7c38e873d0e0a333403080cb03ca392c29f93248017394400590e70012123402a84ee801739440c68d37030e375c001800b1c9a00f40f9853f00be0f4c1e783c90031017e0aa8009091a015426a403d801639340aa8009091a37fc6d98e51030e375c07a818d1a6e013402a8033037a070470c803d03de2a1472484d5011e0f4c1e78e4b1c8e4a9c1b29042803339247258e4706ca02a2005ce51030e375c6ff8db301ea04e412c8009091a37fc6d984931c92002c7298e51031a000c02a8019078e392c06592931c32070402f40198032017e45d84ee803300cc0f783a880170f2c22e85510ad900260018e51030e375c6ff8db301ea002c72680450e3a1c140c68d370012392c9538e4900b2032c721808f255e38bc666825b003224c41e583a11ca624fc9498e18803339440c38dd71bfe36cc07a800b1c9a011438c80091c962f940c68d370e3a1c1404780cb016e108421492a71c921db409c907d1c8e1c2400c83cb1ca618a410489ab064e38f200cce471c9a0e94009c36300ed00267288e43031a34dc009801900ae002200cc019000624c200cc0131bfe36cc72881871bae03d40058e4d008a1c743be818d1a6e023c026800300aa0ebc1ea83cd078e391c724803f06ca091400c853f0dfa06f46f984ee8027002c00983c708be171a009ce5101d237fc6d981871bae03d40058e4d0272390c0c68d37000606cc4988c9f1c5e09ec1348865103e058c2e8400b9bfe36cc72881871bae03d4721818d1a6e068c001805518ca13040aa800b0026107c0748087193e38bc13d826910ce2184171812309f6128c24f870b179212f476a83130e3e1ecc18182a9092a001c428873d0e920c648a4888f058d004e7288187031a002c001801300b224c2009ce51031a392c0658dff1b66061c69b8e49047a06141d9839706f5) (ReplayFast.packedGroup 6 0x14e0d880991dda01b402981db03620264776806d00a63ddc10e8349043e094c2af85650301087604c81b11dda01b4029821d043f1f5c75f946a843b3ddc2e688ab04a626cc2af8bb71daa258445c897480a70f742f785cd13b226e433c93c100a6204c3c587cf0836183c0cf834904ca373c640885a833f157c2b2819e83b719842f785cd232e20143c187cf239222ac30783730a3a2732036d14f013206c41f5860900da11340ed83dd0bde173427390b5100a1ff43c587cf1f1a105c307838d0abe15949c789a91f5626d2036d14f1dda02640d881db00da13ac14a406d8d420fac27890b5100a24f403641dba29e3bb4275829509da26b410f89b880db0f742f785cd0f061e2c3e785a707e23bac12f806c834f113420281a683b315845074099835a1abc0d883eb0c1202642268997216a201c37284f909ea068c26084e5114d026633081d90132139c4c9901b132907668a78099934202644ca41b187d634b421181b103b226840ed84e7132a40744c941db884607648a789a083b306c4330874f206906c621181ad9dda267a0d2ceed1385067e8a689d0833b19840ce8f210abe04fc33e84c313761ac41bb8806833b19843f78f6f0dc626ec85287cc827f174c2e789912066273202bc0571356011c8f189ae80af04fc02b8348827f011c87389ae80af3bb44b989ad0cc2264c4d185cb232e3cf440286391131011e02b89ab033a015c4d5813f135a25cc33c819f06920d1c8768811101e0c6c4af91cb06820ab44d385cf10fa14b44d4855f23ca011a0cfd405008d04fe4d680571356099c0cf83490526176c300813f28223f04a0d81e903da4b241a081db0349067e4b98347027e269c333819f21d904fe02b89ab027e17e42f98349270626a209fc5d300ae26ac4b9813f0abe15dc33c89a9035a0d2445c81d912bd06b62e993ed2822257c0ee91950f72151209fc5d5027e3fbc1a4413f91722edc4af405780ae08744d2895f12e604fc1a481ad135a2e8433c8868835b015c0d6413f9daa015c10e89a5036e06b409f89ac835b17b42e581b125a5067679f8047934a08744d58827135a268c0ce8267008e264a0cec6790cc21e4c4d58ec302b6422c31e8ec5033a0d2414c89931eea0a342e7833103624f844d3419d92e619e489881ad0362173c76d89a6808f268c4d283df0d8a17dc5578bab008e1084277815b03461e2c20d80b30339018e0b4806280af1b140f18341055a472c4d385c9045215ac02b42299dda26b42e582bb0bda1b14416882f03c615ac44082530c22072406b842710aa0efc165421d848a203c3718813043a0d2411489ad047a257c6748331046206c211ec245102608741a48229135a4ecc8e589a9132650344d3421d847a091440786e3043a26b42e588b912be472c84c89a6843b0d1c12288130bda3fb4133918f04390916a358992845308a43c585ed13463af44c9838d239d08764d3821d134508f676a897284531f3c4d4856523563fb413341a78a1e04aa0d2c293044e4f0a0bec06d134105ae23182b904fd010600389b680330d2400c8041283227ba020c17d0082279c3308019057605ac4f184c30cfa215c42984f709ea06940d3822910061efc34c8f2104122a9a114c019216a42644ef8edb13d105f602089e70cc200640b589e30f661ec43df86e31e4242642af8bb713d10106278816b00820d220b5c17d02d60e3c4f7417d82fa0d844f8417d82fa05ac4f78229069105f60b589ef047a13844f0816b13de05f4409824682fb27b43e7906f13d222ac0be423d93da0914454856513c205ac4f789e728d6204c3e78b9b26ae117c337823d13bd09164f089ed0bda1a2c122946b102627940b589ef13ce1f3c9ab89e90cda1aa410e89df08be138c2f1838904fe00345f1424593da19e40b589ef048e204c40887c10f7e138422f866f283e40b44f4423d89c6178c4f4800d208905f67f689de82d705f44f3823d13da172c33089e50d6220143fe87cf1d7e4f7c4f889e10cc21e140b582d11c0d05f64f2824502fa277c7bb89e082fb1324122823d09d206dc0be841f0cf227b42e5903913d227842b5872f27810916a4089f0847b08f48f189f0847b09144ed8247101e1b8c11e424593ca098c4f485cf0489098e4f282471eb23b6c4ef4247a8d62782122cf7513c108f685f8348837313a40dc423388b6101a112c63509ad082e1058c8c84475264648401f8bfa112400f421d87be10c41f74215895205cc87141e599de3c820e8ceed131d073605282c880ab1984131401b803601520d7c01b035d06e600d82468353006c24b4185803606e20bfc01b046505f600d839082eb006c0e8412b803604aa031c01b00c505ce00d8bf882b3006c0ac4171803610ca0b7c01b126105b600d831c82c7006c111415f80364fca0aec01b0ef1048e00d8b788243006c44f411f803624aa08cc01b1825044e00d83048223006c3ee410b803619d2082c01b0efd016e00d805a81e3006c18840e7803623ea068c01b06fd032e00d92a28143006c05040bb8036119205bc01b11ad02c600d80e68153006c46940a58036232a043c01b1191020600d8f26806b006c01a407d8036021a039cdc71b5a13cc6e240578a5a1f6a00dc01b00ae001a038c4151cd101be0b588a880b3476435b405786162f22029c5ed0c25009636293db0705)) (q (ReplayFast.packedGroup 6 0x600a801d1cda03a4000814d001236e473792831cee39a428483c7264a03e422785d902c5009e01c802700a234fa013c0091b7203d400a801d1cda03a40a6808f004e017406280c919f238fc050803f1cce0f341fd92eb00fa02d40168bb7071500fe00e8e6d002a05340508e790e3200246dc803f1c62011473483c701624eba022c541030100fe00a801d1cda03a40a680091b72013463e8cc5041a0f1c734836503021b7c29f81bd03e609d413782a30129009e04780091b7204e438e87050e3203d400a801d1cda03a40a6804d199a096c0228e3f014239e49498e1d042601f41e683c71cce39a401f83650302009c36f853f1c6206f40f94045801236e409c8705002a007473680e9029a01349558e31031e39e41e1820725264a043898e1d1cce2f8467c401d800200540228ddb003a030c06d80e11a7e33e42d78e6f00be1054734907d1cce019c38c8fcf24ed019e0228ddb0b5e39bc0048db90272449a02fc009184e36e200ec5af003a39cc73780091b7204e40228ddb01ea11f473380511a7e1c2412c4051802a063473b401d9ce639bc0228ddb002a05340048db903ea014467c847d1cce007473c88c31cd209b40ed8e7680a339cc02883ed08fa399a028c1f5002a00246dc8e6f027201146ed814d1cee06347328d3f00a239543498e791942230c0384051802a0d54001826503fe070c70e82db000d01160108014800300540008021830e39da000ce77002a01446ed805f1cd239cc25784ab001236e407a80211cce16bc73783bb091a00540a68c7d000219dc18f80450512387438e82cf1caa0bfc9d880c31186086c1ac405f9bb600847338365001236e407a85af1cde0eec2468015008a490c0c087190e3a1db43be807706f210ec1f58563084239e473680e927c901462818e72802b005401cc5af1cdd005600a8e67004311f4739401d840e080c0344015898237ec04e8015001236e409a83730776007471f80e30072008472a814f00a206ec0828e692042124c1b28ca723fa376c1f5913c80a339e410181fd1c3a0f647184021802a0804010401d9bf6034c01c8205003a395201cc4c1002a031c0048db91bf604d402692810e3a00e48108e732636376c05c80f5078e4a0c7344039801236e46fd8135009a4a043cf872b0776026200ec20703fe07e470e8e3105b6040c82a4015801236e46fd813519f20334739847508fa39bc73383bb002a408401c8ddb012e03d402f8067003a0144734401d80064c9400e820703f239e42a88e30803b002400e8db880cf017c7398475002a4084737847d1cce0eec6fd8cf9019a031c0048db9026a01340758067092639a41e38d51074a057c2278e7906c639541f58209189d019e02f8cf90072376c0468dfb001236e407a80971c6a1c643918167062a015a02fccf90072376c6fd80091b72025c066813500bd00e67398475002a408423e8e6f08fe11bc67c80c71cee00246dc8dfb026a31f407d81931a7e022c06a824d1cca019c71f80eb1aa200e473483c705123c3c1f9844f0bb2186c16f8325013d035604580091b7204d406a822b1cca3eec03393251c7e39a46a8803881ab08ac067c2b1000d0056739847d1cce33e40638e77002a0fac1f68e6d00760ce422640159ce611d4737847d1cce0eec06380091b7237ec09a803b01ee123400a91fc818f39dc0d78e72802b0054921409d819a035467c40099cee062c00440699c7e00861208e1c801337ec04e80c7019e13c40848e6f204239cc034835b0322376c73281950292050c69f808f00ce38fc01080a11cce39e401f80dd199a1c0c00481b0821306446ed8dfb018e39cc68984751b15033e6fd809d18fa0d6c0c88ddb1cca033c0ca8d3f021204ec1738d8a82131ccc06ec2690361033e6fd835b0322376c73280c7013a39bc0a181ab0e4a1bfc0ca8d3f011e4abc0d840c7818e065469f409d86b631f40c880dd028e39cc178846f062501a61dd83c3076a04247338e791cd20fe404e91230c3e4f3422640398272124c7338e79076e00e402680cf1c7e0874335876b0ece1ddc667853f0a8215a4718821f00d108760268e791cce124c09c80cf1c7e13041db8039043a1ddc9d8856f0dc203341aa8dfa843f499c0628d3e819f0edc01c80cf040e1ba4370876d0eee19ac10ec563199d04de098813700fa0c3472a40d598fa035406980c71cda38fc69f92c90bce0fd413886c083bf02949c041db831a34fa0d8c2ed1c6104261da83bb1cd20da473341039cf20bbc2988c7d02120abc08184632295069621c834883034a0c3908493199d026626381ab091a03da010c219079a03ac010403d85ea0be201dc03b153a00da01dced512ee069401d89c10b963bb42dc803d0692026431889c481333b5477685b9006e1a1c04c403d92c6069401d89c11daa3bb42dc803d19d220143e787c90302167c11385cb1f6607749b88faf137d00f60d289631daa3bb42dc803b1382271467487fd27663afc01e4181834a258c76a8eed0b7200ec4e085cb19d220149d989bf132e385c4d840999daa25dc01d89c1034a20d441b8099069217c401b908d132e077c4df4099852a432201ecfa9137d00ee01b803d1daa02641a480370d1e04bca0880a708be049c0f4803a81331b644e28977068e00dc0d290ed101e0c6c54e896280db157c92090331315) (ReplayFast.packedGroup 6 0x32e8cb88050f9e1e2c2e584291e7a373c31c885a8193260c029899c818f031c3cd8bca818f33ac68484f319ad031619f84da8187116c33e851b0c7e1632054c6790be63ea440988110f921efc2a18695071a0d9a04ec5ed02f6183a04dc30b00d102662e789c880b3172c02c408583ba1ce201ec35f06062b22010c6bd0075003e0078069001e00249ca8a9d000e3b545b5802f296d003e04c818d030e06dc01e8351000a00ac0d981b5010a05bc1a280030172026c12d800f013a132c054845f09ca0d04058802102523ccc0518583058502a66f18e5b1b92354c07a80c904e502760028351010a05bc0bf809b809a1062042c099031a00f49ca809b036a06cc0158085036e00ec19881a3017207745e28629083e113c2ec94430f1e17a47f68171015202744cf822f133102a64ec813f0ffd027604e828d045e26ca04ec9cb13a251ac7b493be8137021404c818d036e00f49ca83510662001401581b3036a364c04d80b9178a02744db899d13ae0a344ea409d891a1fc462b80211af5026e04d8351000a06cc337845f0e7200840f585c71e6a404204dc1b7007a00ec9ca81a30982003404d899d110e275a04dd395013206dc57084a306a2001401581b3036a1ce45df864b0416079c14e80270c52048491f409986a200140db803d091a00ac0d981b500062a741ba873900420264058802707922414105852903d6075c1a4809d04ca02a462b809b1b6d02a668a8da30e5a18a4051409d9b7631646c7403d86a20272007c27b001e1552002c189005600140c580c3015200f40c180031c6e35546f28e290192333438386d6807b0624015800504f6030c0c580a90692001c185803d05ba01a201ec005031200ac13d818b018602a41a48177000d003e0c78790800b003c0a38007018a0d4406181890306062c01580031aaa00141248c611a19003e0c58cbb018a0d440c1818b0186062401582bb0006355413282f31cbe35546f280c9199a1c0c3a8800f028a04f4759803d1b41031617680688187062c74140a98aae34ac1308d32808b170c11b8235023d00be017835116d500be186816f1daa0d44004830b00560c340548b970bda022c332830317de19e476a80c312fe0d44004830b00560c340548b9701161994181802f008a272c2f08a93033e0d241a38507079a40f2022c56b10aa0b146d1402f9daa030c4bf835100120c2c015830d01522e5c181905528a600bc02292a9109615ac18c8de681873b541a88009061600ac18680a9172e022c3328303036a03140919055018600bc02280c681530d440018153042a176c05482510196088c2bd8601127e0d2436082ea818b19e476a830b01160d44004833503c219940158303036a048c06180c5079a4824063c1cf25510316045833503c235ec162885525520e1c90440c38bda2fba05cc27b034902d62af80548163001c04540a986a232b49fb81732669028e9209222813f3c4c82a80fd0651027609791c5000d02663478f4a812f0cec004408f8cee287c2f386772126023c1168175022a0562047c5e72126094412a81d5015a02bc04380e68117025c4b5809d12d2172c047809912b6137c045896d12ba17dc41088230cf251ac330881310221f043e787bf035225942b587bb28c21114564825326d20ee40a281ff085a4a6204ec08f0132256c26f844305424cd49ff85fd1b0a16240db84fc8133025c4b5895d12c2022c7bb896c812f46dc047c08f0076022c4b6896112ba17dca358813101e20543c58f6f0dca025c4ad8fab23ae3e9c765895f071a11641b340979fda022c4b6896112ba17dc4b58f771eea0a344ad8f710b9e0cc44b282a1206616042bf855f02de3bcc564408f92ba2584045896d12d2023c457896a811f25a4029808e812b25844ae808b12da3b344b583e10bee41d47ba895f0b9e3f1c4b2408f9fda256a045c95d01160236a2e803a8117478c4b4805312b64e544af84291f7625844b383e10d0605e40ec855f2066259203bc98f00a62752016c34100590056280801480270b6c0094045810a011203ac3e5234901c6356816a80d7117c093406986b200ac1ad40678d1201d202fc2b3038d01761878d3480a302ec0354039866e0d0a019c0a90cfd00ae0158fbb06aa453c873829b0316334a015c03906a60d54015800705ee4c240e2868d052224fa015c03906a60d5437d8bbf00663b7c0154033856e08c4076402b80721bec0b7835505ee06dc01d835300120a44150805117022e5c01581f30066013402b4033898651849548579008900ae5cb82f7177e00cc01581ef038204cc02b84c328c21a7c9544051814607da01cc0510306062c1a98355007207140a38004807301440c1818903160d4c004803900ba090409780571bca3a0c6868d55063204044c0897f125225d202ec35303063b0201cc35506a65064780805d1e6600e4879405d80a201740c1818b06aa00166f28da11cbe0014714405da832051a028c0070306062c1a98009038a09045dd8de4809b117c26583a118590116339838725b64c9a01fc64911a900e632082d4805b07141858bd6804f0f5c5e240219e52470a00ec1fb037e0afc16b848a802b08e430d80d88013000400490ef000d00260008d8b00123fdc6dc4001802a00040108dda800300246dc80f5002a007473680e9004e00041e981370239))) (q (q (ReplayFast.packedGroup 6 0x50c4021801301b6000498288030f7e198424681e300a6011a014c0430026036c000808b260a200c3df82ab0cc212340f186a7007a17c424789d3005226ec4e6901b008f06a44c8403d8026010c07a808b01b619841a493b313a6011c1d6402da766274a009c6810002004c1a483470bf23d544078759005a176c150803d01161f9c042403d8682424c185809f066500b6340801306920074008c001011621a400880ec803b0d0404d4013844e0a44021848d003a00f430080a700ce022c1a0828f09de0c8c01690ef0026023a033c067007a00049d9866923d2265433491e9066a18041138681205623344098595050a26d2033c03d282207740d693b30a8e038201ec00102963d8c40786e3261e022c03393b30079019e982866923d226da00ec001022e00740a581b7276600b404582ab007a0cd43348067139e08cc4db40678d023b9a01ec03d01b900b61138291068200b46bb401d8002045c0a581b7052201dc11f93b325a60074198946301d9010e02191e300de51747dd803b00da26744e784c3114a019a036c0430b96478ca2e803b1f7601bc1f586610cfa130c02686b310061efc34a856500d901be24680c928ba00ec22680210986072c1528ea680cf272481980b5136d010e0d6945d00763eec070806701ba01dc21480e907c2010c0bc91a701a9019e0d68fbb01c20e542fa945d007603a4261845b0f121fcc3cb841f049e0742021c68303b1008e2e58098803313240dc400181c61984011897d12e201349fd88050ffa1f2475f800100ae40aca07832f13010006071802312fa1984021803b009a4fec3fe8ebf00a600644b881e1099251ac26f845f130242bc044868709ce3e3c16980008047038c021803b12e2019c4c089751eee008c00c406780860232032c17517e9010e4b8897500862604071802f00ae1b4c021898101c625f4846806e8087038c4b8804311d225ba021c679008602744be806500ce038c33c8043013a25f403280a9101e1b8c40887bf10261f2433081e1014625e49ce9033071222a42af85f30a8a2b2419081dd060613040498147202102a640786e301c63b6c288409d901e1b8c071866127f60cc4008809d055a022a033c0e30cc20a8432d80670b9e25e49e690331152157c05440a3a132038a04ec0e30022172c0458edb10ee25e2033c0e3055a022c33486b10ffa3afc021d46b12e1008e33c89712782204c40887bf0f82137c071866108864cd415080431b0a18a44bc83730abe008a032c05701c61984259404f815e01f2026c09d0023004419a804f11523eec31d80ea8023038c02780e10662019c06d93b306924f541a388130f1601940d6860901b617b422f80e907c203643f5812f001e0044026835d085234ec73e406581c6013c07086650556019c06d867900ca039a042c67905561994032c06501d1019e074945d0076423407381610359016633983890d3a042c240404f866214fc2b2804f007a03ac0338303057e0b0402c82910c0e40dc0c6835680b303a4a2e803b01c60aac353853f0cca016409781ad0186039a033c53f009e00f407580e305561a9c33d85650bd6146c33291bf26724dac0ee87ef0fc60e34074845b00ae13b47a4404f8cca172c027874326d50166669806705ee082c1088d7c809f0cc41818068808f172c33d85650bd61acc02c88051006035c3e487490f7e4dc49b1832126d6013c0fc83b3028a481c48f8824807b0384023803d1daa038a023c6650cc6022c8e580d4807b0c542b280a30076079402385ed001e02141a38349052200f2042c565109e1f84181808481470c5444485650bda3d1c9b8936303ba0e343ef80570ff206b200ec6790c12172c330801d01ee028c466899a81470cc419a808b23960ab4051852d138d03de2e5866110064c14359809d81ee022a00ec8890aca172c2f686790cc21dd47a387bf26e24d8c55b832126d607ec1da8145060603ec080839b013a0cc419a801d01ae022c2228943055a412c41d41018cc21efc9b583031e8e4dc40ee8565062a17b435182f7025e015c247831704b903ee33087bf26d60c0c7a3937103ba15942e583150cf217b43518b4718f20c5c17b848f025e011a07bc33101350366097868f001e332c55a84be813f00141ab406184420d1c2fc863680ab3dbc371840e808b0cd433482ab00c1010e26f81a88053022c06d898101ea4c1463b880306e61efc1908a1309820c0c346848317c6051c17d4019803229ec06c8a710cc200a48f482668053092c4b7401994e20364014826714da00642758a73005f116c7a087a50f2a0154895858d05a100a627680198db203643308a770b9629b400c862b04cd006606c8661271a0064065945d14e5009e0188029025a330a009c027005603dc0a6802f0086135483c847b0c2e11e42608069041e0c0c00980dd135626744e7853b0cc2028c135402f81ee00ec0138479029a13541e48069005e05a40228ee1013d00be02b802f01f3067406d402781ee0d4443c847524a206340c3802b0172009c0018d531d023ae46f18e5b1af2082463140f782ca0c9c03440779dda01da07aceed296d03b67768b9681d73bb4a5a40e99dda26e2073ceed1359038e776897e81c33bb44e840dd9dda275206dceed13b103667768a7881ab3bb44e540d39dda1392013c155004d033626984d1016d) (ReplayFast.packedGroup 6 0x9f40e681dd13223ac44c54005803613a40088001007a4e541988013002e04bc3478027044e00640148023003e064c0f481ed017e02ec0058035000a192432a82e900420bf41b6836b01a64b242e38d570b7e01743e18cd5012231d46e18db11b6a339c00440058052006409280050049002e8a5800b000a0202013c2ab0692088408780db134226ec02a90ff0bf60a5c1f08787100a2734062948502b6174c0cb899101661b041c4802d0ce6106c34e841f01fe0ad40ef400f800e02c400d8001002a00f49ca812f033651dc02484c90022003400782ab066204bc0cd815b06924edc7da88091d060d1c85e80da801f005c007868f025e05fc05e805f0032014401380210246192a00ac007007a00541ae400584460012016d39d000900ae30483988053029c00240278c1a0012012c0330009008ea08800480430b84002401f9f82001200ec6091e1d00663008004802f176c002400f801e332a005c68f004d00260a0922e800b3b5400287eb000a13c400f4005800a4e54004400580122a7400389d7000a001c0054005800a00642c785950ba6173c00b801d00420cc476b80ec804342f402a87fd101e3e3411286c68017001400c8f751339002601180370012006c00580190cc20014010836f0071002e002801900162a52010c00500320cdc012800b805e2a1a004c0230d1205b401b8005000e26ac4ce800b0f42002401040238046275c59c8007000a0064014801d17320cdc84b8abc8053001c00c80050b9e199c84c82430ffa2af47c68aa52401008e0028019004626ac00380251726025c54a4025800e006419b90971529008e002909f00310076573800916e500160028025003a3b5454f401d953a2d5c00c8a55066a00743fe8ebf00c228240bf8022804b26dc002845f019d001600c8b1f008226dc84b8a9f066e0014158945d111611645a0811b0cfa130c00e88030f2a1262002cb57008226dc00c9097153e0cdc58f801d0ffa3afc0308005004a07c450440239f522d3a00ec019200a43ec5a4800915a9005e517800914c1002e00c8023012a26ac4ce8669136e18ac00c40098ce6177c76c8389003a3b6c00b81d30056137c004846308c2021c0528175015a102c1c28d77067a00a2004d0330712005c339848707ae007401584df1db2074c2938ce522b2185c098802d0a921a142a7800909de02941fb8da11d3e3a5c40b80ef001500b600b802b09be40cc1c48673090e007430b807b07ae315414191591db233940e98edb005a103400480ad0b6a180c302854b04fe13bc0608119020e0662016c03f0149002600b802b09be40cc00e861700f63b6c76c840d05160924004402b9db2074c0858b9e802f043476d801d2066157c1c48ed9002e020c1eb83d5079615e402c84df00623c5407e80430ed207247bc802b0032006c48b802c8087092411d832d001303b400440179db2074c8198217071219cc00b84df021612040a8804f00b5005e8198ed9042e162c0e9801d1db619cc00b803f0062152c0898028802f40cc76c8217002d00fe038802880633b640e9838902ba03cc0ef402b9492295453181a11479007676d801d091a3b64819838907d600ac672853f191209dc7f38c948057007432a868f08be40cc1c48673090e051c6e5802b006245b425e402b828e1a3c612401d9db20c0481982170ce61a3c22f827f056a224c0528389003a121c82881470106372c2c583a30a96019200ec68f060240e476c9033042e19cc22f827f056a224c05283890bbe132c2668ce500fa034405791f3045a077c1408d270a9a001c05c40058616136417b84f1000a011a00cc0dd0032059404d4019800e037200ac019002a00740344015803205a403182b705420054a2e802b014a00fc022865b214100fe00c82b702d200ac052806306fa4c32015c01902d2018c00a82a128ba11340108689056e05b4045802b20aa0392015ce6b1b2e0e0463982c52406388a00cc0150056006c276938d04ad005676b8015052200ac004803f1d01005614880690056007400d8009007e00540ab8042802b0a8401580190076012c0d383eb002900fe000805706910056015804b190a37f473f8e83002a050c0558cfe803b0a7c0318461043243a47608c03003a034c03a837d007e055c482401d8056007202bc34721d603d2026c6690195011e034801106bd01161b88d3a807b003c00d4011854201140b2801101b60114008804d007a059402b804707a22cb2023c3310cc24fec40287cf008a011c143817c80af123401b80450022059407c404d82ca01144eb4011867a19e40b28291068200441a440478b960d0400380da808b4e54022403d807a011619e8165003500f601e804500861334022c34f00562f0403580a11e11010e26580b6807b092c01d402d91522a1c54f81a1152900a6003801a803f136400dc0570027004c021801b00790076066812a8037010c00e801313ae006c1a0804d0011006e00980431376116c06d801d13ae172c24681e30002022c0148adb003632da00ec0430026036c00089a1005a0d242fd89bb003e274c022801d0115007e02182a1008e004c4dd85db01b619842fe801f0f1e50f40c2899101e203d4823402d8026010c02389a1280a50a45b089910abe107c1ee81790059011e0098043007b03e401d40298026010c4eb808b0052)) (q (ReplayFast.packedGroup 3 0x4e5400784e900760014004800306910026155810f01b6268402689ba80070054003801b025e003c27480b1000a003401e801100764e540048f4f097a000c0f6800b21b6064c05f80bd0176048c2e383c7079601cc06f89091ab5002e003801b0d1e0054058803d272a003c0028009024a12f4097817f09d200340088279032e01e478a8dcb0056448c6bd8ff70fe1002600d817f0d1e04bc274800d00a600f400886490caa196c15982b50b8e0024005807f017a0e9c03c8196801716a400d817f04b61a3c09784e9001a00f400e800b017e09e40888739073e048a005c01b09d200ec0cb83c5059a034c0634009844e) (ReplayFast.packedGroup 0 0xed50006026c000400386820cf4000c0070162006c00080150662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27525 : (runProg 6 (evenMask 217) (s27525,get4 s27525 0) p27525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z5278,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,(R Z6282 u47 47),Z1966,Z1966⟩,⟨(R u117 Z2836 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4278,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1179 u95 95),(R Z5535 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2183 106),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3011 57),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4623 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5733 u103 103),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2482,(R (R Z6862 u64 64) u128 128),Z2482,Z2482⟩,Z3384⟩,⟨⟨Z669,(R Z4825 u78 78),Z669,Z669⟩,⟨(R u106 Z1746 106),Z5958,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2705,(R Z7114 u46 46),Z2705,Z2705⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3985 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),Z5335,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2032,(R (R Z6345 u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2906 u128 128),Z7550,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4392 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5564 u109 109),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2220,(R (R Z6670 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7832 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4666,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1473,(R Z5794 u109 109),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4858 u78 78) u103 103),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1799,Z6038,Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R Z5372 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2068,(R (R Z6398 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u121 Z2930 121),(R (R Z7657 u47 47) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4489,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1300,(R (R Z5655 u103 103) u109 109),Z1300,Z1300⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z563 4),Z4729,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5819 u109 109),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2623,(R Z7007 u95 95),Z2623,Z2623⟩,Z3545⟩,⟨⟨(R u65 Z840 65),(R Z4885 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z6118,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R Z7274 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4220,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,Z5404,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6486,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7732 u64 64) u128 128),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4546 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z5693,Z1336,Z1336⟩,⟨(R u106 Z2386 106),(R Z6775 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3323⟩,⟨⟨Z607,(R (R Z4791 u78 78) u109 109),Z607,Z607⟩,⟨(R (R u96 Z1658 96) u128 128),Z5843,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2667,Z7053,Z2667,Z2667⟩,Z3606⟩,⟨⟨Z940,(R Z5224 u103 103),Z940,Z940⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7391 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z5288 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,⟨Z2859,Z7477,Z2859,Z2859⟩⟩,⟨⟨Z175,Z4291,Z175,Z175⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5540 u103 103),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2187 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7800 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4634 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5738 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2489,(R Z6874 u46 46),Z2489,Z2489⟩,Z3390⟩,⟨⟨(R u79 Z736 79),(R Z4842 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z1755 106),Z5974,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2716 u124 124),Z7135,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4004 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5352 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2038,Z6354,Z2038,Z2038⟩,⟨(R Z2910 u128 128),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z251 u22 22),Z4401,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1235,Z5568,Z1235,Z1235⟩,⟨Z2225,Z6682,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4676,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1496 u95 95),Z5798,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2576,Z6965,Z2576,Z2576⟩,Z3471⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4871 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1815,Z6074,Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z7193 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩,⟨⟨⟨Z88,(R Z4044 u78 78),Z88,Z88⟩,⟨(R u86 Z1119 86),Z5386,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2073,(R Z6414 u95 95),Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z5662 u103 103),Z1310,Z1310⟩,⟨(R u106 Z2269 106),(R Z6728 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4772 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5824 u109 109),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2644,(R (R Z7021 u64 64) u128 128),Z2644,Z2644⟩,Z3566⟩,⟨⟨Z864,(R Z4890 u78 78),Z864,Z864⟩,⟨(R u68 Z1853 68),Z6142,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4230,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,Z5414,Z1146,Z1146⟩,⟨(R u106 Z2163 106),Z6506,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2953 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4594,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1369 91),Z5707,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u79 Z2434 79),Z6787,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3351⟩,⟨⟨(R u79 Z637 79),(R Z4795 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1689 65),Z5852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 Z2675 60),Z7069,(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3620⟩,⟨⟨(R u91 Z948 91),Z5229,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6222 u47 47),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2806,Z7398,Z2806,Z2806⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z5301,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,(R Z6314 u95 95),Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R (R Z7488 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4309,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5553,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2197,Z6646,Z2197,Z2197⟩,⟨(R u60 Z3066 60),Z7806,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4646 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1431 96),(R Z5746 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2498,(R Z6897 u46 46),Z2498,Z2498⟩,Z3417⟩,⟨⟨(R u79 Z744 79),(R Z4848 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1773,Z5990,Z1773,Z1773⟩,⟨(R u53 Z2722 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z5362,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨(R u57 Z2918 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4414,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5575,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2233,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2233,Z2233⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z546,Z4690,Z546,Z546⟩,⟨Z1500,Z5806,Z1500,Z1500⟩,⟨Z2601,Z6976,Z2601,Z2601⟩,Z3491⟩,⟨⟨(R Z784 u32 32),(R (R Z4876 u78 78) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1822 4),(R Z6090 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z7234 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4192,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),(R Z5391 u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2079 u103 103),Z6442,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2938 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4522 u103 103) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,Z5679,Z1319,Z1319⟩,⟨(R u106 Z2279 106),Z6734,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3254⟩,⟨⟨(R u68 Z587 68),(R Z4777 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1644 96),(R Z5830 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2649,(R (R Z7030 u64 64) u128 128),Z2649,Z2649⟩,Z3583⟩,⟨⟨(R u86 Z895 86),(R Z4896 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1860 68),(R Z6158 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z7303 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4248,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R Z5524 u109 109),Z1158,Z1158⟩,⟨(R u106 Z2173 106),Z6526,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2979 121),(R (R Z7763 u46 46) u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4606,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R Z5721 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2454,Z6823,Z2454,Z2454⟩,Z3357⟩,⟨⟨Z654,(R (R Z4815 u78 78) u103 103),Z654,Z654⟩,⟨Z1706,Z5858,Z1706,Z1706⟩,⟨(R u60 Z2683 60),Z7077,(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3637⟩,⟨⟨(R u91 Z961 91),Z5234,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1948 u46 46),Z6234,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),Z7421,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3950,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5329 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2000,Z6330,Z2000,Z2000⟩,⟨Z2891,(R (R Z7511 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z212 65),(R Z4378 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),Z5558,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2212 u47 47),(R Z6657 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7817 u64 64) u128 128),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4652,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1450,(R Z5789 u109 109),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u79 Z753 79),(R (R Z4853 u78 78) u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,(R Z6018 u47 47),Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5367 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2053,Z6382,Z2053,Z2053⟩,⟨(R u57 Z2926 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,(R Z4470 u103 103),Z304,Z304⟩,⟨(R u121 Z1280 121),Z5580,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z3183 u46 46),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z555 4),Z4702,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,Z5813,Z1519,Z1519⟩,⟨Z2609,Z6990,Z2609,Z2609⟩,Z3500⟩,⟨⟨(R u96 Z803 96),(R (R Z4881 u78 78) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),Z6102,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4200,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),(R Z5396 u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4534 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,(R Z5686 u109 109),Z1326,Z1326⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6747 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z595,(R Z4783 u78 78),Z595,Z595⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5837 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2661,Z7038,Z2661,Z2661⟩,Z3591⟩,⟨⟨(R u86 Z908 86),(R Z4903 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1865,Z6174,Z1865,Z1865⟩,⟨(R u117 Z2782 117),(R Z7349 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4260,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,Z5530,Z1174,Z1174⟩,⟨(R u106 Z2177 106),Z6562,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7768 u64 64) u128 128),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u65 Z415 65),Z4617,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5726 u103 103) u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3375⟩,⟨⟨Z660,(R Z4820 u78 78),Z660,Z660⟩,⟨(R Z1736 u42 42),Z5865,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2695,Z7087,Z2695,Z2695⟩,Z3644⟩,⟨⟨(R u4 Z976 4),(R Z5261 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z6254,Z1961,Z1961⟩,⟨(R u53 Z2821 53),(R Z7440 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),Z5283,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z6286,Z1968,Z1968⟩,⟨(R u117 Z2843 117),(R Z7470 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4282 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1180 u95 95),(R Z5536 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2184 106),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3013 57),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4624 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5734 u103 103),Z1394,Z1394⟩,⟨Z2484,(R (R Z6868 u64 64) u128 128),Z2484,Z2484⟩,Z3385⟩,⟨⟨(R u79 Z732 79),(R (R Z4838 u78 78) u103 103),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u106 Z1749 106),Z5962,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2713 u124 124),(R (R Z7117 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3987 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z5336,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2033,(R (R Z6346 u64 64) u128 128),Z2033,Z2033⟩,⟨(R Z2907 u128 128),(R Z7553 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z225,Z4396,Z225,Z225⟩,⟨(R u86 Z1224 86),(R Z5565 u109 109),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2221,(R (R Z6672 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7833 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4668,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1479,(R Z5795 u109 109),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6953,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3443⟩,⟨⟨Z758,(R (R Z4868 u78 78) u109 109),Z758,Z758⟩,⟨Z1805,Z6042,Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4034 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5382 u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2070,Z6402,Z2070,Z2070⟩,⟨(R u121 Z2931 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1302,(R Z5656 u103 103),Z1302,Z1302⟩,⟨(R u60 Z2248 60),Z6719,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3209⟩,⟨⟨(R u4 Z564 4),Z4730,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1539 96),(R Z5821 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2634,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2634,Z2634⟩,Z3546⟩,⟨⟨(R u65 Z845 65),(R Z4887 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z6126,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7279 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4222 u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,Z5408,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7735 u95 95),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4549 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5698,Z1337,Z1337⟩,⟨(R u106 Z2391 106),(R (R Z6778 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3331⟩,⟨⟨Z609,(R Z4792 u78 78),Z609,Z609⟩,⟨Z1659,Z5845,Z1659,Z1659⟩,⟨(R u60 Z2668 60),Z7058,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3609⟩,⟨⟨(R Z941 u27 27),Z5226,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),Z6210,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z5290 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,Z6302,Z1973,Z1973⟩,⟨Z2871,(R (R Z7478 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z176 1),Z4294,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5541 u103 103),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u106 Z2188 106),Z6630,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3039 121),(R (R Z7802 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,(R Z4635 u109 109),Z436,Z436⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5741 u103 103),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2491,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2491,Z2491⟩,Z3412⟩,⟨⟨(R u79 Z738 79),(R Z4844 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨(R Z2717 u124 124),(R (R Z7136 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4008 u78 78) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5355 u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2039,Z6358,Z2039,Z2039⟩,⟨(R Z2911 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z254 u22 22),Z4403,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u57 Z1242 57),Z5570,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R (R Z6686 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7840 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4678,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1497 u95 95),Z5800,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2581,(R Z6968 u47 47),Z2581,Z2581⟩,Z3472⟩,⟨⟨(R Z780 u15 15),(R Z4872 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1816 u103 103),Z6077,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2738 117),Z7197,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1121 86),Z5388,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2076,Z6422,Z2076,Z2076⟩,⟨(R u121 Z2935 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R Z5672 u109 109),Z1311,Z1311⟩,⟨(R u106 Z2270 106),(R (R Z6730 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z4773 u78 78) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5826 u109 109),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2645,(R Z7023 u46 46),Z2645,Z2645⟩,Z3570⟩,⟨⟨Z873,(R Z4892 u78 78),Z873,Z873⟩,⟨(R u68 Z1854 68),Z6146,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4234,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,Z5417,Z1151,Z1151⟩,⟨(R u106 Z2164 106),Z6510,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),(R Z7755 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4596,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),(R (R Z5717 u103 103) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u79 Z2437 79),(R Z6789 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3352⟩,⟨⟨(R u79 Z639 79),(R Z4797 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1692 65),Z5853,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u60 Z2677 60),Z7071,(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3632⟩,⟨⟨(R u91 Z952 91),Z5230,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7399,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z5308,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1978,Z6318,Z1978,Z1978⟩,⟨(R Z2883 u64 64),Z7495,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4310,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1212 86),Z5554,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,(R (R Z6650 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u60 Z3072 60),(R (R Z7807 u64 64) u128 128),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4647 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1432 96),(R Z5748 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2502,Z6899,Z2502,Z2502⟩,Z3418⟩,⟨⟨(R u79 Z746 79),(R (R Z4850 u78 78) u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1777,Z6002,Z1777,Z1777⟩,⟨(R u53 Z2723 53),Z7156,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4020 u78 78) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z5364 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2045,Z6377,Z2045,Z2045⟩,⟨(R u57 Z2920 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,Z4416,Z281,Z281⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5576,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2235,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4692,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1506,Z5809,Z1506,Z1506⟩,⟨Z2602,(R Z6979 u47 47),Z2602,Z2602⟩,Z3493⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4877 u78 78) u109 109),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1825 4),Z6094,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4197,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5392 u109 109),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2080 u103 103),(R (R Z6446 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2939 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4526 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1320,(R Z5680 u109 109),Z1320,Z1320⟩,⟨(R u106 Z2281 106),Z6738,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u68 Z589 68),(R Z4778 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1646 96),(R Z5831 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2658,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2658,Z2658⟩,Z3585⟩,⟨⟨(R u86 Z897 86),(R Z4897 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1862 68),Z6162,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4250,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z5525,Z1161,Z1161⟩,⟨(R u106 Z2174 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4608,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R Z5723 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2472,(R Z6825 u46 46),Z2472,Z2472⟩,Z3359⟩,⟨⟨Z655,(R Z4817 u78 78),Z655,Z655⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u60 Z2684 60),(R Z7078 u46 46),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3639⟩,⟨⟨Z966,Z5256,Z966,Z966⟩,⟨Z1952,Z6238,Z1952,Z1952⟩,⟨(R u53 Z2817 53),Z7428,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3954,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z5331,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R Z6334 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2895,(R Z7518 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z213 65),(R Z4380 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5559 u109 109),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2214 u47 47),(R Z6662 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u60 Z3076 60),(R (R Z7822 u64 64) u128 128),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨Z1469,(R Z5790 u109 109),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R Z4854 u78 78) u103 103),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1789,Z6022,Z1789,Z1789⟩,⟨(R u53 Z2727 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4025 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),(R Z5368 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2055,(R Z6388 u46 46),Z2055,Z2055⟩,⟨(R u57 Z2927 57),(R Z7639 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z309 79),Z4478,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1288,Z5582,Z1288,Z1288⟩,⟨Z2239,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2239,Z2239⟩,⟨Z3203,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z557 4),Z4706,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1527 96),Z5816,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2610,(R (R Z6991 u64 64) u128 128),Z2610,Z2610⟩,Z3501⟩,⟨⟨(R u96 Z804 96),(R (R Z4882 u78 78) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),Z6106,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4210 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1129,Z5399,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4535 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z5689,Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6763 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R Z3263 u95 95)⟩,⟨⟨Z599,(R Z4787 u78 78),Z599,Z599⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5838,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2663,Z7042,Z2663,Z2663⟩,Z3593⟩,⟨⟨Z914,Z5194,Z914,Z914⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7361 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4269 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1176 u95 95),Z5531,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2178 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7773 u47 47) u95 95),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u65 Z418 65),Z4618,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5728 u103 103) u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6852 u46 46) u95 95),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3376⟩,⟨⟨Z663,(R Z4821 u78 78),Z663,Z663⟩,⟨(R Z1738 u42 42),Z5868,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2698,(R Z7091 u46 46),Z2698,Z2698⟩,Z3645⟩,⟨⟨(R u4 Z978 4),(R Z5266 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z6266,Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),Z5284,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,(R (R Z6290 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u117 Z2845 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4286,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1181 u95 95),(R Z5537 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2185 106),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3036 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4626 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u60 Z1409 60),(R Z5736 u103 103),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2485,(R Z6870 u46 46),Z2485,Z2485⟩,Z3386⟩,⟨⟨(R u79 Z733 79),(R Z4840 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1750,Z5966,Z1750,Z1750⟩,⟨(R Z2714 u124 124),(R Z7124 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3993 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z5338,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2035,(R (R Z6348 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2908,(R (R Z7556 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z249 u22 22),Z4398,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1226 96),Z5566,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,(R Z6674 u46 46),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7835,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4670,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1490,Z5796,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6957,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3469⟩,⟨⟨Z771,(R Z4869 u78 78),Z771,Z771⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2735 53),Z7189,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4036 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1117 86),Z5383,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2071,Z6406,Z2071,Z2071⟩,⟨(R u121 Z2932 121),Z7662,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z5659 u103 103),Z1305,Z1305⟩,⟨(R u60 Z2261 60),Z6725,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3211⟩,⟨⟨(R u4 Z566 4),(R Z4768 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5822 u109 109),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2635,(R Z7013 u47 47),Z2635,Z2635⟩,Z3547⟩,⟨⟨(R u65 Z849 65),(R Z4888 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z6130,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4224 u109 109),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,Z5410,Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4550 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5700,Z1338,Z1338⟩,⟨(R (R Z2398 u78 78) u109 109),Z6781,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3337⟩,⟨⟨Z619,(R Z4793 u78 78),Z619,Z619⟩,⟨(R u1 Z1663 1),Z5848,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u60 Z2671 60),(R Z7064 u46 46),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3611⟩,⟨⟨(R Z942 u27 27),(R Z5227 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),Z6214,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z5291 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,Z6306,Z1974,Z1974⟩,⟨Z2878,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z180 1),Z4298,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R Z5551 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7803,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z440,(R Z4642 u109 109),Z440,Z440⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5742 u103 103),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2493,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2493,Z2493⟩,Z3413⟩,⟨⟨(R u79 Z740 79),(R Z4845 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R Z2718 u124 124),(R (R Z7141 u46 46) u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4013 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5356,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2040,Z6362,Z2040,Z2040⟩,⟨(R u57 Z2914 57),(R Z7575 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u86 Z264 86),Z4406,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5571,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,(R (R Z6690 u46 46) u47 47),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4680,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1498,Z5801,Z1498,Z1498⟩,⟨Z2582,Z6969,Z2582,Z2582⟩,Z3488⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4874 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1817 u103 103),Z6078,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2739 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1122 86),Z5389,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2077 u103 103),Z6426,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2936 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4518 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z5676,Z1313,Z1313⟩,⟨(R u106 Z2272 106),Z6732,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z4775 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5827 u109 109),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2646,(R (R Z7026 u64 64) u128 128),Z2646,Z2646⟩,Z3581⟩,⟨⟨(R Z885 u22 22),(R Z4893 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1857 68),Z6150,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4238,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1152,(R Z5521 u103 103),Z1152,Z1152⟩,⟨(R u106 Z2166 106),Z6514,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2977 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,Z4598,Z384,Z384⟩,⟨(R u91 Z1375 91),(R Z5718 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u79 Z2446 79),(R (R Z6792 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3353⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4798 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2680 60),Z7072,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3633⟩,⟨⟨(R u91 Z954 91),Z5231,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1937,(R (R Z6230 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z5312,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z6322,Z1984,Z1984⟩,⟨(R Z2884 u64 64),Z7499,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4311,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),Z5555,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2204,(R (R Z6652 u64 64) u128 128),Z2204,Z2204⟩,⟨(R (R u60 Z3073 60) u64 64),Z7810,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4649,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1447,(R Z5749 u103 103),Z1447,Z1447⟩,⟨(R Z2503 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3420⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4021 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z5365 u103 103) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2050,Z6378,Z2050,Z2050⟩,⟨(R u57 Z2921 57),(R Z7615 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4418,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5577,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2236,(R Z6702 u47 47),Z2236,Z2236⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4694,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z5810,Z1507,Z1507⟩,⟨Z2607,Z6980,Z2607,Z2607⟩,Z3495⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4878 u78 78) u109 109),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1827 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z7244 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4198,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),(R Z5393 u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2081 u103 103),Z6450,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2941 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4529 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,(R Z5683 u109 109),Z1322,Z1322⟩,⟨(R Z2293 u124 124),Z6740,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u68 Z590 68),(R Z4780 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R Z5833 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2659,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2659,Z2659⟩,Z3586⟩,⟨⟨(R u86 Z901 86),(R Z4899 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1863 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2780 117),(R Z7339 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4252,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,Z5527,Z1162,Z1162⟩,⟨(R u106 Z2175 106),Z6546,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2981 121),(R Z7766 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4613,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1387 91),(R Z5724 u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6828 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3372⟩,⟨⟨Z657,(R (R Z4818 u78 78) u109 109),Z657,Z657⟩,⟨(R Z1734 u42 42),Z5862,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2689,(R (R Z7081 u64 64) u128 128),Z2689,Z2689⟩,Z3641⟩,⟨⟨Z970,(R Z5259 u103 103),Z970,Z970⟩,⟨Z1954,Z6242,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R Z7430 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3982 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z5332 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2003 u47 47),(R Z6338 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2901,(R (R Z7530 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z214 65),Z4388,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1221 86),(R Z5561 u109 109),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2215 u47 47),Z6666,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4656,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1471,(R Z5791 u109 109),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6940,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z4855 u78 78) u103 103),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1790,(R (R Z6026 u64 64) u128 128),Z1790,Z1790⟩,⟨(R u53 Z2728 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),(R Z5369 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2056,(R Z6390 u47 47),Z2056,Z2056⟩,⟨(R u57 Z2928 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4482 u109 109),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1290,Z5583,Z1290,Z1290⟩,⟨Z2240,(R (R Z6710 u64 64) u128 128),Z2240,Z2240⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z560 4),Z4714,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5817 u109 109),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2611,Z6999,Z2611,Z2611⟩,Z3505⟩,⟨⟨Z811,(R Z4883 u78 78),Z811,Z811⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z7265,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4211 u103 103),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1130,Z5401,Z1130,Z1130⟩,⟨(R u57 Z2097 57),(R Z6478 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2945 121),(R Z7730 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4538 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,Z5691,Z1331,Z1331⟩,⟨(R Z2320 u46 46),Z6764,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3317⟩,⟨⟨Z605,(R (R Z4788 u78 78) u103 103),Z605,Z605⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5839,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2665,Z7048,Z2665,Z2665⟩,Z3595⟩,⟨⟨Z917,Z5201,Z917,Z917⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R (R Z7366 u46 46) u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4270 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1177 u95 95),(R Z5533 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2180 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u65 Z421 65),Z4619,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R (R Z5730 u103 103) u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6853 u47 47) u95 95),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3380⟩,⟨⟨Z664,(R Z4822 u78 78),Z664,Z664⟩,⟨(R u106 Z1743 106),Z5871,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2699,Z7093,Z2699,Z2699⟩,Z3647⟩,⟨⟨(R u4 Z980 4),(R Z5267 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1964,Z6270,Z1964,Z1964⟩,⟨(R u117 Z2833 117),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R Z5285 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,Z6294,Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R Z7475 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4290,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5538 u103 103),Z1182,Z1182⟩,⟨(R u106 Z2186 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3037 121),(R Z7799 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4630 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u60 Z1410 60),(R Z5737 u103 103),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2487,(R (R Z6873 u64 64) u128 128),Z2487,Z2487⟩,Z3388⟩,⟨⟨(R u79 Z735 79),(R (R Z4841 u78 78) u109 109),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u106 Z1752 106),Z5970,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2715,Z7126,Z2715,Z2715⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3996 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5339,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2036,Z6350,Z2036,Z2036⟩,⟨(R Z2909 u128 128),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z250,Z4400,Z250,Z250⟩,⟨(R u96 Z1228 96),Z5567,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,(R Z6678 u47 47),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7836 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4674,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u95 95),Z5797,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2560,(R (R Z6958 u64 64) u128 128),Z2560,Z2560⟩,Z3470⟩,⟨⟨Z773,(R Z4870 u78 78),Z773,Z773⟩,⟨(R Z1814 u103 103),Z6054,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2736 53),Z7191,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),Z5385,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2072,Z6410,Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4498,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1309,(R Z5661 u103 103),Z1309,Z1309⟩,⟨(R Z2264 u42 42),(R Z6727 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4770 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,(R Z5823 u109 109),Z1568,Z1568⟩,⟨Z2639,(R (R Z7015 u64 64) u128 128),Z2639,Z2639⟩,Z3550⟩,⟨⟨Z859,(R Z4889 u78 78),Z859,Z859⟩,⟨(R u68 Z1851 68),Z6140,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R Z7286 u64 64) u128 128),Z2753,Z2753⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4228,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1143,Z5413,Z1143,Z1143⟩,⟨(R u121 Z2125 121),Z6494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4551 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,Z5704,Z1339,Z1339⟩,⟨Z2433,Z6783,Z2433,Z2433⟩,Z3341⟩,⟨⟨(R Z620 u15 15),(R Z4794 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),Z5849,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2673,(R (R Z7067 u64 64) u128 128),Z2673,Z2673⟩,Z3613⟩,⟨⟨(R u91 Z945 91),Z5228,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1907 117),(R Z6220 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z5296,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z6310,Z1975,Z1975⟩,⟨(R Z2880 u64 64),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4306,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5552,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2191,(R Z6642 u47 47),Z2191,Z2191⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7805 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z461,(R Z4645 u109 109),Z461,Z461⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5743 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2495,(R (R Z6883 u64 64) u128 128),Z2495,Z2495⟩,Z3415⟩,⟨⟨(R u79 Z742 79),(R Z4847 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1771,Z5986,Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4015 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z5359,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2041,(R Z6366 u95 95),Z2041,Z2041⟩,⟨(R u57 Z2917 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u86 Z270 86),Z4408,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1268 121),Z5572,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2232,Z2232⟩,⟨Z3158,(R (R Z7842 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4686,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1499 u95 95),Z5802,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2585,(R (R Z6970 u64 64) u128 128),Z2585,Z2585⟩,Z3489⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4875 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4190,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),(R Z5390 u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2078 u103 103),Z6430,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2937 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4520 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,Z5678,Z1317,Z1317⟩,⟨Z2273,Z6733,Z2273,Z2273⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z586 68),(R (R Z4776 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1643 96),(R Z5828 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R Z7027 u46 46),Z2647,Z2647⟩,Z3582⟩,⟨⟨(R Z887 u22 22),(R Z4894 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1859 68),(R Z6156 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7297,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4246,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,Z5523,Z1156,Z1156⟩,⟨(R u106 Z2169 106),(R Z6520 u46 46),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z387,Z4604,Z387,Z387⟩,⟨(R u91 Z1376 91),(R Z5720 u103 103),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2448 u103 103) u109 109),(R (R Z6805 u64 64) u128 128),(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,Z3355⟩,⟨⟨Z653,(R Z4814 u78 78),Z653,Z653⟩,⟨(R u65 Z1700 65),Z5856,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2681 60),(R Z7073 u95 95),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3635⟩,⟨⟨(R u91 Z958 91),Z5233,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1945 u46 46),(R (R Z6232 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z7415,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),Z5328,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),Z6326,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2885 u64 64),(R Z7508 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4376,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),Z5557,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),Z6654,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4650,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1448,(R Z5752 u103 103),Z1448,Z1448⟩,⟨(R Z2505 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3422⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z4852 u78 78) u103 103),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1787,Z6010,Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z7159 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3721⟩⟩,⟨⟨⟨Z35,(R Z4023 u78 78),Z35,Z35⟩,⟨(R u117 Z1069 117),(R Z5366 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,Z6379,Z2052,Z2052⟩,⟨(R u57 Z2922 57),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4420,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),Z5579,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2237,Z2237⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4696,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z5812,Z1510,Z1510⟩,⟨Z2608,(R (R Z6981 u64 64) u128 128),Z2608,Z2608⟩,Z3498⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4879 u78 78) u109 109),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1828 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4199,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),(R Z5395 u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2082,Z6466,Z2082,Z2082⟩,⟨(R u121 Z2942 121),(R Z7719 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4530 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1325,(R Z5685 u109 109),Z1325,Z1325⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6744 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4782 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5834 u109 109),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2660,(R (R Z7036 u64 64) u128 128),Z2660,Z2660⟩,Z3589⟩,⟨⟨(R u86 Z903 86),(R Z4900 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1864 68),Z6170,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4258,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,Z5528,Z1165,Z1165⟩,⟨(R u106 Z2176 106),(R Z6558 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4614,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5725 u103 103) u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6835 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3373⟩,⟨⟨Z658,(R Z4819 u78 78),Z658,Z658⟩,⟨Z1735,Z5864,Z1735,Z1735⟩,⟨Z2693,Z7084,Z2693,Z2693⟩,Z3642⟩,⟨⟨(R u4 Z973 4),(R (R Z5260 u103 103) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z6250,Z1959,Z1959⟩,⟨(R u53 Z2820 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3984 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5333,Z1023,Z1023⟩,⟨Z2030,Z6342,Z2030,Z2030⟩,⟨Z2904,(R Z7533 u95 95),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z218 65),(R Z4390 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5562 u109 109),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2216,(R (R Z6669 u64 64) u128 128),Z2216,Z2216⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4658,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1472,(R Z5792 u109 109),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6942 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3428⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z4857 u78 78) u103 103),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1793,Z6030,Z1793,Z1793⟩,⟨(R u53 Z2729 53),(R Z7170 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5371 u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2067,Z6394,Z2067,Z2067⟩,⟨(R u57 Z2929 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4486,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1299,Z5586,Z1299,Z1299⟩,⟨Z2241,(R (R Z6712 u64 64) u128 128),Z2241,Z2241⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z561 4),Z4718,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1530 96),(R Z5818 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2613,(R (R Z7000 u64 64) u128 128),Z2613,Z2613⟩,Z3540⟩,⟨⟨(R u1 Z814 1),(R Z4884 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4212 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1132,Z5403,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6482 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2946,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),(R Z4540 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,Z5692,Z1334,Z1334⟩,⟨(R u106 Z2385 106),Z6769,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3319⟩,⟨⟨Z606,(R Z4790 u78 78),Z606,Z606⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5841,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2666,(R (R Z7052 u64 64) u128 128),Z2666,Z2666⟩,Z3596⟩,⟨⟨(R Z938 u27 27),Z5223,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),Z6190,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4271 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R (R Z5534 u103 103) u109 109),Z1178,Z1178⟩,⟨(R u106 Z2181 106),(R Z6577 u95 95),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3010 57),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4622 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5731 u103 103) u109 109),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2481,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2481,Z2481⟩,Z3382⟩,⟨⟨Z666,(R Z4824 u78 78),Z666,Z666⟩,⟨Z1744,Z5954,Z1744,Z1744⟩,⟨Z2704,(R (R Z7094 u64 64) u128 128),Z2704,Z2704⟩,Z3649⟩,⟨⟨(R u4 Z982 4),(R Z5277 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,Z6274,Z1965,Z1965⟩,⟨(R u117 Z2834 117),(R Z7464 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27525 ok27525)
