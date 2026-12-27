import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s40412 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 140748227035162) (lf 155653)) (node (lf 11342766243) (lf 1026916379263352860) (lf 11342766243) (lf 11342766243)) (node (lf 13758931139) (lf 1026932871938015296) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 1022439173821022268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646761) (lf 3383707) (lf 972880884343177276) (lf 1646761)) (node (lf 103915728511141) (lf 125351037239324) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 9298122896727891165262) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 999887087602483212) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 1089588) (lf 1153049058962374692) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 95661807009838) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 9298194966416557129828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2072827) (lf 8191093037137563779086) (lf 2072827) (lf 2072827))) (node (node (lf 51131384569883) (lf 1035945570965700694) (lf 1153035866164822072) (lf 51131384569883)) (node (lf 35738222026781) (lf 13825065012) (lf 35738222026781) (lf 35738222026781)) (node (lf 136903762043033) (lf 1022413882771505178) (lf 136903762043033) (lf 136903762043033)) (node (lf 3277077) (lf 8191147083631627206676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3318163) (lf 8117504225823265783834) (lf 1204359)) (node (lf 3825606697) (lf 918836583665713180) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 16912449600) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 1022431477910601798) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155085) (lf 6442680325) (lf 1044942876427747396) (lf 1155085)) (node (lf 1433647) (lf 1144050653250650140) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 14362083414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 8560081960708442816524) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 102263507648570) (lf 1153049059096592422) (lf 1220629)) (node (lf 12416606375) (lf 112161863598126) (lf 12416606375) (lf 12416606375)) (node (lf 14832836819) (lf 1022418279878557708) (lf 14832836819) (lf 14832836819)) (node (lf 1139548160517701820) (lf 8117414147233648443406) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966841505) (lf 16912523388) (lf 8560226102284798001212) (lf 14966841505)) (node (lf 68723570810909) (lf 125351037239348) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579599) (lf 127558583844968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260709) (lf 7674737328758622568468) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3342697) (lf 1044925284241702948) (lf 1351813)) (node (lf 3020251171) (lf 7516717084) (lf 3020251171) (lf 3020251171)) (node (lf 7047159881) (lf 138546787516480) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1044959922616074328) (lf 1941675) (lf 1941675))) (node (node (lf 43433863553039) (lf 94566926254124) (lf 140751985180760) (lf 43433863553039)) (node (lf 131403519221927) (lf 837764095133827116) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 9150621006130030886998) (lf 114912858300559) (lf 114912858300559)) (node (lf 137454121795762) (lf 1153029266142167052) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14429642899) (lf 138547391594560) (lf 8117423173124600873008) (lf 14429642899)) (node (lf 35737953542169) (lf 139649654702126) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106587207) (lf 1022413881966198798) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304291885304) (lf 1153042460416114702) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 999903581216882830) (lf 125351842578439) (lf 1153042463637340222) (lf 999903581216882830)) (node (lf 1564859) (lf 918836583665762362) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 990879889018814486) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3375481) (lf 990888685782925360) (lf 598033)) (node (lf 33538124898317) (lf 1026933971449659420) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980291) (lf 138552156323916) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 720657313635139596) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 11678031918) (lf 7674674287159932289060) (lf 1140973581)) (node (lf 62126769446957) (lf 11543511084) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781587041621250719886) (lf 139653412798566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872496543863466164280) (lf 7305586271203111387150) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 963883579015348302) (lf 1153040263674527792) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 1135009369000722484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917878962176198) (lf 936830092997951508) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293449) (lf 972865490375082004) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 94561490010140) (lf 1153035867104346182) (lf 88255274414891845003001860)) (node (lf 1441187619047669808) (lf 8412679170193105797178) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1062975421309026468) (lf 1022435874480783408) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375425) (lf 1153025968278323222) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3359055) (lf 7010555466210603302938) (lf 548871)) (node (lf 127005338427555) (lf 4295393308) (lf 127005338427555) (lf 127005338427555)) (node (lf 15369609413) (lf 113256140750912) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 140754334220348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812045835) (lf 3506559) (lf 140750106132540) (lf 1812045835)) (node (lf 130304812916909) (lf 139646433230876) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 136353267253326) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 6936714439023520940044) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 125353251864628) (lf 1153018272770555942) (lf 1812127763)) (node (lf 12550824099) (lf 102266258800686) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 9372063007504822370404) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347548) (lf 8117315068041846112270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51131384569869) (lf 786437) (lf 8560289150480558047288) (lf 51131384569869)) (node (lf 68723570860085) (lf 1117005965339246644) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 124805576917028) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 8560117993903508357140) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1153042461221421082) (lf 1597579)) (node (lf 11879653543) (lf 1026922976333217820) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 7516979264) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020815994978472) (lf 1044959921408114758) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81000834017446539126980612) (lf 126450682527751) (lf 990900780410830918) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 783720900679024684) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 8191183108030599725068) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 1135009369605242938) (lf 8560118009296671146032) (lf 10182728842672787832836)) (node (lf 12416508055) (lf 927837187193028654) (lf 12416508055) (lf 12416508055)) (node (lf 14161584277) (lf 1022425976460066828) (lf 14161584277) (lf 14161584277)) (node (lf 14093884496544902398014) (lf 8117423154432903200782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819062927) (lf 17046757502) (lf 8191345264005464424508) (lf 12819062927)) (node (lf 138551150198956) (lf 139646433230900) (lf 138551150198956) (lf 138551150198956)) (node (lf 139652943757518) (lf 1022413883442593828) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211559) (lf 1153035863748902932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3457387) (lf 846768000148668454) (lf 319495)) (node (lf 11745468587) (lf 927853678659469340) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 927853679867445324) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 140752723869788) (lf 1958059) (lf 1958059))) (node (node (lf 9961593105863934074886) (lf 1116987274514333740) (lf 1044957170078908510) (lf 9961593105863934074886)) (node (lf 96218744414351) (lf 927836086473326636) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606508239) (lf 15435874400) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389566565) (lf 1153035863212032012) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 927853682350473292) (lf 7674728336952530599984) (lf 1677910037)) (node (lf 11511056563710483300376) (lf 1144009971320225838) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249042680) (lf 1153003977911222292) (lf 17249042680) (lf 17249042680))) (node (node (lf 11208532131) (lf 1144039658604183652) (lf 7674737355146901635140) (lf 11208532131)) (node (lf 17114325179) (lf 102262098100282) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 1153012774138593302) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3473785) (lf 846777895753318456) (lf 1253511)) (node (lf 33538124849165) (lf 1144027563506122780) (lf 33538124849165) (lf 33538124849165)) (node (lf 927853687049044106) (lf 8486529206778466173004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 7674512144379207122956) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 95666572099630) (lf 8191201135623248773156) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 139649520484396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 138555109113976) (lf 1712209) (lf 1712209)) (node (lf 141303956185305) (lf 738678309348737038) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 113258758144078) (lf 7010609525898806263864) (lf 1269787)) (node (lf 103916399648923) (lf 6442975284) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917328870719638) (lf 124805308399638) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 140748226986004) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 11543085084) (lf 8117540284307098763344) (lf 125905692598437)) (node (lf 5033730115) (lf 12483166266) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 140749300326448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 8560226081394077073430) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 1153022670011826202) (lf 286739)) (node (lf 1384489) (lf 6442876956) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 14362001472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 140752723623998) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 8925904924) (lf 990896382364319806) (lf 11476770955)) (node (lf 130303739076749) (lf 1135032458745249820) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 113257214640206) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 7010510422517748121612) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 136348368306228) (lf 1153024869840420902) (lf 12013707411)) (node (lf 31339638464533) (lf 918829986595995694) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912656949392) (lf 1022395190134030348) (lf 114912656949392) (lf 114912656949392)) (node (lf 114852565098911132447113276) (lf 8117360104038119899150) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805797007) (lf 15301910628) (lf 7969849227131725791292) (lf 10805797007)) (node (lf 35738221977645) (lf 1117010363385823284) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718491165) (lf 124807187529788) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162395) (lf 8117414150532183326740) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 828752502127525924) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144016568389681180) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 125351842578496) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 1022438075651555408) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 783720902088310828) (lf 972891879459455056) (lf 112711552835723)) (node (lf 34637770711055) (lf 94562295382060) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 1035945568885276758) (lf 43435743043599) (lf 43435743043599)) (node (lf 811059) (lf 8117414146134136815628) (lf 811059) (lf 811059))) (node (node (lf 83572884127876) (lf 1089600) (lf 7674692308155511570480) (lf 83572884127876)) (node (lf 12819161239) (lf 8486466139891008454702) (lf 12819161239) (lf 12819161239)) (node (lf 14832672917) (lf 1022439170599796748) (lf 14832672917) (lf 14832672917)) (node (lf 141304358887615) (lf 7674728318260832927758) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966513807) (lf 8926396512) (lf 1153049060572987452) (lf 14966513807)) (node (lf 16912982188) (lf 1144039658134208564) (lf 16912982188) (lf 16912982188)) (node (lf 53332555800657) (lf 1022425978070679588) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375405) (lf 1153043560330412052) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3441009) (lf 1044926383753330726) (lf 1368199)) (node (lf 11745452195) (lf 1026932871938015260) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 117661435084876) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 140754334498910) (lf 2056363) (lf 2056363))) (node (node (lf 11745239183) (lf 95666571739182) (lf 1153012775078117412) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 1144008871808335916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 17046683744) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 1153049057351761932) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 112159112298572) (lf 7674737344151785357360) (lf 5972893717)) (node (lf 16711622825) (lf 1135002771931398190) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 140752723230734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3416479) (lf 747685509006147604) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 1135033558861054054) (lf 8560226106682844512324) (lf 12013854883)) (node (lf 17114325167) (lf 112162668904506) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 1022418282294476848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326265) (lf 6936804516513626652694) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1253509) (lf 3375485) (lf 972878685319921720) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1144031961552699420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 9371981929517390020684) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 8191048000041778364428) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456911) (lf 1116988373152940039) (lf 7674728330355460833316) (lf 11879456911)) (node (lf 97318524526737) (lf 1026915280557473836) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192783) (lf 125351842578528) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754200363224) (lf 846764700405825550) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 12550627475) (lf 14362001413) (lf 8191201146618365050936) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 139646432968756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348761) (lf 1022424877619511318) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284114751620) (lf 1116987273641295900) (lf 1153042464845299792) (lf 1026915284114751620)) (node (lf 13624729795) (lf 1035930175722487866) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 1153049058022850582) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1153024869035114522) (lf 1204357)) (node (lf 7046766631) (lf 136347495333916) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 15301640256) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 1022438074846249028) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 117656804573212) (lf 891820489096872004) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1144040757645852700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1035941171509903438) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 7231916387398939181068) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 102263507386426) (lf 1153029267886997542) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 95665028333614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728707) (lf 124805308317708) (lf 1728707) (lf 1728707)) (node (lf 139104127525053) (lf 8191183109130111352846) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819112087) (lf 1089648) (lf 7674737350748855124028) (lf 12819112087)) (node (lf 68723839311917) (lf 917556) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001999) (lf 124808529707088) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391773) (lf 7674701299961603538964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 303109) (lf 3359079) (lf 936838893184614436) (lf 303109)) (node (lf 15637881001) (lf 524316) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 126451354222656) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 140752723771472) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 918828890909671468) (lf 140751448309840) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 1135001672419278892) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364581849158054887438) (lf 8486529212276024311894) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056371) (lf 7674701295563557027852) (lf 2056371) (lf 2056371))) (node (node (lf 1252047977019793414) (lf 6442975239) (lf 8560136023695180660784) (lf 1252047977019793414)) (node (lf 104465954029718) (lf 125356003328046) (lf 104465954029718) (lf 104465954029718)) (node (lf 120960373522580) (lf 1022399588314824718) (lf 120960373522580) (lf 120960373522580)) (node (lf 1153061709118423230) (lf 8117504219226196017166) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 999887088542466190) (lf 139647037456480) (lf 1153035866567475262) (lf 999887088542466190)) (node (lf 69823350956079) (lf 136347495825460) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457315920) (lf 1022438072698765348) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 792721505414152214) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335879) (lf 3539313) (lf 855780696961564720) (lf 335879)) (node (lf 12550758539) (lf 1144026463994478620) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 13690994764) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 6124958620587021942796) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198697611) (lf 927837189676056622) (lf 7674638258362913259556) (lf 113811198697611)) (node (lf 1450033) (lf 113261241024556) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 139653278580836) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 7674512145478718750734) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 112159112429644) (lf 8191291214212866113584) (lf 12416393367)) (node (lf 34638710399003) (lf 12482723892) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 1022418280415428628) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 855771900063236116) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275619) (lf 138547391594608) (lf 1153043563551637572) (lf 55528894275619)) (node (lf 35738222010417) (lf 927843784262795322) (lf 35738222010417) (lf 35738222010417)) (node (lf 1062977070778040516) (lf 1022425978875985968) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473723) (lf 8117414151631694954518) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3473789) (lf 140749837697080) (lf 1384593)) (node (lf 97318390292621) (lf 917532) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 963883576398102606) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 855771899526365196) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 112159112134708) (lf 1153035864822644772) (lf 14026940557)) (node (lf 97318457409680) (lf 1135001672419770412) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843418129) (lf 138546787516512) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153058409375531192) (lf 936836692953399310) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537051025429) (lf 117654187327493) (lf 7674728341350577111096) (lf 33537051025429)) (node (lf 9224227823600260169882) (lf 1026932871938015284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384969) (lf 1022438071759241238) (lf 14564384969) (lf 14564384969)) (node (lf 3326223) (lf 6789194534027151147028) (lf 3326223) (lf 3326223))) (node (node (lf 88859811084653856798556166) (lf 95661806960668) (lf 1153042465382170712) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1144016568390123578) (lf 1613893) (lf 1613893)) (node (lf 1044962122311188646) (lf 1022424880169648188) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211591) (lf 936836693758705690) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 6936714446720102334490) (lf 548869)) (node (lf 11745435815) (lf 1116988373152940060) (lf 11745435815) (lf 11745435815)) (node (lf 125907840311491) (lf 1035940071326974016) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 1044959920737026108) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7379454317793767374980) (lf 3408255) (lf 990895282852692028) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 126450683084828) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 13825212494) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1044923083876270092) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 425991) (lf 6789194543922755797030) (lf 1204243)) (node (lf 1532083) (lf 11677368366) (lf 1532083) (lf 1532083)) (node (lf 101553901350691461164236816) (lf 9371981942711529554020) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2089211) (lf 1153011674090078222) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 1035945571099918422) (lf 8117540271112959230008) (lf 33537050976269)) (node (lf 68723839311931) (lf 113256140750900) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711885001) (lf 1022424877887946778) (lf 16711885001) (lf 16711885001)) (node (lf 3293461) (lf 1153018271562596372) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3375457) (lf 8191291202118238208026) (lf 1335431)) (node (lf 7046832169) (lf 927843783054671900) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 17046683712) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 1022435875957178438) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217805837) (lf 6442680327) (lf 140750643003460) (lf 42334217805837)) (node (lf 26941189349415) (lf 783720896652492844) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 125358687682646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 1153018271025725452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29139004465171) (lf 1026922978548154426) (lf 6936804530807277813808) (lf 29139004465171)) (node (lf 12416606359) (lf 918829987938271278) (lf 12416606359) (lf 12416606359)) (node (lf 14564352197) (lf 1022420478901846028) (lf 14564352197) (lf 14564352197)) (node (lf 2089087) (lf 8191201123528620867598) (lf 2089087) (lf 2089087))) (node (node (lf 10403111055) (lf 16912539772) (lf 1153035866433257532) (lf 10403111055)) (node (lf 68723570745373) (lf 126450683084852) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967038159) (lf 17181728928) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 8191246162823429537812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3359083) (lf 140748495519780) (lf 1613957)) (node (lf 3959791659) (lf 136347495432220) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 139646433361984) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 140752723837016) (lf 1958115) (lf 1958115))) (node (node (lf 9961448974183116652550) (lf 1026915281966759980) (lf 999920074293493852) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 9297996777246626889772) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945543) (lf 1117010363386036310) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389599349) (lf 7674737324360576057356) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 139646432968709) (lf 8191210149419573297200) (lf 14429642899)) (node (lf 66524816023605) (lf 1026916379263762478) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232775721031) (lf 1022424877082640398) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304291885304) (lf 1153043559927758862) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10805772432) (lf 1117018060839911524) (lf 8560289153779092930622) (lf 10805772432)) (node (lf 17114325179) (lf 927843783054721082) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 1022424878693253158) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 1044923084547358742) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3408249) (lf 999895885037682736) (lf 598057)) (node (lf 33538393350181) (lf 1035941170838618140) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 139651667968076) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 11677319175) (lf 8560118002699601379364) (lf 3288473615)) (node (lf 62125695672337) (lf 125355869110316) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 16643981424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872496543863466033208) (lf 1153003977508569102) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 13825515598) (lf 8191345257408394657840) (lf 12416458905)) (node (lf 105016045559987) (lf 1144016568389681204) (lf 105016045559987) (lf 105016045559987)) (node (lf 999917878962176150) (lf 1022439171136667668) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326217) (lf 990879888884596756) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608580) (lf 837764092583575580) (lf 1153042464174211142) (lf 88255274414894044227608580)) (node (lf 1441187618913452080) (lf 12483035194) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892455) (lf 1022438073504071728) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1153029266813255702) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 7674638252865355120666) (lf 155659)) (node (lf 15503515811) (lf 112155286732828) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 113257214492736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1022424880303865918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3539327) (lf 882809991307231294) (lf 1812062219)) (node (lf 130304007577741) (lf 1035953265466703900) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 138552290541646) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 7674584201973245181964) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570256915) (lf 125351036878855) (lf 8560118003799113007142) (lf 5570256915)) (node (lf 12550824083) (lf 837765194645454894) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1135033558256975974) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347516) (lf 1153012773601722382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164998020038606868) (lf 1089632) (lf 1153043562746331192) (lf 10478164998020038606868)) (node (lf 33539064438813) (lf 1144027563506122804) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057741) (lf 124805711134758) (lf 68725987057741) (lf 68725987057741)) (node (lf 3277079) (lf 1153022669609173012) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1153043560733065242) (lf 1335443)) (node (lf 12416524455) (lf 1035930175722176540) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 138546787385408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 140752723689542) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136196747268) (lf 126452897726492) (lf 999907979665588294) (lf 81000834017453136196747268)) (node (lf 26941189316623) (lf 9297942734051098345516) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 138552827412566) (lf 52232238784583) (lf 52232238784583)) (node (lf 958515) (lf 1153022669072302092) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 112159112134720) (lf 1153022671488221232) (lf 10182836929063844724740)) (node (lf 12819259559) (lf 927837188266770478) (lf 12819259559) (lf 12819259559)) (node (lf 14832836805) (lf 1022431474018287628) (lf 14832836805) (lf 14832836805)) (node (lf 14093884496544365527102) (lf 8191210130727875624974) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966546575) (lf 125353251864672) (lf 1153042463503122492) (lf 14966546575)) (node (lf 16912982202) (lf 1035953265466703924) (lf 16912982202) (lf 16912982202)) (node (lf 53332690051161) (lf 1022418281489170468) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227943) (lf 8191345242015231868948) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3285391) (lf 855775199403425830) (lf 581639)) (node (lf 11611234467) (lf 963882476215304220) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 8412643151291691417676) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 140754334482524) (lf 1859787) (lf 1859787))) (node (node (lf 9961593105863866925062) (lf 1135001673023848492) (lf 140752387833950) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 11543248940) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609573945487) (lf 917600) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389566517) (lf 8191345237617185357836) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 963882479369502796) (lf 7969876242132420296752) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 9371972905825460846638) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232641372183) (lf 1022438071222370318) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 720660612706942996) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 1144039658738401380) (lf 8191246189211708604484) (lf 11476967587)) (node (lf 1564847) (lf 1135009369000771642) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1022438072832983078) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 6936768487716607623190) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384583) (lf 3506553) (lf 855785095008075832) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 14362001436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 8560136017098110894116) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 94565516967980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412365) (lf 139654620758136) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303956185273) (lf 747685508603494414) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 32437539397651) (lf 1026933973664432206) (lf 7231970454783723536440) (lf 32437539397651)) (node (lf 103916399583387) (lf 125351036977204) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685))) (node (node (lf 774711505958748292) (lf 94564442800156) (lf 8191327260602071187536) (lf 774711505958748292)) (node (lf 5570601027) (lf 138550948364346) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563297027211302) (lf 140752723509296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 1153035863883120662) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7010609509406131847194) (lf 548883)) (node (lf 2751782949) (lf 125351036878876) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 117654187327552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 1022425980218163268) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3489890311) (lf 999903581619077182) (lf 13624254603)) (node (lf 130304812884109) (lf 1144039658134208540) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 1135020364117311566) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 7674593209172499939340) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 136347495333895) (lf 8117423167627042734118) (lf 14161191059)) (node (lf 33538661720085) (lf 927837185984954414) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1022398488668962828) (lf 1728595) (lf 1728595)) (node (lf 141304224653533) (lf 8560081961807954444302) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12819112091) (lf 15301927012) (lf 8560145037491505184828) (lf 12819112091)) (node (lf 35738221977629) (lf 786484) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353229) (lf 124807321747518) (lf 16980353229) (lf 16980353229)) (node (lf 3244315) (lf 8191201126827155750932) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3424613) (lf 846766900637040676) (lf 1089541)) (node (lf 15637749925) (lf 112155286831132) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 1117018059967332416) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1022439175163199568) (lf 909355) (lf 909355))) (node (node (lf 112711552868493) (lf 94566925893676) (lf 990906277968969808) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 918828887084269612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104534031) (lf 117655261151318) (lf 52232104534031) (lf 52232104534031)) (node (lf 679987) (lf 8191201122429109239820) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1105984) (lf 7969840213335401267248) (lf 1237015)) (node (lf 104465954128038) (lf 963865985285799982) (lf 104465954128038) (lf 104465954128038)) (node (lf 120960776290500) (lf 1044959917515800588) (lf 120960776290500) (lf 120960776290500)) (node (lf 141304358756543) (lf 8191237152325639897102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966841495) (lf 9060614240) (lf 8191246185913173721150) (lf 14966841495)) (node (lf 1564735) (lf 126451354222644) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 936838889090973732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1153049057888632852) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3457393) (lf 140748629737510) (lf 1630343)) (node (lf 12550791339) (lf 1035940071326973980) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 963882476886474828) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 140753059471464) (lf 1663147) (lf 1663147))) (node (node (lf 13892722831) (lf 95666437619758) (lf 6789194542823244169252) (lf 13892722831)) (node (lf 8781505959783715651726) (lf 112161729380396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 15301738596) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147479) (lf 720657313769357326) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 112159246516300) (lf 1153030368069730352) (lf 5973155865)) (node (lf 16711622809) (lf 1144009971320356910) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 140754333843470) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 792721505279934484) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 1135033558995271782) (lf 1153035866970128452) (lf 12013887651)) (node (lf 35738356260921) (lf 918836585008037946) (lf 35738356260921) (lf 35738356260921)) (node (lf 107598678076773038304280612) (lf 846773493613166640) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 1153022669743390742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3391869) (lf 990893083829436472) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 786460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 1135019264605814860) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 792721504743063564) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940559) (lf 1135002772535476270) (lf 8191237164420267802660) (lf 14026940559)) (node (lf 797232803100295312) (lf 9371972904725949218860) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434513) (lf 1144039658134208608) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200363192) (lf 855771899660582926) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12550627467) (lf 14362386518) (lf 8560136028093227171896) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 927853678659469364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210438467608) (lf 1022425977131155478) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244303) (lf 8191093040436098662420) (lf 3244303) (lf 3244303))) (node (node (lf 1026915284316102788) (lf 1135001672419213340) (lf 8560289163674697580624) (lf 1026915284316102788)) (node (lf 14161600707) (lf 102262098362426) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 936849884207251512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 792721505682587674) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 8191210137324945391642) (lf 1335429)) (node (lf 3288670245) (lf 138546787024924) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 15435874368) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899593) (lf 1022439174357893188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 1089564) (lf 936856485370658884) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 136347495825436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 9371981930616901648462) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712428351662) (lf 7674638245168773726220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013756563) (lf 918836587491065914) (lf 8117504232420335550502) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1135002771931004974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728659) (lf 1022407284762116108) (lf 1728659) (lf 1728659)) (node (lf 1153060609606910172) (lf 1153022669206519822) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14966595735) (lf 917511) (lf 7969930291925018607676) (lf 14966595735)) (node (lf 68723839311901) (lf 16643981364) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 124809066578008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 8191210134026410508308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 565253) (lf 3424615) (lf 972867690203643940) (lf 565253)) (node (lf 8560118009301034123428) (lf 6442975260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 1117019159478976576) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 140751448006736) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 927836090164428844) (lf 990910676015480920) (lf 918828891447050372)) (node (lf 97318524510351) (lf 1144008871808237612) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 1026938370301657174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859795) (lf 8191210129628363997196) (lf 1859795) (lf 1859795))) (node (node (lf 1252047976952643590) (lf 125353251864640) (lf 1153024870511509552) (lf 1252047976952643590)) (node (lf 104465551376534) (lf 126455514972206) (lf 104465551376534) (lf 104465551376534)) (node (lf 120960776175764) (lf 1022401787338113038) (lf 120960776175764) (lf 120960776175764)) (node (lf 1148555359906676926) (lf 8191291195521168441358) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581619568790) (lf 1035953267547095140) (lf 8191327250706466537534) (lf 999903581619568790)) (node (lf 69823216705583) (lf 139646433361972) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401323098192) (lf 1022439172210409508) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359023) (lf 828750302433181718) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598023) (lf 3359091) (lf 891809493980594224) (lf 598023)) (node (lf 1417261) (lf 963883575726948380) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 126457528238156) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 7010402336126691033100) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 963865986695086126) (lf 8191147092427720228900) (lf 13892968591)) (node (lf 35737416622125) (lf 927836087681400876) (lf 35737416622125) (lf 35737416622125)) (node (lf 131406606491791) (lf 15435956326) (lf 131406606491791) (lf 131406606491791)) (node (lf 2039929) (lf 8191020979543525720078) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1117004866700378188) (lf 8560226095687728234544) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 102261024309300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631495) (lf 1022420479438716948) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 882793497827508244) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1135043454465704056) (lf 1153049061109858372) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 927843785336537146) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1062977070778040484) (lf 936845486160740400) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522875) (lf 8191201127926667378710) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3506557) (lf 855787294031331388) (lf 1646737)) (node (lf 103915460059301) (lf 16643981340) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 8412679181188222074958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 882793497290637324) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 113258623778868) (lf 8191345250811324891172) (lf 11879587985)) (node (lf 97318457376912) (lf 1144008871808729132) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192777) (lf 139646433362016) (lf 62128917192777) (lf 62128917192777)) (node (lf 1024123) (lf 1044923084010487822) (lf 1024123) (lf 1024123))) (node (node (lf 51129237069845) (lf 117654187327495) (lf 7969930289725995352120) (lf 51129237069845)) (node (lf 1548349) (lf 1035940071326974004) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 1022439171270885398) (lf 16711885015) (lf 16711885015)) (node (lf 3178773) (lf 6936768486617095995412) (lf 3178773) (lf 3178773))) (node (node (lf 10847144904496058220550) (lf 927837185984806940) (lf 1153043565162250332) (lf 10847144904496058220550)) (node (lf 11953832472922519257092) (lf 927853678659469376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071983720075411622) (lf 1022431477239513148) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 990879889287249946) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 7010510430214329516058) (lf 90119)) (node (lf 15503532199) (lf 1144009971319816220) (lf 15503532199) (lf 15503532199)) (node (lf 15369543875) (lf 112157702848576) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 140750105632828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3441023) (lf 999902482107449404) (lf 1138699)) (node (lf 130304007577765) (lf 7516979228) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 126457662455886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 140748226920460) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 1105972) (lf 8117360117232259432486) (lf 1543675923)) (node (lf 1466531) (lf 95663954493486) (lf 1466531) (lf 1466531)) (node (lf 114912858316945) (lf 1135032458745348196) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056379) (lf 7305658328797149446158) (lf 2056379) (lf 2056379))) (node (node (lf 51129237020685) (lf 117656670568534) (lf 8191345261806441168952) (lf 51129237020685)) (node (lf 33539064504365) (lf 1026933971449659444) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711884953) (lf 1044959918455324698) (lf 16711884953) (lf 16711884953)) (node (lf 3162391) (lf 6936804515414115024916) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1153035864151556122) (lf 1204363)) (node (lf 7046897705) (lf 12482723868) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 125351037239360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 1022438074980466758) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 80999653353768227677749252) (lf 125353251864604) (lf 936857584882286662) (lf 80999653353768227677749252)) (node (lf 34637904994347) (lf 95669054717996) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 126458199326806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 6936804511016068513804) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 29139004497941) (lf 102263507779642) (lf 7674674293757002055728) (lf 29139004497941)) (node (lf 12819308711) (lf 918829989012013102) (lf 12819308711) (lf 12819308711)) (node (lf 14564352149) (lf 1022421578413490188) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902529118) (lf 8560136005003482988558) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819062935) (lf 17046741118) (lf 8117540273311982485564) (lf 12819062935)) (node (lf 139100906021037) (lf 7516979252) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587351) (lf 17181925536) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 8117504222524730900500) (lf 3326245) (lf 3326245)))) (node (node (node (lf 122887) (lf 3391851) (lf 792724804620124198) (lf 122887)) (node (lf 3959808043) (lf 138546787123228) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 7896134317226884448332) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 1022439175968505948) (lf 2056431) (lf 2056431))) (node (node (lf 9961593089371192508422) (lf 94566926385196) (lf 1044956070567280732) (lf 9961593089371192508422)) (node (lf 131404458762415) (lf 9371783753541599313964) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 1135024762163953750) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131109) (lf 8117504218126684389388) (lf 8121131109) (lf 8121131109))) (node (node (lf 1761431) (lf 139646903238720) (lf 8560145030894435418160) (lf 1761431)) (node (lf 66524279119913) (lf 95665028595758) (lf 66524279119913) (lf 66524279119913)) (node (lf 65427317923927) (lf 1022425976594284558) (lf 65427317923927) (lf 65427317923927)) (node (lf 17249059068) (lf 1153049057485979662) (lf 17249059068) (lf 17249059068))) (node (node (lf 1335331) (lf 1117018059967332359) (lf 1153043563148984382) (lf 1335331)) (node (lf 12819325103) (lf 12482773050) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 140748227002390) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 1044931881311469616) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 113257214492700) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1026932871938179148) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 6936642381429482881036) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 11678048302) (lf 7010609514903689986084) (lf 5435957263)) (node (lf 62126769446953) (lf 126455380754476) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125265038) (lf 16912449648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872496543862660726840) (lf 6125012664882062114830) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563942553) (lf 13825531982) (lf 1153042462697816112) (lf 14563942553)) (node (lf 105016045559963) (lf 113254932676660) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 1044959918052671508) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178765) (lf 999887088139354132) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130211) (lf 94562295316508) (lf 1153043563685855302) (lf 125905424130211)) (node (lf 1597507) (lf 125356808634426) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1022439173015715888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 8191246163922941165590) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3440975) (lf 1153018271965249562) (lf 286731)) (node (lf 15503581351) (lf 113254932578332) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1135020364117164096) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 936853182742134846) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 138547391594503) (lf 936853186835775550) (lf 9597722763)) (node (lf 103915460010125) (lf 125351842578460) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 139651802185806) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 8191093036038052151308) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 126452763508788) (lf 7969840207837843128358) (lf 10134659219)) (node (lf 33538930286629) (lf 837765195719196718) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199888) (lf 9298276032309361573990) (lf 114912791199888) (lf 114912791199888)) (node (lf 14020088513050675216444) (lf 6936768483318561112078) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164998020038606860) (lf 786439) (lf 7231979464182001549372) (lf 10478164998020038606860)) (node (lf 68723570860077) (lf 14362001460) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555702301) (lf 124806382223408) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293463) (lf 7010609506107596963860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1153049058291286042) (lf 1597587)) (node (lf 15637749927) (lf 102262098051100) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 139646433230912) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 1022435876628267088) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 8926396444) (lf 1044943975939375174) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 9371729710346070769708) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 139652339056726) (lf 44535523106831) (lf 44535523106831)) (node (lf 974947) (lf 7010609501709550452748) (lf 974947) (lf 974947))) (node (node (lf 10182836931263069331460) (lf 113258623778880) (lf 7010609521500759752752) (lf 10182836931263069331460)) (node (lf 12819259543) (lf 117659421818926) (lf 12819259543) (lf 12819259543)) (node (lf 14832836757) (lf 1022435872064864268) (lf 14832836757) (lf 14832836757)) (node (lf 115457101795695841518534718) (lf 1153025967741452302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966841499) (lf 126452763508832) (lf 8560289152679581302844) (lf 14966841499)) (node (lf 138551150198956) (lf 125351842578484) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690051153) (lf 1022420480512458788) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260711) (lf 1153042460818767892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1171591) (lf 3375473) (lf 936839992696242214) (lf 1171591)) (node (lf 12550774955) (lf 13690830876) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 9150512914241415659596) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1044959923018727518) (lf 1859755) (lf 1859755))) (node (node (lf 9731956875) (lf 1144008872278605868) (lf 140753058922600) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 94564442964012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 16643981408) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564533) (lf 1153042460281896972) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 13691297868) (lf 8117450194722365145136) (lf 5972893719)) (node (lf 11511308769138242289688) (lf 1035923579323858990) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 103367511432038939215151126) (lf 1022439170734014478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 8191048004439824875540) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 126452763590758) (lf 8560181070686570725444) (lf 12013838499)) (node (lf 17114325167) (lf 1144016568389730362) (lf 17114325167) (lf 17114325167)) (node (lf 64328477483045) (lf 1044959919260631078) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277113) (lf 7674638250666331865110) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 3187075) (lf 882806692772347960) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1035945568885194780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 9371972922318135263308) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 720658413146783756) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 1153024869706203172) (lf 9731956877)) (node (lf 91882494649641645356941328) (lf 1135001672419639340) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843434573) (lf 139654889193596) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956054201) (lf 792721504877281294) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 32437539397643) (lf 113258624057422) (lf 7674692312553558081592) (lf 32437539397643)) (node (lf 105015911276699) (lf 7516717108) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 1022408384944848918) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 6936714443421567451156) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 1035922479140667420) (lf 1153040265822011472) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 139650460008506) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 140754334122032) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 1153042460952985622) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 7674692296060883664922) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 126450682724380) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1144031961552699456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 1022431477776384068) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403045515) (lf 9060122652) (lf 1044939577892864062) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 126451354222620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 1144027563506270286) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718415) (lf 6936768482219049484300) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 138547391594548) (lf 1153025969352065062) (lf 10403111059)) (node (lf 64324987297813) (lf 11677466670) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151171) (lf 1022399588180606988) (lf 5839151171) (lf 5839151171)) (node (lf 141304224653501) (lf 1153018271159943182) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966595739) (lf 15436128358) (lf 1153025970828460092) (lf 14966595739)) (node (lf 68723839311925) (lf 15301640244) (lf 68723839311925) (lf 68723839311925)) (node (lf 16913244364) (lf 124807724400708) (lf 16913244364) (lf 16913244364)) (node (lf 3277083) (lf 8560136008302017871892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106501) (lf 3457381) (lf 855774099891798052) (lf 106501)) (node (lf 12416589993) (lf 113254932676636) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 1135032458745249856) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1044959922079203408) (lf 614443) (lf 614443))) (node (node (lf 774698310208405636) (lf 837764097616855084) (lf 999913477223727184) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 11543150636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 1135024762163822678) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 8560136003903971360780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252013892092182534) (lf 6442975237) (lf 8117414165925346115632) (lf 1252013892092182534)) (node (lf 104465954128022) (lf 9298122879135705120814) (lf 104465954128022) (lf 104465954128022)) (node (lf 120960776290452) (lf 140752723214348) (lf 120960776290452) (lf 120960776290452)) (node (lf 1153061709118554334) (lf 1153029266276384782) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14966841487) (lf 138547391594592) (lf 8117504245614475083838) (lf 14966841487)) (node (lf 35738356244527) (lf 1117019159478976564) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457348696) (lf 936838890701586468) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440941) (lf 738678309885607958) (lf 3440941) (lf 3440941)))) (node (node (node (lf 139271) (lf 3482023) (lf 828759099197292592) (lf 139271)) (node (lf 11745452171) (lf 112157702848540) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 963882477960216652) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 140754334580840) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745222795) (lf 918829990421299246) (lf 6936768495413189017636) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 918828888426643500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 136354743648356) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523800679) (lf 6124985643284297842702) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 1026932874152804428) (lf 7969930285327948841008) (lf 10268893333)) (node (lf 136351858360472) (lf 102258876825652) (lf 136351858360472) (lf 136351858360472)) (node (lf 122610110881991) (lf 124805308383252) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 828750302298963988) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1144040758115811430) (lf 8191345268403510935620) (lf 8338730055520019054755)) (node (lf 35738356260913) (lf 918836586081779770) (lf 35738356260913) (lf 35738356260913)) (node (lf 107598678076771388835266596) (lf 1022420481317765168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7010609507207108591638) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3416479) (lf 999900283084193848) (lf 1646725)) (node (lf 97318390292645) (lf 15301640220) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1144026463994773580) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 828750301762093068) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715085) (lf 102263507337268) (lf 7674737337554715590692) (lf 10805715085)) (node (lf 97318457409704) (lf 1035922479812231212) (lf 97318457409704) (lf 97318457409704)) (node (lf 62127843418185) (lf 126451354222688) (lf 62127843418185) (lf 62127843418185)) (node (lf 140754200232120) (lf 882793497424855054) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 102264984453258) (lf 14362001415) (lf 1153024871048380472) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 13690830900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601495359512) (lf 1022431474689376278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260687) (lf 7010510426915794632724) (lf 3260687) (lf 3260687))) (node (node (lf 1368103) (lf 1144008871808172060) (lf 1153043564356943952) (lf 1368103)) (node (lf 14161633475) (lf 1135009369001033786) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999238) (lf 140752723574840) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3293509) (lf 828750302701617178) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1153025968546758682) (lf 1597573)) (node (lf 3825541157) (lf 139646432870428) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 917568) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835899561) (lf 1044959921273897028) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624369291) (lf 229383) (lf 972885282389688388) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 138546787516444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1135020364117442638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 8117360102938608271372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 12483338298) (lf 8191291208715307974694) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 1144009971319963694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1022408384273760268) (lf 14430134467) (lf 14430134467)) (node (lf 1153060609606910140) (lf 7674692289463813898254) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12819112079) (lf 1106032) (lf 8117504244514963456060) (lf 12819112079)) (node (lf 33538661785629) (lf 16912449588) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701903) (lf 124809335013468) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 1153025968144105492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3457383) (lf 990882088713158692) (lf 1155205)) (node (lf 1400875) (lf 125351036977180) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 1144040757645852736) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1022438076188426328) (lf 2056429) (lf 2056429))) (node (node (lf 918828891648401540) (lf 963864887183458348) (lf 999917875270238296) (lf 918828891648401540)) (node (lf 105015240155303) (lf 837764092986343468) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929432590) (lf 9150611998930776129622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859763) (lf 1153025967607234572) (lf 1859763) (lf 1859763))) (node (node (lf 1253527) (lf 8926396480) (lf 7674701315354766327856) (lf 1253527)) (node (lf 1515577) (lf 11677859886) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 124805308334094) (lf 1761367) (lf 1761367)) (node (lf 141304359002361) (lf 1153035863346249742) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 999903581619568782) (lf 1035953267681312868) (lf 8560262132181328658494) (lf 999903581619568782)) (node (lf 1432213954964701230) (lf 1144050653250650164) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1859683) (lf 1044959919126413348) (lf 1859683) (lf 1859683)) (node (lf 3457327) (lf 846764700942696470) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3424627) (lf 936845490254381104) (lf 204817)) (node (lf 26941055131661) (lf 13825064988) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 13691125836) (lf 5302214667) (lf 5302214667)) (node (lf 7584194637) (lf 7674485122781442850828) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842263877932630150) (lf 963865986829303854) (lf 8560081973902582349860) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 9371873825534146887724) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297862) (lf 136354877866086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500640313) (lf 1153002877996924942) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 1135019265209892940) (lf 1153035865627951152) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1026922976333217844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 1022424877485293588) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 891800697082265620) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 1144050653250650119) (lf 8117504250012521594950) (lf 88253503491431971867082756)) (node (lf 1441187619047702584) (lf 117660227125306) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8707908163813707907236) (lf 1022431476434206768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309887) (lf 1153024868766679062) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1384601) (lf 3539325) (lf 882808891795603516) (lf 1384601)) (node (lf 95119232770189) (lf 16912449564) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 8486466157483194499150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523751535) (lf 936836692819181580) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 117656670355508) (lf 1153042461892509732) (lf 14027071633)) (node (lf 97318323159184) (lf 9372080991117006307372) (lf 97318323159184) (lf 97318323159184)) (node (lf 62128917192721) (lf 1144052852273938528) (lf 62128917192721) (lf 62128917192721)) (node (lf 1040507) (lf 140748226936846) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025421) (lf 117656804655190) (lf 8117504242315940200504) (lf 33537051025421)) (node (lf 35738222026805) (lf 112157702848564) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564384921) (lf 1044959918186889238) (lf 14564384921) (lf 14564384921)) (node (lf 3195157) (lf 7010555462912068419604) (lf 3195157) (lf 3195157))) (node (node (lf 10847144907794660253702) (lf 11677319196) (lf 1153049062720471132) (lf 10847144907794660253702)) (node (lf 97926681079912863791333380) (lf 13690830912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1022438074309378108) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 999887088542007322) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 6936768489915630878746) (lf 155655)) (node (lf 11745419427) (lf 102258474123292) (lf 11745419427) (lf 11745419427)) (node (lf 13758963909) (lf 13825065024) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243881) (lf 140752723607612) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3473791) (lf 1044938478381236284) (lf 1006739467)) (node (lf 103915728511117) (lf 138546787385372) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 13825343566) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 6493992581253686394892) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 8926265396) (lf 8560081975002093977638) (lf 1812111379)) (node (lf 1466515) (lf 1144009971319865390) (lf 1466515) (lf 1466515)) (node (lf 114912791199944) (lf 9298276031209849946212) (lf 114912791199944) (lf 114912791199944)) (node (lf 2072701) (lf 7674593210272011567118) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 1135024762768031830) (lf 1153042463234687032) (lf 51131384569877)) (node (lf 33539064504349) (lf 113257214492724) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117012018962432152) (lf 140752723329050) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3211543) (lf 7674674278363839266836) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3440993) (lf 8191345245313766752282) (lf 1335435)) (node (lf 11342766245) (lf 102261024309276) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 126450683084864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129196200) (lf 1022439174492110918) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81000833945388945089052676) (lf 125353386082332) (lf 972886381901316166) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 783720899605282860) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 14362214486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 7674674273965792755724) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 1116994971095728186) (lf 8191183127821809025072) (lf 83417800140907063963435012)) (node (lf 12819308695) (lf 113261375242286) (lf 12819308695) (lf 12819308695)) (node (lf 14832787653) (lf 1022424876948422668) (lf 14832787653) (lf 14832787653)) (node (lf 14093884496544902529086) (lf 1153024868229808142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966546583) (lf 17046683655) (lf 1153040264479834172) (lf 14966546583)) (node (lf 12685099180) (lf 138546787385396) (lf 12685099180) (lf 12685099180)) (node (lf 17114587343) (lf 1022408385884373028) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 8191291198819703324692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3441003) (lf 828753601639153702) (lf 188423)) (node (lf 3959775243) (lf 139646432968732) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 113263388508236) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1044959922884509788) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 94565516541959) (lf 140752253616220) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 918828887084367916) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 15301640288) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131061) (lf 8191291194421656813580) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 139646432968711) (lf 1153025970023153712) (lf 1253401)) (node (lf 66524279119897) (lf 1135002771931267118) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232775720983) (lf 936826794463068174) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249059064) (lf 720658413683654676) (lf 17249059064) (lf 17249059064))) (node (node (lf 2617548835) (lf 1135032459349426276) (lf 1153049060707205182) (lf 2617548835)) (node (lf 140200551866543) (lf 102261024358458) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 936839988602601510) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 1153011674626949142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3449251) (lf 140749300826160) (lf 1187975)) (node (lf 33538393350157) (lf 1117005965339246620) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 1144026463994642508) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 7231790286609372577804) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 95666437881902) (lf 7674692301558441803812) (lf 3288473613)) (node (lf 62126769446929) (lf 11543642156) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092016033906830) (lf 17046683760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496542763149099064) (lf 7010456380421731205134) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 113258623926350) (lf 1153043562209460272) (lf 14564139161)) (node (lf 103916399648939) (lf 524340) (lf 103916399648939) (lf 103916399648939)) (node (lf 999917878962077846) (lf 140752723279892) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3195149) (lf 1044923084413141012) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565667) (lf 918828887084204060) (lf 1153049061244076102) (lf 125905692565667)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 8117504223624242528278) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3457359) (lf 6936804518712649908250) (lf 548875)) (node (lf 8486285992611741450374) (lf 426012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1144027563506122816) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1022439173955239998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 94566925828124) (lf 972881983854805054) (lf 10403029131)) (node (lf 130304812884133) (lf 1117018059967332380) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 1026933971449806926) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 1153011673955860492) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 8926396468) (lf 8191201136722760400934) (lf 10403094675)) (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791167120) (lf 9372063008604333998182) (lf 114912791167120) (lf 114912791167120)) (node (lf 14020088513050138345532) (lf 7674638246268285353998) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10805797015) (lf 1106016) (lf 7674701321951836094524) (lf 10805797015)) (node (lf 68723570860061) (lf 117654187327540) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 124806919094328) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326231) (lf 7674692292762348781588) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3375461) (lf 792723705108496420) (lf 1597603)) (node (lf 11879653541) (lf 1116994970222805020) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 1035953265466703936) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 990906273875329104) (lf 892971) (lf 892971))) (node (node (lf 95117487743115) (lf 136348502523932) (lf 140750777221190) (lf 95117487743115)) (node (lf 34637770743823) (lf 837764092583641132) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784527) (lf 1026938369496318038) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 7674692288364302270476) (lf 974899) (lf 974899))) (node (node (lf 10268876947) (lf 117656670355520) (lf 7231970450385677025328) (lf 10268876947)) (node (lf 12013854871) (lf 963865984212058158) (lf 12013854871) (lf 12013854871)) (node (lf 14564237461) (lf 1022438071088152588) (lf 14564237461) (lf 14564237461)) (node (lf 141304358887647) (lf 7305793436785970806798) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819030159) (lf 126452897726560) (lf 1153043563014766652) (lf 12819030159)) (node (lf 138551150198956) (lf 1117018059967332404) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690018385) (lf 1022424878559035428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 8560289130689348747284) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3408241) (lf 999890387479543846) (lf 1237127)) (node (lf 11611234443) (lf 112156629106716) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 9371873843126332932172) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 140752723886174) (lf 2056395) (lf 2056395))) (node (node (lf 96216999387275) (lf 95666437521454) (lf 7674593222366639472676) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 1135001672419377196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 16912449632) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523817079) (lf 1153043559793541132) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 13691314252) (lf 1153029268558086192) (lf 3825410069)) (node (lf 94300641436780481642561560) (lf 9371981913024715604014) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 103367511432038939215052822) (lf 1044959917650018318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326211) (lf 738678309751390228) (lf 3326211) (lf 3326211))) (node (node (lf 11476983971) (lf 126451354222599) (lf 8191291225207982391364) (lf 11476983971)) (node (lf 2089151) (lf 7600977394952135344186) (lf 2089151) (lf 2089151)) (node (lf 57731139018789) (lf 140752723427366) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 1153018271696814102) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187973) (lf 3219847) (lf 936849888300892216) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1117010363385823260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 720660612170072076) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715087) (lf 95666438012974) (lf 7674701308757696561188) (lf 10805715087)) (node (lf 97318524526761) (lf 1144008871808598060) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434569) (lf 1035953265466703968) (lf 62127843434569) (lf 62127843434569)) (node (lf 136904835801273) (lf 828750301896310798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1270030489893355530) (lf 1135020364721520718) (lf 7969840217733447778360) (lf 1270030489893355530)) (node (lf 102816351084699) (lf 138546787123252) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 1022413882503069718) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 1026913085091496068) (lf 94565516541980) (lf 8191345275000580702288) (lf 1026913085091496068)) (node (lf 13624713411) (lf 1026922976333529146) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1022420481854636088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 1153043560464629782) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 8117414153830718210074) (lf 1138821)) (node (lf 3825541159) (lf 7516618780) (lf 3825541159) (lf 3825541159)) (node (lf 118210990497987) (lf 786496) (lf 118210990497987) (lf 118210990497987)) (node (lf 136904835915977) (lf 1022435875822960708) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 113258757996572) (lf 140750240350270) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1117019159478976540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1026933972255146062) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 7010555458514021908492) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 139646903238708) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 95663954591790) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761491) (lf 1022401787203895308) (lf 1761491) (lf 1761491)) (node (lf 141304224522429) (lf 6936804512115580141582) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805764239) (lf 917509) (lf 7674728343549600366652) (lf 10805764239)) (node (lf 35738221912093) (lf 15435874356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 124807858618438) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1153024868632461332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 172037) (lf 3539301) (lf 882795697656070180) (lf 172037)) (node (lf 15637815465) (lf 117653516058652) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 1144039658134208576) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 140751447810128) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 94566925991980) (lf 1044949473497514064) (lf 918813498284261508)) (node (lf 97318524510375) (lf 94564442865708) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 1144031961552781398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056419) (lf 1153024868095590412) (lf 2056419) (lf 2056419))) (node (node (lf 10256777027746147745798) (lf 8926265408) (lf 8191201142220318539824) (lf 10256777027746147745798)) (node (lf 101167016493206) (lf 11677728814) (lf 101167016493206) (lf 101167016493206)) (node (lf 118761350267028) (lf 1022398488803180558) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153061709118554302) (lf 1153030365788028942) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771900466610318) (lf 138547525812320) (lf 8191291221909447508030) (lf 855771900466610318)) (node (lf 69823350956091) (lf 1144040757645852724) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348688) (lf 1022435873675477028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 747685509140365334) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3506545) (lf 846773497706807344) (lf 204807)) (node (lf 12550758563) (lf 1117004865827602460) (lf 12550758563) (lf 12550758563)) (node (lf 8560262142083443769540) (lf 9298122895628379537484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 720654015100207116) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 918829990555516974) (lf 7231916400593078714404) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 9371864818334892130348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 138553766936676) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523800663) (lf 7010429358823966933006) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 1035940073407561804) (lf 8117504237917893689392) (lf 10805780631)) (node (lf 1531963) (lf 927843783054671924) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 1022407285298987028) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 846764700808478740) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1144040758250029158) (lf 1153042464039993412) (lf 1351717)) (node (lf 35738356228145) (lf 113262180548666) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108474179749) (lf 1022424879364341808) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 7674692293861860409366) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3441021) (lf 1044936279357980728) (lf 1253521)) (node (lf 103915728511147) (lf 15435874332) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 117661569302606) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 846764700271607820) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 8926003252) (lf 8191291207615796346916) (lf 11879456909)) (node (lf 797232803100295312) (lf 9371981911925203976236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192781) (lf 1144040757645852768) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904768684216) (lf 891800696679612430) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 15944730714125) (lf 14362402902) (lf 7969849224932702535736) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 112156629106740) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987383320) (lf 1022435872735952918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 1153012774004375572) (lf 3293455) (lf 3293455))) (node (node (lf 10846892702916925472774) (lf 95661001654300) (lf 1153049061915164752) (lf 10846892702916925472774)) (node (lf 8338874188302428700867) (lf 1144016568389992506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999206) (lf 1022421581634715708) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342661) (lf 846764701211131930) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1153029267081691162) (lf 1138823)) (node (lf 7046766629) (lf 102258876825628) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 16643981376) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117020816129425608) (lf 140752723673156) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 1105948) (lf 990899680899203140) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 139646433361948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1144027563506401358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 8191147079233580695564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 1153035864956862502) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 7600977388355065577518) (lf 12819308723) (lf 12819308723)) (node (lf 14430134419) (lf 1022413881831981068) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606779068) (lf 7969840194643703595022) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14966595727) (lf 16644087928) (lf 8191291220809935880252) (lf 14966595727)) (node (lf 68723570810925) (lf 17046683700) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 124809469231198) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 7674728321559367811092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3309929) (lf 999889287967916068) (lf 1220741)) (node (lf 3154485291) (lf 126450682822684) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 136347495825472) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1022439175700070488) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 11543814188) (lf 1044953871544025176) (lf 1171471)) (node (lf 97318524477583) (lf 7527109346167288709164) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 1035945569556414550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1728691) (lf 8191237151226128269324) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 136348368306240) (lf 7969849220534656024624) (lf 1237139)) (node (lf 35737953542185) (lf 138550143057966) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232775721043) (lf 1022408384407977998) (lf 52232775721043) (lf 52232775721043)) (node (lf 141304291885304) (lf 1153040261392826382) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 999903581619536014) (lf 125353251962980) (lf 8191345265104976052286) (lf 999903581619536014)) (node (lf 12819325103) (lf 1144052852273938484) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 140752723410980) (lf 827491) (lf 827491)) (node (lf 3211569) (lf 891800697216483350) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3252619) (lf 972874287273410608) (lf 335889)) (node (lf 24741897609229) (lf 113256140750876) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 136353133035596) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1152999579327774732) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 11677319173) (lf 1153018272636338212) (lf 1187857)) (node (lf 62126769446959) (lf 117659287601196) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191291231262545068174) (lf 138553901154406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872496543863466164312) (lf 720658413281001486) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 963883578881130574) (lf 8117540266714912718896) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 102262098051124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 1022425976996937748) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 936836693356052500) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 783720896249823260) (lf 8191291226307494019142) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 963872581281824826) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1044961022799544484) (lf 936845487771353136) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3350935) (lf 7674701301061115166742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646745) (lf 3359103) (lf 936852087324147772) (lf 1646745)) (node (lf 103915460059277) (lf 17046683676) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 963883577471844430) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 990879888347725836) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 425989) (lf 1153043561404153892) (lf 14027202705)) (node (lf 1466419) (lf 837765192095268910) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 9150621013826612281444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007675) (lf 7674584203072756809742) (lf 1007675) (lf 1007675))) (node (node (lf 51129237069837) (lf 1026938371710943318) (lf 8191291218610912624696) (lf 51129237069837)) (node (lf 35738222026797) (lf 1144026463994478644) (lf 35738222026797) (lf 35738222026797)) (node (lf 136903762043081) (lf 124805308432410) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 7674638249566820237332) (lf 3227925) (lf 3227925))) (node (node (lf 96218610196643) (lf 95663954444316) (lf 1153049062854688862) (lf 96218610196643)) (node (lf 11953940561512800755716) (lf 112156629106752) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243941) (lf 1130524465366270012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 1044923084815794202) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p40412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e863f183dea73f39dc0bb8ff68aa7154c360539d83b64e7241ac319106a21543e4539d8d9a16fc33282db047e0e442e9826d0f6b20cc43387b4a7371afc29b47bb91021eea9ccc5cf1ca54e5e1098dcca6ff01949bf80aca72b192414c483ba4721f82406c83b10ce20329c9c30306654e4642a88348edf0114436876f01894e3e34185e68ebb217c3ae8064a69b4d34032535780ca4d5c0ee538da50a0cda9c5c83310ce21da9c4c2bd041d4e1e2aa8559037d4e1640c878590da1e129b2c16326c92586256854912c14e0e9c08abd07122ac29c0c38d073e2d523bec86f0ef94dfe3b3875aa6fb041409b537b9906167c6505379995a166464653778b36167463b5375809e014419d537387260e5c55c53718d9a2176433885d0d691f1643a87c49037217c40d536f90da1dba9b6ccab0b36167c649536b907a1f623b3c86f0ecd4da60d98336a6cf05949b2c0fb01054d8e0ad8336a6c3013c0288336a6bf1144378535d81fa020a9adc39507062d729acc76710de1e1a4c9c9931322020a9abc79d0eb54d560b1935381fa070a3afc0650ebe20729a6d34d0eb94d4607d934f82c6070a9a6c85f10254d2e02682d68f3f217c3cf534981e6020a9a3c16701054d162bd8562a687052c0a9854ca6830fcc1f68532a67f19a41cc870ea67b0c2c18492cca5af1c0c34b92d6a6771c0c3478736902f219c40b48458cfe13b431b8845096d4ce68ec85cf21fd4cde07f80828fb71fac3ed483d90aa20f299ac2db056921fe43f87d30e4f1bf439386af06b54cce91c8870a6631a8416c82cea65f18f431c83cf0e754cb607f85112657020417e532990ea2092404c88110114a5e2e09296a64f1b543418724a64b103c2f353238bfe1a8291ac58d0cd6028c91a53218c424c7e11a8354a63b0e6498dc2db07bd4c6622780828f2321b43c853178ebe019298ac2330c4d2116422887510151f3e41087cea62704f404147578eae1ec2988c67d0e49212642486368ea31d44439530f89da1a8a986c30325454c2e1298654a6134b3432a530781b6138a982c40909394b969728816a607145c2b153018d7e14d297fc33d07c51cae37e872aa5fb20942db52fb89ee16da97cc6890e554bde1ef882b90e621d43f147538ea620aa90bc705242d4bd612c817325830f0496052f38b2a47ea978c70506060f041b952ef8c924bb217cc5190a3600c217ac2f900f20bd2976c70507861cea975c14506754ba60ff82d6a5cf05142b352e590ce2212971c46708ca00c2970c6fd0e124a8496fc6fd0daa1a0c39352dd846e18922f5c5c10bd54b6e2e28691084217ea96cc45f25614b5e1e38736a5ab0f3439b52d3845a089c2ed52d18b8a172410748438eae210c31b52cf849a4a4e382830325254b36231846100610fd604e83f5023a00c2965c3a50cea0a5a964c2bd05f54b1e2ff85e8a58b4a7444252c38b8e172401852c18e0a0c0c1bc52bf8dae167c392480590aa201295ec65f09da116c051847ca5771a8495cc87310ea213a95bd20710994ad628b8564a567197c94c86a10f76220442652b18cee499a957c67d255b1bf439352ab85c21a8a954c5c30cda176a953c0db04a60f1416952a584a60b4a951c14506694a86947887ea53f1afc2b4529d90ce20ea94dc24505654a6611f82dd0565483e9078636a52f103c2f5529581ee0bea949c3c106e11c9637e8724a523059c1aa528f910221c23dec8550f794a3601e811302614a2e1a680650f9a1d7e425875ea5130c1c360811906694a1e1f684248bdf01442f782c1041d4a160208227039207ba941c0fb038502d601e82870169044e08981110d81429e01f83070261429685290a7086242c2940d27f217e10fc858527f888210f485b50a5886610f4852527d807e057c041527b8b8a17cc32a5279839207b293bc05307e2117c211527580a20924125820ea4e7170c2e3840aa4e308a41138296a1334264218842f213542668528437213149be3378622a4db365c2188d98a4d749ac856842f214149ae21a843b213149a626783f10845499e382824d0ca94996348845f0ca949661249258a0a308541119050a4c7088c10f902ea4c301441158082a4bf043c0af8130a4bb156c360525b888a130c28752598d260b4292bc0530892020a92ad0cd0d3a42e2929c28705f949462e2924f8e061b02926c28d2489492e0878130a493491405b8677052d491e22986eb0c4d491601e80b48f3b21bc3ce5243849a0a7414b8377011e03dc05b52418e0219b438e523f88a6020a91ec69909cd48ee2bf8560a47322043e9450d83460cea283c50700f6143291bc145038148d6275845b08f948ce20d8030a31b46347568475231d48c627585b6a45f1bf41dd868b048a1cac90d835ea42b16fc3668665242948b628b81450ac548ae0dd82c3037117662e185d8a4531e2442f87728fd3222c1ef87558eaa1fa2913c3030d8148969038822a447170c20485e0a4431b2c334839f0e15487e382830306e1487638b8744a437220c3eac8750fa94866180835aa42f0c0c1298370a42b076c2ea5213889e189a908c76f10da2042907c875108948362b786d30dc71b1c1a186e2a4170b6c34583b907b61c9c904c7e1240f220443f5205872e028c0c652038b8a1a4c10685faa403166422d840f096d188603b807d05f9187e30f80810c41) (ReplayFast.packedGroup 6 0x4002a26c39b2111511e3658669288d512e0468030a89319a43844b4d8d162d32a23c39f0e21511612c8374a88717f42fb5441817e0b4aa1fc3a10d961c3235ac6b510e150f63ae8772a8771b0c9c754398ca60a6aa1bc0f5094150d631c8736a86701ec20554318a2e14d2a17c4010a6550b63a9886aa85701dc288428f851e1952a14c77d0eb1509e33885e0a84b1a6432a5423849a0dc29a6d34d0a01508633086c90e11507e12b825905f150760489244a8371a3c39a54198cd20e6438554178ade16d2a0ac5fd282710342fa5411a5421c2aa07c1cd03d5503607982d2a8170fb421154098d1e111c22a85f4a80f1a3c2fd85f5045a18a2a02c5170a65033e12a80cf05a5500e85c90af095a3bf2a00c3fb0fbe01929ffc66d0e354ff622384490de14fee43788158dbe205443053f9a18242bc2a48fc4a7ef094c16b53f58cda17629f9c5830de94fc63a88862a7df00b421253ed8472188a9f5c6c50c021b829f4c2390c4d4f7e0af8130a7bb044c09853d5826e4f1e3c2874ea60b19bc982538f8b164e263338708a70319bc20485d8a6ff13ac436537d8ce61c729b2c6730b261c6a99fc5550b0d4c9611781f2a5d308dc31142ed8eb61ebc17652d581de020a959c56f0dbd4a6611b8626a51b1a5439a44df8c8e137a929c3ed084d1d2e3a5874ea49300d49bf484588b62112921c705248548662e193d4a4170b74959520182ba4a32440c03d249121d637e920a90df1b64992486d8d0a4802433c5c127bd21961cc938090bf1c0c96a485b8dfe486242ac04726f9214e2e0938e909701449c44849846a4d92423c6fb267d2106340929890730944974483181ee494a1afc6ff06bd17462df85d0824f00dc09345e78b82179a0efc03903bd078601c81e083bb00e40ee43fd80760ff21fdc03b07f502a601a80a8815700d405540a5806a0292053c035014d02b601a80ac826f011c09b413b808e04ea09cc047027104d60238134825700dc09540c3808a030a063c045018d031602280c48197011406540c9808a03220fcc04903f107ee02481fa83ef01240fb412d806e04b21ffc03b07fd078e01c81e283fb01240fe4129806e04a2209c04b0825105602584148823012c20847298dfa1ca22f4c5c10bd11ece43a87b28f3321d43cc480390ea200a416c87510611ad644086b4902b220441c47fb910220523f9c84b0fe51eb642587ac8f43212c3d0476b90961daa3bac84b0ee91fc642587fa8fd7217c3f847ab90be1eaa3c4c85f0f111dfe42f877e8f731fac3dc4807905a201a3cdc82d0f3520fe42a884890672154429482190ce21923e3c8670f8d1fde43388328fbf1f7c3fb481f8fbe21023ffc7df103d1fbe3ef87fe8fbb208441f47c390421f723d7c8210f851e9e41087ae8f4720843d1474d90de1d323b1c86f0fdd1d2e436874a8ec321b43d346b590b61ad231bc8470c6d01963b180648eb71d8403247598eb601923a7c75900c900563a780148e9b1d3400a52c78cf6170496352f98dfa4be21adc6ff06b50d7637f835c86c31bfc1b047098df61c22388c6fb0e211c3e37d870e8e5b1bf439645d38b7e174a2eac5bf0ba94ef602993dca5a7171c9e345ef845217ba05ac0f701694b462e192d2a50f014c94352cb849a4b2a953c699254d4afe34492bea4d3014c9345279844e49e292fc03f24bd492e01f924aa48f08e49235273811e4932107c051041d109e02984268857014c215442580a61092211c053084510a602984288e731c0c39c47378e061cda39ac7030e691cee381873a83db01040f643798e0a0de238fc7010e3d02ee01e80ba816f00f405b41d58b9207521fbc5c707ed04c601f813081bb013406e45fb8b8a17ea05cc03d017102f601e80bc8bb7170c2ed45df8b86177a2fcc5c50bf117de2e285f68beb17142fa41eb808207aa0f9c04103e507be02081ee83e301040f8440b8086102a1b8c70506e10dce382837286eb1c141ba43778e0a0dda910c6fb244117762e185dc8bc3170c2f047218e021c8238ec7010e391c6e380871a9d1f01049de4c4180a24b425a8c04324e52c6e13382631d1d1d2e3a5801495f3026432a4aab95f22aac58d82dd159d2aae16f82e115552be66208b5105b62be29f3c4270b8e0fcc36053e58d82047c9f053e38a3a147c01853e18c9a192c04f92c2a6d34da419953df8d0617a29eec3f108494f6e33281db04d94f6618183c125d54f3e9e793d780a6159a9eac5c90c9a07bc14c53c388b613ac25d51159e5a0aac88a536386a64f0a37cc35326c61be29e9c57b0de94f4684f85cf20794f3e2b3856307e610929e6c5170a6d4f2e23380d7013d4f260b281c2a78f111c22683f68b0316042b253c58a4e1b029e1c35101054f0681f8f65062241d29dfcf5f1da612b47ae53bd80d6008c0f751b39cf23d640c290909e573cac8db84ad23654eee2c186f0a7730d4c09e8334a65309141dd93b88b7716ec439d32910e54ee6345887f8df621fa3e9c14f25151d5e3ab87d2a76f1b24330870b8df61c2a3e4c31904da1f243dbc8550f6d4ed68768f97062245d29d9c1771afd4ec62078e26a75f3fcc7a981771ce54eb690483dc8e1b1bec3865219848a48629d5cf6902ee3a129d4c2770ca94e9e03893a580de070a9d1cf691d0a05dc800528f8622410a43fc70b251e21fa407c855101d)) (q (ReplayFast.packedGroup 6 0x354c0258f370aba17c47a2832f0d8253f42928f3513ba3b722aec0491e16012c79b804f1aa6354419783290aba012c79b92531e3601247858d5327ce0204223844927e63cfc4e295efa50a579caf6c6710bb127167a28f351e06177c4e255eb821a04c24e2c6dd0b9e27124eec3110b9e242a478c0491e16012c79b85f1041a3d1436e89dd077223c22aec55d0d8157a60aa81591dba0c4478d55e7839207aaaf2c0f72489578e11482370bf157860f79285046617daaefc30904ae0dc2aeec15d0261400e2f082330bb12c7e27b84f1163d3db68018e8902ee3db2201c66f08061782aedc677053957660b0924aab031b14ac055d79d6643a41329136abab03dc07f84a0a86f03f4a1b55d381ea128aae8c04f009a0702ae7c0fb279157362bd86f0ab9708c40f955c98a6e125c29a47958eea1e52ae3d4110e4921be2e0886eab8b1a542d392ecab87506495c95a2ab83417484683d720dd4fee33f85c10c0a4feaadfc87910661a7aadec45b096d56ee30586deab7319ccadbc5930e4156d60478374ab67145c91352658b8a4992ad8c20f06655616332834303b65612ad7c5ff2b5b19ecad152e78b464b9aad5d2ad0c660d6aad4c6e12b4f208442855a585c209b2ad1c65f05c21a82ad0c23303e5567e33e83b70d61567630a86f6ab37103c95f859f110e203c25b55998b2a431aacbc83b07b5201e4038856ab2b0f3c39d55938cfa197427b869eab230edcac7c24306b556362fe82d90d41562e2fe9380ab1355dc44349f793ee2cda416c82d109d533ea678884ab0f182cac2c5d32afe1b82ac1c5170b0d560630585d0aaff20b4431557da40e4ab2abdc7b910b127e6337849d094a176407c861d0c36020a4fbc65b13ee1c243658b0293ef163c4fb950713f155e62ff85d0aaef20cc35055758d960e243855573a56e1c92ab8c4f70b1616caab7c4090a7155b695b869eaad7141c28880f309cd55a60bf94e2aacf0c440ee41198dde0ca42fb41178232045c360556588be1a64a9047798fde1de2ab1c2512ac30824aafc693059d5576aa7874eaab7041409544a78c72191c250449f894e18fc24f55598936121c32a5557824e0d243e787828feb1e8c3fa555585965482aa9c5e503f1554633885daaa9f1e1409a554d806a03a43a7554b8c82194c251554982c603bc98c554788a61442aa2c6eb06a913963f7878e89bf137c27255438d1e1cea175c75b0f5e0baaaa0c85f05f554fea9082fcaa7b0fec3ef876caa77189ca9cc07d0b0d54de07f8510aa6b01dc2c3553389221442a98c0f90a1d520603e9480aa5f04d400881f6aa5b217c17a552b83261ce2a94c1652a3e549e03d81c2aa4b18e432384a2aa4716bc8ae55218cee5152a8fc1650b0d33062ff8cc0aa3b143ca8dc07f038554665968599164d545e3f083dcaa2b1a748ff5513810201e4287476f81161dbaa88d0cb217216b4863550f81f60bec03e81c2aa1b0f3c39c550b81ea4f2295dc65b2575542607f850f01020beaa83c65b0d960e54385529f828a4a7c97555058d2608342fb550387c61a84a80c8330fcd53fe31f8653052d53f629186c0a9f30524082812929f20312a7dc11b011e0da40ba54f98efe1dcaa7bc11b0d8153d60828128a9e704a4a498854a9e307340f754ef8bae18a2a76c3230d8153ae19786c0a9d3041c0bb8128a9cf023c05b54e58f461e0aa71c087018a029c3b8c7670ee1538603b8508a9bf0c1c01854bfa97e1dca3c9c10902de04dc3c487928e4f481c91c8726a9bb1f8c3f087d5240e1c9aa6dc6bd066d1ac637f86b1107e1f6444387268d631ab435894d9a55a535e90d835aa4674f8ca5c8561028248caa6ac22f03dd4aee95d8708a9234b8ca4854d3846207b298cc0432631004e98b80650f161fbc09b8013082153465b78acf070a2f2aa67c8210dc153362cd8cc6a9974e2c2e854c98d5e0d6aa63c0e320b953160af8354a987022c06254c181ca3bb28a5c43d086e452aa5fc78902693dbe01b803b00723dbaa5ec51b0d8152ee07287a30eb552e69f18562a96f1b5496f92c510a552d635f8562a967091415a52538886494aa58c821110952be0e381dca95b0a0c0f654ab9aca0c4c6de54a986fe0e2c5044abd957a0df41c2838713c92af6a5489e307262af2a54c39d0722287a9c1d38310ca0e0c1ca8aaea94f0e6450454a587420e544f254a38e56528691285b6a93f19a4387549d8c9a1b02913c705244d526e1268374a9334a843875497860651fa96ad2d505a5525607a80bca9271df43c354918d221952a47c0ed01795236345872ca46b13ac5924c5589d63152436c30306692006275923510da2024400548ba8da1c5ca43470d8d861c32a36c303078651b4a37548986ea192439b548786060f0c1b954858ed61e02a41c30106fa0d72a40c07705f551fe1df825306f151ce98b9472a8fb4e142ba547b8d162d12a3cc2db20cd51de3678728a8eb20a42db5473903a15d2a38c675074a1c725edc20d06752f565ed84eb17a951be1e18736a8db19241bc546b8cea1c72a34c691084217d2a33c4550c5151960ed86cd0ba5518e1c4885aa8c31a2c395545fa86a1c7242fc69710bd5176368885ca8b70c14107545984920a6aa2bc24905a551561248654a8a7076c18c43c78d2e0f1c39d4b8796fa13ac5c3545186d21b02a27d09706ca) (q (ReplayFast.packedGroup 6 0x14cc37b82470bfa228237cc28705022fc42dece3f07d515fe2e185c50cfa15fc1db8a2b0bfe28a22bfd3ad0e550fae2e185c5142e28542ff8a1282db170c2e2816d153228745498a9f0cf61b342ff86590d7636843748d9b0a6616c41fc869f105a17420b6c16d0bfa0d743768bf1051a0a1c6c48d8d07d614bc1238e3f1b321a745dd43eb8b8636542e78cd886bb1aec37b8d9b0b623664299853524be091c6bf817f1a31091e22580f9091a14420b6c6bb1b42228c3748d9b0b6205b46cc416b82d630720ecc8830faa0d720b5c5cd02d61bac37493b082db03e42298511091a14ca0b5cda102d6170c60c416b8bfe171460d410b874a0dec2e185c50cea096c6668f2d0afe1c5c123810b147630946138bc7185217fc2e688a3050e36846148b6914761aec2e185c50dd205ac4c4862282d7171461385c3184a24e449a86430c9a16f4108822d02d60ecc1dd82cf162d05ae2ff86590d061b5436683010dfa4b7c443888511064e44419885d0faa17442e9869f0d420fac42d835d03b203ac174816d02d61d343df45cda58e2482123c5c30b8a01d4039803d0c4626b2085c5cd06f61be412389210215262622785328217228c0854921938a2622451cd9d1b4234646a9817f030a35fc9258d549143193414c921900f201f411981c31b41091e2e686f906f60a1c0858a831b1e24846d08d531142091c6bf924b11452a0e07a8989a74a070c6a986f691471aec6d086e90a69228632186bd07660edc1dc83d716163634a2b874b832e0cd2123cbe30dfa16f42e2816d02d6332c4c4898d1726332433e865906021b341a0833f0daa4b7c4438885272220cc42e85d10ba61a7c35083eb086e0764075874a82171bf42de85c30b8a2a0c5408a111142228c5138a850daa1a0c18086cd076e19649568887110a220c4459391106621743ea87550ba2174c34f86a107d6520c1ad83dd086e086c0ec80eb0216091c1a0874aa763354c35d85c30b8a14d42998131021a113c311822d29b51be62e285fd0dee248437c93a517e20a341438d891b1a173c6ca844d16a214bc2468e3f1b321a745d253a5938a4f225f8cd9d1a3205fc0c28d7f2bb2355237cca830bfe2a122e6c37b0dd617349638da117e20edc37c49ad8c96170c2e28043135a26ac4d884a50bfe25447238d3308f23872963d3b102c64e925f8c5c30b8a2fc45f785ff17e51be619e85c51b3a34641ee87e30fc21f5490392df17e22e8c541817f2905173619e837b0b8a00f414693b10df236844908d9d1b120f742e687e50fc61f843e387d5240e4b7c5f88ba315060c04a41817b063524862e18cc68df3170c2e283b717e22fbc5f985ff1b4115fe2bf89210cea170c2e286f90de64fcc96386228df31be4af4535f81f254ca963c6f30afe1af411683329e7f059c041897d846a4b1a37cc06f00e2070c37c4937a50a0b3a37cc937076e364a2bfc3cb26be25f437c857f0c86192c2e285c70cea3cfc0da85a306a2262c213921909c203fc4c79362a6bf25f437c857f0cea1c6c321864b0b8a171c01e83cb1e7e06d42d1842709c203e424880b7003e4d8a963c231053125f62e286f90b8e10942bf87230d7606cc4be85650b513cfe2bf81b30d7a17142e48f3f041e0cda4bec57f0e4615ec2d446f9a7764fcc19392c727fa15fc321864b0d761bbc2b286f9036a138237cc7230b5115fe321864b11e21be49f983270afe4ff496384dd12f94b1e229935e8aff1aec2bf856292fb4dec72748f18c86192c35d85c5009e013402989af0ad2139c4be88f112d11be62e185c9258e1be4a59c23103dd1be637c92c70cea193414c803d2bd11be696383b312420e941bd86430c961aec35e85c50b92171c16c823510960c9caf886f907964a0ca5980ff01e2138c212856926f6367aa59c5c526c6005c00c89ad120e239c341885b0fb21ef4a5980bf02ea06e2af8c5c30b8a4fb2963c5c30b8a1bcc3118f3fa58e1bd271fcd8f1b120c446aa4921874a3cfc4908e3f0de64fcc37a923b258f01e49e48da2a477170c2e286229c7f0ecc91d4d7b9c4e38fc2a48d7aa477170c5f785c517e21aec5f985ff1ca6393ca5b86ef27da1034721923b0a862f7a490c3a50cea248496395e9a762368a963c6bd0b86171437993f3066608b43114f3f874a2f1c79f92c71c214ec64e2934ea58f4ec4443883d0c86193435e83b916164b1c19d947d83620b5a9d8c5970b8a4c9c5f852c78b8a2fc436a85c317de07d49638bf29e7f06846d14f2d999a3cb439e8cd09e5b190c6688f1b879e1cda785c6bb0a693c0e087808f2585354e2e185c500fe01f431149dd938a4f240e1815d0a69271603c80fb01ea4862489c079038523c62cf93b0903f114c3e8c0ff0a1d1d7e34a85a70e75184641d83de8abb19f436792ac840b2f742cd8be282330d5436d947d026d015e02380571dc5016e3af857280b318e432082d280af012c0248f371e1615742f885f300ae1bc408c86f280af35446a980491e16012c79b855d0be2244c02b8f3f065e0814a7e85d90bbe19c4af340579226172c0248f0b06523c6c0258f370aba17c47a285e300ae016c02c86dd0c22207c3e88331069a3cb499d88f09227012478583291e3635446a9804b1e6e157408b85f11e8a4a1478189c51e7e1b7448995e9062204c476e49c580923c2c9428f031aa2) (ReplayFast.packedGroup 6 0x190c35e92431b82539c05b927d011a14b43a38457079a141c39d82d70b420ca46c88da11b2e36246b48d951b3635fc6c985490b9e0d645f0560d8b86171c9dd835502ce583424b840aac23091c9af84510a6d583e01b803b1ab9370600f8067016d056633a810b0c9a0564b02829682b319d4085872102b237040af931e82b3014c32685c50b8e1114213935f053a0a6c020823101fe3cfc0ac8082ac1b1aec29b5271811a03726e0c6bb0b8a171c6e08425088e110c29b4dc19b82172433a864d021649c42e2820f05420ca412d8da11aaa36646b4843f006e011c0a4960d1b1a088c075869d05d55836326810b0cea49c42e485c5041e1c74321864b057e138c2d387469b83014c33a810b0e3a37043a382350d7a36446d08d550f7e060c0bc8d191afe00f407b808f05f64b0c08a83cd0675370633a810b0e3a096cb0484d7151e37049408d9b1b4235546cc8d8d1b1634f40a8803701d61a740248a829b9b1a745414dc19b82379c10a8dcc9b83088c10c8dc0951f111c54756098c865822b05cd9b1b3e16bc6cc5609ab2a1d1ab03c78b026d58063df8e52abd701e403b8354a77701fc0408354a74f1a746f147bf8b8617143df49c580de27129d2c193031e0cd2963c137270a15ca61fcc3f186630ee2ff8c3a8f7f1efc9d28cf58c0a182c5454bb98bfe2ee2612cbad0c022eca5d1c0e1262d25f62e78bae91470554af5410b8cea042c67a897d11464ff46d0497d99ea25f408586bb0cea17f45d18d8f274e27149e481c316be05749dd4ba38b8617145d1860117420d0c6124ba397460d0c6134cf592fa042c36d85c30b8a19d496396071b4233d433a92c702161b6cb038da112fa5802b03c5c30b8a08e4312807f06a958162e185c9296558062e195f6abe7170caf995f78c02181467855f38b86171467accef0c1633d29fec6db18012de635d853292fb042c36d85c30b8a187c4be49ad9c7e2d9a4bec9ad12fa11449fe810b0db6193433a825b2bee36845bc816706aa08ac11a82310422362c6c68d890532071cb0087a90f3a077c2e795f31b2958062e285c703f607dc2f282ab1b2e34f4afec4c708492de66ce85c31b1e57f41468d892c0216345bc8e3f068614bc6ca85cf18312de62e18b79091a36542e78b94ac03170c2e296012c0728543008a12ac0336246c785c31c7e0d0c2978a3d2bff173c6ca55fd9b1e17145f893a507d618141a18a3eabf34a14a6d55f7935a25f4228867519aa57eaafac04b008e35ca4bec9ad021625f40408453089657da4bed3fd0cea26b466a810b0db61aec60095f51b421b74afc897d0a6657ee2c9851092fb193433a8b51091a25f46c755f99b421b7436d86bb2bee2d442c98535298a363aafbc6db0d7614cc29b8717298a2d7aafad3fd1b3557ce2468b50abd302dca99c025026105660ac93b0a7fb19d44d68cd502161b6c35d85c30b8a4b1c9e481c300fe01f40ae862516be4eee38b8534a7631aec2e285c70aca158c2618424935b042c36d85c30b8a19d44d692c7274e27149e481c300fe01f40ae86251e161c5c5afce531c861b746fa49ad9b4626b408583a50cea1c5c5af53a58b86171454a860115194d8606984e29e5b1af42e285c9041e0f3419a4c018b86171430f4b5f8db6170c2e28d9d1b3216b46cf861f1e5a2a3c6cb804b24da366436d864b04b636849b08d8f180208945a8852f094635541468287006e053c71f8d8d0e8e1a7407582eb0e662db45af83b51b2530066cc8d9d0c96170c2e2849d1b2a11cc5bc83431802180460153618d7a059c1aa85870456155c19d8b7b8e661d1a5bcc5c30b8a2dec3008b789e5b36646ce86db0c96170c2e4807f01021154226835503de368424e8d951b1e36242e7847318020d0c5bc49ad9b461c5c6ce89ad1b353c0e2e185c9046607ba66ec23305313356037807901f203fc90c4a9b8bca1a7454a47dd8fba1d6a547c5c50b8e15542134a8385560baa49cc76701492256448889501051226244844b0815042e08587170cea24e46d14a2b821e14e24eec6bd26c126b62d88d98931300fc7814939a58e228e9d389c51143070c03e81570aff1af42e285c9066a0cdc1e5820e821719d435d810b0afe4e9c4ee485d8d7a0f3c19a457f8b8615fc42e8ce30bfe335242ec5c519b91efe2e185c50df32a3c54d85ff152d15fe2e285c306bb187c6d0416d8b4e16940b5c4512a6a143a085c6bb0216010c01f8538821719d408585cd1b3a19d41d2871b0e7a05ac2e6837b0d76170c2e2816d0f7e21746cc86f90a66112c123835d1b424ba4450435d9b3616ac2fe835d0dee0cf42bf46f990ba36642e185c50b8e1bb437485830af616146c78da1084e365c02584350df2363416f82e711462fc4146824701f236246ca85cf1672264c49ac2030475228e11283eb0682228c146824701f236246ca85110072173c235892180ca1f7c1ff48a384b6346490c924900f211ac28846f98c960a1c37c95370a5e129242ec5c50b8e096c27b84fd09f616c46cd86ed0dd2160c2bd8d8f1b42109c112869d1b2e3634025828717e234641f5834124911efe2e686430c9617142e38cdb10ba364c3df84e90b5a16c46cf8d9b0b0615ec21381b509c216a242ec3b717d11efe2e68d9925be222444587530eaa0f741ef833d05b21efc2b5857b0b72166c65347bf8d76)))) (q (q (ReplayFast.packedGroup 6 0x5a8e30f92238cde488a0fec2b103f9244e03e8912ad430384053569f84fa1952b4ec1c703ed5a6e01d8437262d5a662238082ad2f022cb28556988ee55a2afbd5f719b55a5624680b6ac0703e4b0141fd8bca07f2b3ec4af018954f623a953d2cf953e604394f8853f1e2c09a4295852a190414f5693898e143ab48c53d026d139609b84e508295a3e0b284ccad1b0c1c360566782ce599ab3dc1772cf55a2e2248426ad1311542c3568783d65a16af681eead07125c05b568181ea02dab3fc48d0a1159f60748475014d59ee04480a6acf31684b1e56778472020ab12c7cf0f19356e0a48d5b2c4959d60708475095e538ab39c08701c20312b38c447084559be04680ed016d59b62a58410acd70c7c3605669878a49c2b33c23906a959962288586869b039c1a64019803200840414939802e007c041434d829e08841ec8267061e0d34aab87cb001624e2b31c6ed2bd64f22b30c3ef0815597e02583e72801597631082492901596e11c8624acb31a442fb5657823a05d2b2ac09101261952b29c5d70815579e11395e6aca312b4062564f8556030a660c037198159365148a1307122a42b25c3e70bca104ab24c28905e9591e0438475015159160769244ac87145c2b444cd807a03d404144c18982133432a564188a21442b1fc42f07ce10441fd87630ff158f634a873aac770df41da885aac731b0c3855637876e090c39344d98b424a32268c4d109b2195215dc2bb058e1952b1ac549026d58c60838311024d09ce03e807f0be2189a135c26b0c5e09cab17c4490be24ef2a77c44f29dd1e8e0e387a70f9e1e8c0ee81f705b60d22b16c049086a17943ad81fb8f4e07eaa5dc7170e8552be11c82310bb5490e28b857b0a6d48fe0a4810502f653ca6add4930251000e3f89317000610426acc0970576037226bc44309ae502a5b6c0ff247d2d7615f820f004e03724d6c08b018525f614b829d01ee02da485c5491af9173604a92c2869f19341a743e1809a019c16b82fa83c7356c6d58def062635620acc42d26be56da085c675021605640f1864d143217321a7d62d0539078e33a810b0e3a05643268a190e42096c6c889ad052e0a746c480f7069e36840f18d95092e14c4a738d551afe0c4c0bc83ea83c726b46c4825b021619d438e864d1432056414b829d01ee0d3c6d082d90e7a1c842e781e3067a36441f083131aaa25f49ef43e18c9a1af42e185c507d62dac5d58bb107022d741b883b307c2482496f41e39b4210ec6c485cf043e00e4326829d1b22286435e85c304b6363c37b830d0a5a284c5d6890b17422dac0f18d5507021e740a78b5d0eb2490c27e9630869f362401c8d910db6170c2e285c90dd64ba43748d53046e495c6c7842d08a6366c17d8d97061a08746cc815300960d3c1e98d9310960b0c6c58d3d297652ba1a7c34f16da2da43e684fd262d26b64d68f031b4126b6b1782831b1a042c6c886750e42170c2e496051b1e0f644d681ef1aaa0204187935f16da58ce34e8d98ac6312446cc562f821619d4326962d99860a6ab15c6bb07f214dab14c30f029e049ab13c1492c4b041409a561f8d7a0cec9ba9615827e4f82b09c6bd033a065c19d560d8c0a30ba637c5ff18dd2ebe2e185c517562ebc3028bacab6f584c70e84371c694e5eb0a93971b794b7618994ae99834c5c3c08128935b042c2e185c90cea07bc03c807d13592866020803d053926b6098897d804a56dc05b41598b8617144d68a1925ba056433a810b12fa1c8450c864d19860a7407b93c91b42164c6604cc38b86589250cc5c30cea042c390897d0a5a056432685c905360a5c78181ef00f201f4adb94e70386363c6c88da11afe35540bc830f143126b62e385c30cea042c390897d135a056432685c90102587c66181ef052d330e2288455010201ec2e185c9176a368466094ad0a5a5832660cd911b1e193414e8d8929ce14b41868d7f1aaa05e450c4bb580fe549a4d6c44d16a125f60ac867502161c842e185c50b92171c4be8cc116a202044d6884b0b8e170c5a88443089e020403f807b0b8a172429881c31b1e366c6d08d8b1b2e07bc6ad86dd0bca2ed24d6c5c70b8619d4085872112fa2d44040807f00f6056432685c903de0a744d68cc2ac3f19d408595b69987070c6c74b518b26102a4d6c10b0cea1c840ac897d19820a0c07b84970a622d4403f81c31b22364c1e989ac998319342e185c905360a5c24b8b51010207ba65ec6bd066530fe2e185c51986330465e497d82b219d4085871d0d7614dc326897d2c3e586414d497d8b8a170c30f8d8f1b22366c6d086dd12fa36341ec8c3e92fb17142e1861f1b4236546c78d9b0dba25f4b12c5c929a9588e07d962182ba070ab0fc6430c9a2714a8781c30e8e0bbc1e881571e5a1cecb0ec19f05ad2ee65dc8bb49ab758746ad830d1aad587618783111b59586e98b87cd069525f66c88d8f0b863624186897cac330574b0bc0f50385115e6c78d91061e35520acc5c30b8a187c33a864d0216115c0ac5603892202da50cc5c30b8a580c50c5615843e08646d35613887e10ec70a5357838e4d5ab06c5c30b8a36446d08d191aaa36646ca818308ea295c5f0ca530c02294222bc163038603ec07a829a82b319d408587210b26170c33a810b0e421934b02829d02b20a5c11a871d2c1a14c407b82fb007a) (q (ReplayFast.packedGroup 6 0x5632be0c3b106e95efe2e783fcaf7b05dc73f57bb84a60f141ba57b995e617fc57b57b788b620fabdac05100a617eabd9c653053117762ee88eaaf6307dc3d6c7ad0f155ebe16f83deaefb19ecbbe57ad8102083abd5d25309b95ea633d86050da217a2bd3c25103a95e960b4818c8bbb19c42ee57a387ae4242bd0c6050da21b82bcfc66f0bb94bbe18192eeae9b0f0cba6579d849a5c22b99c3052e655b3627696ccaf370f2c5ed435f876a09141af5799828a06e2989c1bd037603449895743ae86568abcbc09908d15ce60478174ab0f5414b9c9202aaf70f648434835aaf61a8a357c11d02e9174e32f81db0c16561c2e986af10695e5632c860b0d3d20b6ac0882d0d3d510e1da912c90831a043de88331082510cad142b38f7a20cc15986a1288707d4a21579383ea5c32bc8c68f0bed5e3e31f865305395e3617083deaf17010401e8294af131a5cbc3c3cd0e755e1623786a2af07117c251500986f63fca7bec0a30cd609ba74bcf7d201205dc74b57818cd620fabbfc183030a420a1f7c3ef08d14c3e33f930eaefb18143504d0b87220d0c8914d059a0a18046854d0d8c163432977c3c325de0de2bbdc48509321952ac3c6592b0d5de6b2a80b6aeef25f4047829caeeb0e94967577381ee02f2bb8c6390c8e12725a9cb5320c15d5634086a0a42f18542fb4ff3877e485a5a9cf5302f63fca57dcb532eaa2beabb7c053083e00c2bb6c2e12d570e44b55576b8456083abb4c0f92d6d5d9e03d93ceaecb19642ff95af105a5192bb1c20d2abd5d8611b82fc96a70b8416d8b52aebf41c41eb905eaebb1814681575b813a023c2515759809e01340df575781fe0bf2baac2df15595d4e31385daaea3400c31385d8ae9f5d04040844f03d6176aba6d21f0c921ceaba5c65f04dd5d2624f84a300864b32ba3d2d12e8b176c90985e0ae87569c36f57418bc2400c0f553078d324c1ab9fc08f01755cf6ad1973b90862132b9cc239089218a2b9bd3911066174c13186a0ab1b1a4c167958d0bed5cd62fe86a0ab130b7cac440d381a6137ab99c251040e0752b63c6812d8d5cc633b84a4ae5f1964305939110665604239869eae5b533c2ae572ba77608e431455898cfa19642ae860b2b115ca61c882db2e4f08fc9ed5725a8de1924b8453318d26541410685fd26615c8e126921eae43480ca82971f8892108a991c2df2645535633b95db29aa0a6ab8ec68b05be1fa439555a9ab521a82b8dc027049625f2adac0bb012256d2b8cd4b10ab95c5e1cf823f05ba4884b8ad3db0f7221f2a08d41125595c4eaba933328c5563e18083852b1d52462e294908003011c00052338b4648cab72c2372dc91e8e10e87a2ad53110cb54565f885e597ab53c14b2d4d58b610c962c87c301ac1f05557829e555a9fdc6d927f556163669584a7cf014c9f348458cba2112acbc37d2b2d5bae22096eaadbf0384b6f56cb8cb65b2ab63c65b2d8d58de1bf963683fb08640fe568d98825a32b59c6cf2d6555a60729568869b060c1a657118116593aacdc6892b3554ee22a953aa43318ec90c520b8d02482a2bbc4410aed5b8e0a796e2a6bb013c9ae5631829e58c2b4bc0e52d2d59460729650ac9710ecb255635829a58d2b23c0e52c8d4b7610992dc96bb03c45ae54e381c2538aaa4c2392a91554e10c9552aacf0874ab354a9870a52a2a52c39f29494fae36893eaae0303dcb8056f388925bcab76c2332dd95ac623196b0acd303b4b3454ef846653bab29c44f2ca5271631d89c499ab18ec66a55818cb256021a7c63b069d21be342886ea95b08bca5654c781ca531aa60c0eb2981219e36a886690ab052442a48538daa214a425c229109520c611a8830ac8b0234b224d5981e2356202bc04500ad49c60769270ae1f0f3c3af540b8886502a943c443250d49e60209278ae1b1a6406d82d6ae170df416f9596ae130f0c90f5597876a565cb1d570784920b3a315c62b0c5e5362b82c5a52a854d1e11a9346ae07102c01480b8ae0308bc14182fcadff08bc0f556fd846e18a23fac0f90179004e21d85cf016e4914235825b07fe1fd40ef4003888a130c21440018026000c0009606adf7020403d82faadf3011c0a6875cadef020403d82fc83bf08642e781c703bd2be607880dd1ab22be2b7ac5a30acd5bce2f88424ade318fc27156ef8d321382b76c5d703dd5bae11287eb82a61d722bbc1530dba15da004c03b0fd61d7400483faadd303dcb5b56e78c92194c27356e5aa6e488c31456e3862204b2b70c0f90922539ab6fc47929c55b76a03861eadb718e43248296adb303f49e456d781e603725b6c23716d95b5604e809b0ca95b4e07e8510ada30274234569581f25a52b67c4a929854d760ab935cad9b116c23d56cb85c25064b64d2b90d455b1e16f86a0ad8b171c2e286bb0ac25b0e2228424aa6b530c08494be85ab01eca9a42cd85aa192416656c18c2a5412b5fc66d0e415af6445872aad5b5ab424e56bba5860fb43608309006155e632c9578a44b4c4491285b8ad7303d4b5bc08f24895ad632d9574ad671b0cae356b181625abe127809ea6db4db467e56ad8cee491424f56ab83b643526adc1051ab559b621b83e7095659b2a7ac14929e95aa692e940a97231b741888b90ad4f0d2cb128134ad4b0c1c08f54f788465964213411d823a53dab50c0872d41) (ReplayFast.packedGroup 6 0x64460dd8095037d4d862829360b1c749e42fd98e30bed457e03d81c3301544ce899871722bd5406a8083deb21f1664645590d8b4a1d24a0d590b8c16180461c590980924d5ac83d2b93109569ec4295a7256560061cd980090575064415931ca5671b4c959590588921092c24c6ff30916406c8085b6b207453c2e790de85e703c415f82f2a7e34fc4b1c590190e65082c7fc691084261840d184e6ae331b3cb8c58fd87060edca085719ae3256eac7dc67d0d9e21e443b88711066208490386a10dc20f5c2ae58f984e2039c13658f781d603a413758f588361372c79c6cf308e52c4add546187725182be1d2a10e55532639587290c6653222a8d7c30aa163c63d087ccb1df19f439558ed8bfe21bac69d8d3271163ae16f8383076a4bdc9db58e9879e4ceac73c4f12fb563960a29860b1c711241198628b1c31a3caca56c7809601242f554cf8d9e533cc234d0790f220ccb6347dd8c0a17fc68346138fba184ac6fc69509b9637626e98db888e109ac6cc2df261d4c4633e956d2621635e07d82fcb1ab5214a7a58d3a5725f6ab3bc4532ced63461a186c70dc14a362d3928cb19f15bc37158cd85c24c3ac65c59b31931b5c98858c7ae1e1d1ac62c3b92e39630e278865b0b6621cc3845823879e608ac60c6cf0e494b9e0a28564883305142d1869901b60f2cc0e81bf306e63041038203318652e497385630136106435f82d310920cd2c61c1650106111c22884deb1830f2c2d1929f25d65c3420d825529bd60de06d869901fa03ecc1b58bfa40e604ac5ed5250a56129ac5dc37b2b714d1628b9344b173009c0158174b16f036c270535784264d5aa97c7890f5654bac5ac087018562ce14396e8b16303c417d58af889a010c02680f1268d62b61d2957eb1570574925542982a2041ca1458a981ee0bf2c00d801276d629e11482d6b14b009403b8130b14716bc8b6542584a65092c50c5fd2551627e0908538b13b20cc3ec589b8a7614642055899820a3302c4bd2a92bce17dac20c5c330815f2e1cb97caaf7f10ecbdf558987725622b88c0e32e2117ae36a85eaa8ab1c04a2a57cd8c9a5f32a32c66528c955260269548a9670734a59555d8092557208cc14d02315aee02996baaaff19d439053eb8cca1804a32957f27d56256c0580f1037d624e8618f65030a3a02c48c6390e69623e04c83ee8a1311442844bad8c0a18045d6588d8cda5f62c45c60b310948f606d923cb1131964c43c60b2b76569cc42c67f09e21a7ac41c3f90bfa4fd2c40c2dd156161fe122835aa61f197498757958cfe13c4bca538ba7161c22c3ec38106fa283a50dc38106fa286ac3dc3ed081561e63bf94f4ac3b0684b0e587789e21a8ac3ac4f70cba1a8ac39c67d0d3d61c6344978098e713c463952318b3a48c2adec4eb2b794b1e0a692c6af6f199cbdb586f8c8e1292addc6c52b7561b641087d6989713c427b8c4a96e713dc5b9585b8e02616ac31c69930c561ae34c9456b0d315bc2d95867a50e14daa14d42902556196302886eb0c7036c1685861884215a2142c24905a109d613a82850ca9617e0be8e84b0bb0e3c51d585b8d325152c2cd23910b54cce1ad93330e2120b6305882cb0af5dbc2fd58538c72614ac2ac65b0e11614ea9284a50896143ac28c23524f9613e20d83f6b09b19f43448c90b097013c02681b6a82b116c34f9415096d5636128958cb0930914c18578188b65e02c23c6cf26216116b6a8174b0874a1419c58418b8a187c729583f8cb20b74a3287b58f6a4f6ab40c08f2d0160f6180831c956f0e1c1c58ab6a9b30eec345824529b160ee32f865d15a960e606d8699306f4c1cc1ac65305a560ce05f82d6b0631a3422d884287fb1fb41fe582f81b606fac16c649053556ae90392392b5517ae34185ea99df182c677582b8e924ceaba9c67103dd1ad618086b52ae95d3e32c883e970707acba7975296bb08a45ae4b7797062ddac14c1cd0d81537e18294deb04f1c5c8b64b83974a13b45c15825ac6e1ec243ac3430d9e21d2c11c7490e71608690387b0b0270ee4c074aedb0262bb2c0fc7470e3d2bb6576839b13d560761e59236b037036c166581995d60b6c5a2581787360e045fa581581ea4d3abffd7ff174e0e4c543581387320e5c54358118cbe4aaac07c68b2559600ec01839b144d21d61c888748faf1f5c44295aab01b0ee4585580b837e06ec04a80dcb013021c07080a8b00f0edc1da8b4885e708a4179530b8e061a5c98558058b4a1ce2c01c37d07022842c00c82b07b95ffe1cd839514215f16be28378affb169497657fb89021952bfcc3cf2fef169439d57f5874e45ba553c2e105be2a9abf9c3a52e455fc60db873303715fbe1e8875eafdb5b5435757eb830639ba57ac30307860e94a114af195e2180457a57e985b6565abf3d70f0a1d5f5e1a197d6afcb1a3c2fa54558cea042ca2a57e385be5d528f4d19b0e2e47a2595d70f16555e1e34b9786afc320cc41457438cf618143689742afbf19b42f057db85be5f6abeec3432e155e1e2d29786afb71a0435157d9808601042f057d78722174abeac3cf2e095f4e1e781450b4a06fabe8c06700615f3e0e48298a8bb1704a2e57cd86060f04960817326ea05c496157cb847e0b6c7be57c9acaa02eabe3d2c125e25f1612683b0a3871a748e157c3826607d419d558d8412))) (q (ReplayFast.packedGroup 6 0x37da352c5d515ba1d1408585c50b86187c4a286a510b21d54428929d0c761c841bd86e90bfa277432186bd0b8e303c3118073045a0ccc19b9369079604fc0a28afb25865a2c556993d1761303e4ee86bd0b8a172403a80810afe04fc9618c0f035e0354ad84c0f810215fc0a285d50892114c56e85c50b86187c3a2863b0e422d3c08589450d4a21643aa8851253a0dec37485fd0c86192c32684e117622ab4b058afb03660b4a5d8ccb719ee21bc64a4b4f95ee2c766a981c295ef170c2e28af380f665e2556c6bd1bc2378c2d58de51b1a0f7c1d9819b06691a962e285c30c3e1ba42fe89dd19ce1aec35e8af30cb22ec435297e3163a010c22785350c4608b419b810d25862ab467b8b4f310a65dc06c8c9a955b2bcc32c97e30c9618ec33d95af0d3e2ab42749977011a128a579c5c30b8a2bccad68d028d4b192c31d85c50cb22ec458e849d09d21a7c352867b05c22bda5d8c659176233dc57b84f705c21a925d8c6590cf656bc34f84f715dd2c7663895af15ad25162ea85c30b8a187c37486bb0a66339c2e18c370b8a175430f8745185a042c56889450dd22b742fe89dd0d761af422785350c4608b419b810d25862c7442887f728ca2dc258ec5c5187a19ec2e18c370cb21a84c4282dd181e2c7406c9976971717142e3990495bb17142e185d50c3e08dc974807b08aa0bf437a810b0e89175667385d50de6610441bc5c5176117562ea87468f73170c2e297b88e97170c2e28c370bfe30f23a0cb1d05ba2b422eac7b90baa1d046d086bd033a1d2a3a0c6bd0dee15ec35b85c50b064f9c3dc85d51c52339c32c856b0e82190c3258add09d22e2c61e8c15185a19ec207869f181e215c2738753106d2e2e67387410dee1af42bd86b70b8a160c9f387b90baa2b74321864b1716143c2738d0905fa08a49b44d098e82379c57d8da132ee66325c5c0fd1b412b766a78e290c86192c2e284e11c6a12b464d8c0f15ba5d945c548378b2e16e23dcc5c319b1175667399870e821bdc2e285ff187a2bdc17085d50b9e36a4ae78d888bab0b8432c85c5176e1b341c881db0baa36bc41b852f0a561ee46ab8db904d6061454c4bb19762182c2ff8d0e9763170c2e2975d1a112d2e34e8dea8e83042cccb810b330e277467387413332394c5d88b4b021a00fc6fa999b1b46063c0cc81971c224f841e982871c0d666e6fa8da31bd606641eb8e1096971af42e185c50b920cd4a6d884b1bd60b7c1e58b4b0bfe2d3a5d8c5c30b8a394c6df8df51ace0c445d859878b92170c0f8810b250a661ccc459998e82170c2e28c37187a17fcc2059978e8a1bcaccacd911b1e0f646c659938b8617241409991845e07b2cc7cc41331b190c32683cb0afe065c16959878d7a661ab19cda12c663632cc5c33105a566263a28da2b2ff368ccbf99878666066419b59859b72173c70c59838d7666062268534902b1bd422a92e88b9b04542e645e98da21b1430088150bd14b56321864d25aa3102cbfc5c30b8a187c116997d8dea65ee22a8622b2f301e431159778c86193410182d0b2eb1144287583f847e60fa5dec45332612ec65de8bb10c022edacb9ca991542181454f5971a00205fc742596f9f3a3e0c1568edcb2db65b47b445eb8ac615942cb840d0bd54d2622893488bd74c9c96285eab2db061474256398cd258e2cb5c78b027165a61dc82df228d659e58a82dd159556ce9ec97cd2b655f168ae90f904ca3b22b78d7c506e54c3631c96f0a2bf0f04986830327720514ae297872e0a1694c0286ed22be4f3acb2c3b11fe54f1e21d93c6a7b30f049ec930d045601c41aa803f0086490acb1c6710c2a176acb0c2db05c223bac5fd8bf10c1657e1c1870eb2bb537c3605441909e202c33f930f27860b64a20595b9e7a12d48f051e5a3ea47942568f42b2b31a5422f84e6ab37116cacd59579d9240940bb8fa8b1831a24c6058fb8d1e5ed291ed307328248f2abbc6c30cb619f436798fb2aee0f4c1ea95a8aaef63ec361865b0cfa1b3c2ae972d110e0f64abb58fb8cb61b0cc7d9638ae3b1a4c106992728a9540616f95012fb53ae61c9971c9d4f0e84c954e939d263ae41928ea6b2ab329c2cd8ccaa66b08fc99a571b8ce2079cb8d5953809e014c2b45951860a1b02c13d82722f9653e2bd8748b29b11dcca5c4af29c55a660299698a3d712a42cc84eb0a0e47aac19c1f530656526af5934eb28f220c3ea88850f8e221c3db93910cca090c18083852b1e1b340ed946504da0c64c7c831d076e175421d82230fa51d5eb1d87572e5121fe345887eb28b0ccc0d283369efb1b5cc0748358cba1a0416e88351ef9650e96f92c510cd65062228426a52f1b6494b593f8a2e6392c9ec46701ae139ac9dc2dd261d5d3e2df974eb2730f3cc025937ae42480c01783ed2e8164d61da9146b267197cb9e554781f2551ac4ed63b313a5f8ac98c5c50b861892c97d39128c9535e1db887f90fe64bc35594d6b25f4ab4353887eb25b4cec107592b8cb61c2ac94c3b72991649e2fd85f707e25c7ac92c5c30e061904124825505f21b04ba0840529bd648e11981ecb2430c2412b8378aafb595405a531d8fce0f7a415c68b263a20ac3f086a72af9647e2028538b23b1d1c9b2591b841a5c3294bc685252d646636b95c6b22f08b419c5915a40e4abac89c08f00611cb634583b90e59) (q (ReplayFast.packedGroup 6 0x224e70d80071aba00fc321864b0b8a171c29e99790a8635c4709804f0856251496140079b2a001c69380f51141001e7058893000e05dc6c18d951b5f1af49d24a1581f62282449ce0b1be2088410e8dd7198636ba003d43d1c2a382c6f8814f000e35c40828a151a4e37e4093889301d6272c6eb4df99c1637c42e185c906220c3c6d78df91b870a340f84a15800e35c4082943d1c2a382c6f8814f0b8603a44498127062257e46d74893820a011c70a8e0b1be2053c01b85c50b8e1dec3c08785262e10b42188e132d22109a003d43d1c2a382c6f8814f006e1714a6d88930f9a1e0496e80071a8601143ac879d1b8636bc18881270022078450a834b27fa5ee26e6c5c90b8e00f4c894dc3a87a385496e94db000e350c7058cc31bae01146f8814f006e170c2e492851e0607c46e18e1d04b63732003d43d1c2a4b74449878129b6013c7058df1029e00dc2e185c92b6e375c0038daf008217346c18107024e0c3c9428f0303e237e46e18e1d04b60a34c828d270ece534a003c8930f0256dc6eb943d1c2a4b74a6d804f1c1637c40a78037062258c40938d83000e00442e68759007a1e74693826503b956de7058df1198636bcb1881a31b054b760728d43032e3652449d43d1c2a1e8444980eb01ca4b746eb8d431b86555e11482bf1881224e01b943d1c2a536c7058df1029e4c5c0248dc31c1637c42e192851b5e0c4444954db885a10f421897611c2d534e04480e7014950f66ca80fd1141387e14c83a69c1736549aa8d95269e536c6eb95b71b86387c705879d25ba1d9c35e80f501de349c6a194d3010e02940bb8c151b05387eadb8dc329b6375c10a8e0b0f3a4b740248e1f006e064c6c18199033a35c46a18149287a5c42a69c5c30b92096c13294d31b5d536e9a88d94a5bb38542e185c901d603940748dd71a86349ca6d94ad2aae37e46d7825b25b956de70f8e1504563104adb80eb01ca375c15f8d429c3f10b470f55b7ab6e0ca46b8814931e200dcc58d3172cb71e2cb1355b78456310415085c30b9265dc3c587752b6e375c15f8d43316a032469384a9095a52b47098daf1716087c70e55b7843662c2705c78732ee382a5dec2390dde2ef270fc5c30b8a385421e95b71c2e1bbcb2d4e0b9b861ea4c9e83271c3e387410c8e0b03ee071cc58d6051b5d382e70582a105620aa46a18dd7046a62c2c9ec787327965e629e85c50b8e151c2a58e1731b6384acbbc329327b589c6b85905809208643ac58f18092011c6e183291ae1387e2e185c51c3e1bac30f57d1869663c40ee57b98c023872bb0c9d71c255d760a59534abff0de41d355af850e0bd2ad6c28d2c89555e04695e4a9b7023405a47e98fd24b7a9f8c6430c9a662c352534b8c0217fc67152b98d424ae4c9548158b86171440a86f29bef37dc02886430c9a0f149a58df6a76750f44d64df78d7a37da9d3c03f0b92171c04a810f00614e2e57b976095f735b46be85e51ae51d0657d874118854a2e67985ff19f538ae7158e209c2338446cb44898b86171c2444e2b9c6a17946e44e119b1617946d04dcf9b9e394a6d8ce130b9e36c26e7cdcf0bca38aa6fbcda728fd37d611a97569bdf394c70f85cf1b7d36de4e48da09b4f05c40b992c29aaf06b41bb4d2f81ee24e49224d0f88aa08dcc984d098b861724cc848a1a69e2282681cd2708ee385266acd8d04c63642636c5c30b8a08e46364c9bab92102a638cd231bf211d46fd4c6d889e189261ecd191b1a09946c44c378b92171c03797d0982b063c19d4c0fa7e21b825dbd4650fee21dc9104bb19b12363c1868d9096e34ecc6aa4aef8452310256ecde31b7209946974ad7843a08846d44ad1891a102a562c6bb0a71275e2e285c70ab2109a4eacda70b9e370a4e5c6bd0b8a172419a884b29b52726aff8d88928f0c44aab494581ae138a3dcd38b0ba11d2e45185628bab0c041c4831885c70b8c67385c30baa1d143a3810b2c0a1bac3dc8c370e962b444a38b708f7317543a2810b19ce170c2e287b919e633dc5d4976515dd1ee64e4806700de01ec17185d50e8e1bac3a2810b19ce192c2e1863b0b8a171cbe683a70e422d443dc884901fa50dc4a284f715ae31c4636976516fd1ee62e385c3139201ec2ea87450c76042c171874700de5f341d3872116a21bac37686430d7619343dc82f501e20f2c16b8329036e497c29b47b982161ee467349c985c617543a386eb06a60d443a2810b19ce0bf40e187b99b1a0b843dc8da0928b38d46ee82e10f7120de9d38e468bab0b8c2ea88371289251e0ed8dbc906f0b8c6738e53106e0d4437889470f720b846f582fd01f6368a4a3cce70b86251c41b89cb139227542c1936293ab27146d14947906e58146df864b0b8618ec2e285c70bfe173c4eb89d5176e387c0ed844d0a56102c3dc936319aa02cc251494585c6339c3a58e530bab2bdc9a78da285c71af42ea82e332fd250e6df8deb04ca34d242ccdbf1bea0c446b346a5845a3102171c5c50b86175430f86e915ba1b6c2fe8ce70b921d1408599230d4a30dc61e894712862b445b886590cf6076ca328dab1b5236dc3fb815305c60884428928b087a1a7a352c5d50e8a042c352871715ee2b746a98ce710b225140e18d8c955b1aec35e86b70332064c9f2494595f60b847f98ac506fa2aea42ccadd1baa37bc57d83d70796) (ReplayFast.packedGroup 6 0x70a721c0bf0086013cb0a4e259bf2549c7124e3d895a31f2712c64b0b8618ec2e3840b094603f49e48e249c4738f47114e258d7614d431d864b0b86171c2058dd7094537e62e185c700fe01f403b81651bf2102a710c64d0c96027c02186bb0d7a1adc2e285c900a6494c9f08141246614bc9f24e0fa50e494c2d184e28edf13fc3b788109af3001c07a85c30b8e35e424b951b081535e607a93c91af138067008c829af303d46bc81c300fa37e2700c58f191537e635d84070a6a057400c81309af31aec07a85c30b8e102c05b853500fe54ca6b1c19b0ac931f66238591191531ee9e48f0a95a303d424b8df892d34d3c37b45018b86171c2258ad082ab02fc00386430c9617140aa850112d231f4047969509c64a1c63d8c7d1c3a1aec2e280070c86192c05f808f2d2a138c94385691c42390c6bc8d631c4a0b8c0c9873a9ac7358c0c38e013166064c6f280bf0c86193470782d3055a2c9a712c7231c7a001a6bcce451c4a152c6bc4e438c86192c05f84e318ed31f6003864b0d76170c31d85c718fa660c20585352db2128a71ec2e30d76171494385691c4f4ddc9bd4e239ac639140c28d3098fb02fc00386430c96171424484e3250e1ee463dce1718f338cc2568e268f73001c29585c5250e1aec2b0818f1aee170c63d8c7d18f21ee42ff8c7e8f73001c29586bb0b8a4a1c2b085c318f612242c485c71c46113c5a88c810d921ee2711ce4d1c6a16bc72047b98cc21ee26bdce391c9e16bc7214d779af635dc2a185471ae535de711854b1aed25a62808155017e001c321864b0d7617146cf8d5512c2138c6cc9287095e365c4b4852b1b36582c2b0854318f138862e185c7011e125ca19968292d317149438d5512c236646cf8d9d030a16b44b48d189c3b013c71049698d7638744b485691c4304546e649618b86171c22584890816367424689608a03055400385c30b8e14042258489081612340ca8d551b3a25860c28d188a03065428046038b861714974450182aa0114003864b0b8618ec2e285c71aaa36640728603089a14ac54781a7081636749368d971ad211ac251975b030e12b40a48d91016a36344b088130a0258cc6d18c998dd2187a4b0c0370b8617243ae8211043607bc6c44603817e001c321864b0b8a180c27085a324a5180e6cc8d9b087a05546aa815112c2039400386bb0b8617149438d97095a32646e681150aca35a42a48c7b18fa386c6d086030001386e35d85c30b8e113c64d4c998b8a001c9438d971b3605546aa85c30b8e34640c181851b22367470d840b08d634646cc843d1aaa054407280371932355401b85c30b8a4ba431193ed045a08cc6c58d891c7e30f4c844c99810e3664256843d01ca01146d08c992c66664c6c4821f2a9a4dbcb284c998b86171464b8c990c064d3270dc4071b46386638b859482ab02fc00380430c86192c2e1863b0b8e14bc08785311c32055470d81951b3636746cc896125862624bad8d19081611dc22784431b4213846cb925f095a363c37b86dd189925866cc8d9b017e190c325804f00a6360c6b484e112c2365a70dd8ab1b3d05562258155249630fe03b850e82ab14bc05f8e1b0986168c0ca8d9b1b2e497c6c7924b02aa354c6b48da10dee152436e8c3e9c3714bc321864b0d7617146cf8e2109cd386600385311c3236746eb8e1a9c43063c2b192529c37165c3258531017e190c271852f0d76165c2e292870ac238c471e85af1c3938660038e190a5e386c2cb852f017e190c32586bb0b8a139c3a592529c37165cb628e1b1c3b165c321937b2b2a0b8a70dc5ab1bae366a70cc5970c96001c29780bf0c86171427192871c2e320c2d585ad1c59385e25784b51c4138563b880a49b2b1e540b74d838d76013c02985649ae30134a254d5d85320ec26a1c1612cc92f8608692c2810b170c2e28be0800f02140038d5d007e36540ae81950386067c0d0807b00f2019c07a80fb25aa587a693c1b10ac9340e24887f498c329f42c58a4c912716342c78c60810b192c31d8e1b010a38644498d831a86349c252817f14e629342d58d031c2e5b646ca4d439c36021470c864b0d76001c6ae803f0c7617142e485c71a86013404696452cde00c4085849d021a35c4cbc8e130ad21114afe4e13994229ac2c78caa9a870214321864b1a86138c27384451c3a1aec4eb85329a87350c0428e1b0d76387429992dd095e12d470a8e1308a2275a96ece1b010a386464185ad1b2a5b6470a4e1d9126001c6ae96190371224e35d8e1b000e35744498d271312013cca98d7132f225da449c0071aba251405088930c9618ec04284a51a86386470d86431c2a138c68185ad095e3122449c89301fa3652449c0071aba38740b088929c3b02145bc4e0b81f212446fcc0bd1be3042c2ca4085a87a02126ebc15d26a5251602693a69127070c6ca48198b8a171cca040859b2a206470a8e1b000e3574321864b0d7617142e3815d038601ec07780851a86138c6c184af084a063c70985691ae2152c63c48199c2a386c0038d5d0b5e2512042c0071aba385470d803f02d214b470b8dd7112620649b787851bf235c4027810d1be24b0c04680851a860394b3e4df9821265e409b4df1807e013c086819727c1375e0038d5d029a228c6b849458a5a385a449ce151c36001c6ae843d0ae665e4449810d1ae1))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac3b4881b0aee15d42d5853d1b3e494c6cb8549036235a2176c0c705da368a416c52f1aaa170c2e3840b08d63464021882d0f021dac3d080ad0156039c0068d8d2ace62bc6c7482d9aaa0134326863b0b8a53d4b718d691b1e275c0ad8f3f24c238444f6412d8a02112c30187eb1a32363407385c30b8e102c235852f177a35546c78961029e02b43b4877f025a3c0c71f47eb8b86172412d992318791dde2358d991b4210fc2e280eb0a06204c3bf812929ea051c0a78d690106363c4eb822b1c222a52176c00705da20b452d87eb1aa2067c416877695a329842054a5b800e1aec176882d091214d42808d51128a392469a817f1b0d20b602186430c9a14bc295882d0a02296c026819f032e064440887351c464f2c9614a618c9618ec07e95d294b734dc6a581851a210bb600382ed02ca4d4c41649fb898e4a1a416c52b0a5e30dc021864b0c76128c2e485c71aa20134046803110231aec35e81970322047a176c00705da1fae2e1844f0b8a30049f686f48f5717145dc8bae8eef1bc47298d7b03fb57cc66641558896032607e850e818f001c0aa80c703fa03222afc659105907f6003864b0b8618ec2e381fd0abe05742988bb50816585c251476f8d761af435b806701ea4f922afc6bd0b8a12a49438e1718f206540d086bb033602fc02186b70abe4dd49f2455f8d76157c56885348c1338d42568e288abf14ac325863b0b86171c226840b2a16128a0fec0071bae122407e8c7a83ef12a42ce937a819734a425a8d308193171425492870d76170c2e38d97095a12d46cc8d9f08961224280840b1a3211ac01a80e12d421da43bf881b019214bc6cd8433019635a42b285492df2053453682110aea182436d99311b41032e3d58d1901c200d402280bf03fa368430193f11b1a362c155821503ee1fac0e38d8f2c0a3622064c6430d76355429a94f51ad2056c2ab81a70b0e35fca7485a9029e06cc6c786ed0e6d031e0aa8007018e03246cb80cb0b86171c221840b08d61714929928700a602fc321864b0d7636642718a8f0abe366c6b4843d0eee125cae48d9d131216c43b78d7e8eef11ac325863b1a32128cb5085310ed261e46aa40cb8b86171c6cb8443081611ac28094e31a31032600385c30b8e03242258501081611ac06594e31a51032e2e185c70896102c2e2928724a611ac28080bf1c42063ca7193b10af6187c3df8d32819302fc00380c90c96190c05f84e10b86001c065844f0b8a188c05f86430c9a08dc1168dd91b8a0b4415589fa819702fc321864b0b86171406484e1019638a2193c0430c86192c35d86bd0d6e170c2e285c700a64a1c221925309c6102c547855f2b9206549f242ed8de25802064c6430c96171470740c782aa02fc00386430c96170c2e2840d05da0c9c06480c709c238d4065ca6314c217fc53240c78b86171c225840b08d6538c2808045017e34cc21a80cb1a3e038c11180c7031e140468a87771a261e4e0a498988eef140468a844b081a190c325852f1a5a4ec42a48a5b032a139a063c0e3089614040218d17018e3454a6187730efe1e2464e40c79a2e022c11180e3086a03f402280bf009e4d740ab93e1020604346898cc1029e348493082311a3a346c15581c7018e554c3d387768197140422580bf0086204468b808b0196017406287730efe1e2464e8d15009e4f84424810d1a42053c68940cb8a02032c1508aef1a3a0ac469281991a2e022c68a8793034234c23c9c54b0f252046280840d0c86192c35d818f032a34542b484e71a62152c52d40cb8a0202fc0218d170116032c3b9877f0f12327468a804f27c2040c08681291a250326206844f0192038407188110a02180c68f40c98b86171c227840b08d610346bc87690ee65a8440885010c06347c06482a105561a9468e48118b86171c227840b017e190c32588109af3170c2e3844f081611ac2068045017e190c32594e31af220462708d2b092e37e444b84cd046e08b44088ddd0556372264ed4f50212344cb1a8c9c9af314043bf85c3089e171431193ed042208cc6908d1b00725b8c3f58d13193b14bc69648118b86171c227840b0c86192c32684e11a56125c44b8df913f6204426647eb88661faa193c5c30b8a171c6cc844b0a02102c68c846b006a021c07080a70ed21d949b780c705420c9c3528d8b05564ba46c643278efe01146d0843503fa366c2978d5529ea35a41938d8f029e08943ae43278652362c15883271b2507f621a87ab008a5bac6c796051b12087cb7c8d69064e0ca46c981fd1b15325e24b8bb508150bb60aa82ec986f1aec2e185c73302102a408c22d05a10bb6325840d0c8602fc27484e114b905560038155186e35fc6bc85011b3203941768d9d02f635542978d9b0b6210f464b846b0ede365c25684ff10224dbcb4b476f81ca171494384a90edd325e2808d99017e190c32585c30b8e102c03d8443017a13846cb810b1c790bb62808d9901ca011405f86430c96170c2e3852b0a62125c6cd8e1b1aaa102c93f81511b42368c01b817900f6110c6c880bd09c2365c38b825b051a0a1c2568d891b1a498cb199429192e327417682eb06220ab4c004d799afe34645b8817f0a62367261bc155000e35e47128531186d2d2e7298b4b1c7130de00380bf0c96193404f80430d761af435b8e43023e4f9461b8e4580d2) (q (ReplayFast.packedGroup 6 0x1a9600383f91b6217944ea46258b8a171cb61461388a6180a2bac575026d17361f384108b7b017409a4577af6204d22bac78b0fe21042281c5c30b8a3262265c4cb0a1d14060838cc0864f08e498c422b8c8619342e285c90456083c930832501fe5032176c04f17c1049e02580491b89031e321864b24e206d426e40ab9c82242c7144007800e02ac06381271bf203bc0e141278156031c09382ed064e001a244c7170e910c9e29580ef269e1bdc32185c30b8e2ed45a88743033a067c39d41dd8b8a2ebc3d5934b0c162eca063c007018e02ac09381dd0a02170c2e38c97018e001c0558501091235242818d370c86192c2e28d1102ee34ec0ca8d4d09c61ee494384ab1a89077628084890a56140c69b80430d76170c2e38bb5064e102c6a295c903ba15d40ab8d5b1a7115d66a48d4f0b8a070c03c806701f64b546a08a9b1a7d1406281850118f5140e29896210a03170c2e3807b15a1049e05580070b86171c227840b024e14c45309620825b04249634127800e031c17680ab024e04b422786030a02010c321864d0d7a386c0ee82d30d4a0cca0eec19903262ab43b78e44825b113c28085c30b8a14bc29586e92a3e34dc6a586250a7a08b465e8199032634e491f8d3a824f02ac1768007089e170c28086bd0b8a188c1168197066d02ae17680c7000e1aec69e80ab089e049c301850103ba122409685348a031bac63641dd800e0bb40638d3d024e170c055844f0b8a188c6c78d8d1b3235540a785c70b86113c205804d0086192c31d85c9045a08cc6c58d891c7e07746cd852b09460234018810302561e8c3c141dd809236340758d55006e15ac21e8e1b0fd64d5a093c5c30b8e02ac227840b009a010c325863b0b9214bc2988d9b024e3664251843d01da02340188103021a04bc6b493191e060534108822d046e36246c58d8d007203acaae41278b8e170c05585311b3a25146bf852f1b36113c205846b0b8a14044fd92470c0634643118d971b1e36343f5817f0422012c21981530ae902ae0268127089603cc05581dd30a2140468c84891b3a25146bf817f0a5e366c2e289fb0156555c7088da11b1e1bdc36e8a9683bb184c09380ab1b42122435d8d550a6a2584c5785bc8157112c07985010912184c6c486bb187a02ac6aa853512c220b2055c5010c9a18ec3098299187a36842e289fb089603cc021852f0156363c0af92611c222b92093cda10c26362410f80391b3210fc093852f1b3607746c6963301d6140cb7c88a31ad1140e07588130a6236742978d9b0b62140c23584772cde34620eec1271b32013402185c90b8e07740748d19011a00c408689cb024e01342e385c9008636640ee80e91a320234018810d1ad214bc6cd85311b3a16c4aab80f10d76171411a927d0886365c70885650a9232c20eec6131b12555c6c580f1024e14bc6cd89451b42366421f821f0072013402185c90b8e077468c808d0062040c0868d69029a55720eecd8b009214bc6cd8da11b3210fc6c4821f0072077498b881d0b9a363c29885770b6236722e6cda11b12362c01c81dd038e08d493e84432c5a365a0eec52f1b36054c6c7823524fa110c70884071afe17142988d9d08ee05fc52941279b42366421f8d55024e346407481dd0b9a053c0a88d8f315e366a2e6c6131b12555c6c580491b42087c01c80430eb21df42e694e91afd1736aab8d8b009a17242e380950b9a00c46b481032ab907766cc81271a3203a46aa8da1087e184c6c4821f009a010c326863b2c6630f414c88c703ba17346b48793030a060c6ce8d910e2e0ec20eecd1916e227ba093cd551b32013402185c30b92171c076808d0062040c0938147029e05240a88d8f1ad2366c2e6844d0a5662bc3768d7f081636746c69633139e1ddc2d685870aae367a093c04d0b8e1724021808d0062040c0768d551b3236843098d89043e1aec3ae80eb1b1a555c6c581c710360a8416189c10b9a35fc4e78a5b024e1dec3c087610f42554c0ee8d9704b6110c4eb95c9291d296e6aa8d89062638fc4188d90939f05ecb418d9c9383555c35e833a9037555c02685c70b92010c04680310d761af4938881b023e06a419d481b8c86192c2e281b102825eaa3aed66f1b42184c6c4821f0072366421f881b0eba204c3ac877d009a171c2e48043011a00c40818d550b86171423584971b3a3c2c660812b1c7e591437698af0216296cb198d050b1e140a40dc6bb0b86171c02580471b2e35a422189d71935184e6d0804d0086192c2e1863b0b8a17242e3881b1b3210fcb028d8f044a2a546ce8aef1aaa330c61b8037029e3634b1984a301d603b4046803102062ee46cd86130db62ef466089cf269627025dec1872c8a0a346c84613889a36646c680eb2c66368421f80430b8a296c2bd858524a6020c6cb8227009638443094bb99b1e36842b586dd0dee296a577ca951b3a58146c78da11036366432585c30c7617242978d9b0dee1b7452d94ad332634642518d91031211dc52b4a959b4258146c7881b0a56366c37b86dd1986296eb198ce2903758142e185c91036096c0f8481b9b1e08942e289fb1b2e10d402585c30b8e112c205846b0a023464055852f1aaa330c4b0814f1b1a15d607392488157170c2e3844b081611ac2808d190912367435d85c51b3614d422081530dba25146bf817f0112) (ReplayFast.packedGroup 6 0x14dcbc385868ffb5e242cb97870ffa25ac4bf856f318626fa3fed42110f61d4c3fe941712bd1ff6a10887910661984c4589988fdb62343dc898b133e258c4c8978712e615bc369988913311fae3dc8071007e010c03a89b512de276cbc38587130e14ec2b786d30b3216244ec8041008613c4c4485b3138e20a42ef85e1106617f432b98848f731a5c1e8885f2fde5e2439e893113421ee44c58963133219fc27887eb0c820924bec88bf13221b24b6547eb9332165c48084f10cfe00f402086cb2a0e5b2c43c8751117e20cca2086a3129a0b643cf47b98cae198432d97d9137d1ed632d870e8f5b40c418990688f571afc29c47a98706286a3d2d039216e173c84d47a39ec65ef47fd47a18e7a217a3cfc67705311e0e9e890c48eb3117c28741f783ee1e2a3a6c923311a24a236ec6610cd2230a2bac08701c23854c5a41df83be020c3ac81df01061d3436e85748ebb036c34c83cb05a60b34329820d247915d606d801d0b2e15d41068427247a137c22f85108c0716fc42187b127b515d606d83cb003a01042cb97892e1a0b3411e86530492094c16c923d260e0814a8296e50bfa5b04480875d0aea180c45e475da99a25fa36ec74d01b6077c04185971272006436e981c8e9b077c041874d03be020c3acc5972f1226923a6c98b0b3a258a36ed3d902e9180e466859b118115d6a3283850f69139632d92e083bf165cbc481df13511346028804f0d7e0cea0efc1df09a225942cf897689a3014c028804f0b2e15a435f83cb0675077e0298051009a165c34c96e707960b5a054c0e704ca077c3d2879f0fbe1da4bdf800f0151132e11684490be2188a04cc44330f5025e06e8029004e025c04c927b2f5a109220ac171061651fa0fdc4452d2507e615f84d116ba17cc57c41f7806a01145d140cbaace5394b1840c7abce08c40f5830506750306072969a80c31c0438283aa80bf1494360405d84f2507200ac3111f29004e00991cf095a472a009c4b5095e4722008c011002a35a406f8b1c8023005400880df000e170c2e48d7d00ba35d407280eb1a7235bc0469557295a35b40098d6a80bb00546b4801100ba12446f8949480bb00546b480df27921d8202ac1fb000d005602a801501be001c1fc86bb279214da02ac75d002b004406f80070d761af42e185c9082a031c00881f7082a35fc084801501be009438380551b1a038c69e80070dba365c1f380b708d6017403084ca80ab0094b018d9d1afe001c1fc864d0d7a170c2e494ad0c2602d46db8d9106ee0604b2640159afe004401e80df0b8617240658d3d01c6022c6c694ad0c26362402a801500a6206422287590edd01562e480cb0b8a212c0db4015800e365c1f38da100aa017c01d8d8b1c22071c00a874d0fde1ea4b2580c103f11056008800707f2170c2e285c9082a36642728dcd019601440298d3d01c63634a5686131b6e38444de44e5800e004420a8d992dc2043c0fdc3f9158907de0fb81fb1b32105607280eb1a7a36340d489c083f7004406f81f72d6e042c00383f90d765b8451585c51b9a032c036805100a6274c69e8e1101c6180c6c641f78022017402f80df000e0fe42e185c91afe04240fd8415019634f40718d8d295a184c6c48db703ee042c17a82fd054208a46c581350f5a5a720fbc61303ee06e42618624882b1aec00881fb004a1af4b018d9d004235fc00383f90b8614cc20a96052719105606f8011016e11ac922810900ba01840038415050e36340718d3d0dba365c1f384cb87f6553c3f6441588a2037c01e864d110236443099347030236845d883ea83f7004406f80070d761af42e185c9018f366407280eb1a7a36340469557019652b46c5811f1b12004c0638da083ef170c2e285c91a0206dc4258e10819700f42e485c71ae1004606580e709961e843b78819002237646b780e71bc2152400383e701c235046c686430eee25146c08109033e06742ba81f71bc900464e580cb01c2037c0089557269e34f2008c9cb0f42184c265876f1032032c070805d00c2017c06f80070f061e8c6cd8d8b1c22365c1f38549082a13943fe801103f51e8e3d196131aa11e8e11a86430c9a37d417d810b2c3a5e243a247838196038435e8d690f0634e23b7c6bb0ede15923d0c0cb01ce03840748d991a923774aab86bd0f07067419d44cb8196132c0748d9901ce573c6ee44cb81be4f2422880cb01ce038406f8d3d1b1a132c36e86132aae38446d08d971ad2001c1fc86bb0b8617146cf85690a9632e466189c88ec3001c1fc8b788197032c6948d190ec22a3c0cf8d1101ca34ac40c876f888a4ec23b0c0cb1a52346435d85c50b8e1e0c2b18761088e10943b78d1101c6573c68f476f80a634642e485c71022035c06d803100e61dba3c1c6430c961af435b85c50b8e206421593e709c64c1c040876f9882584a065cd150d7610343b08d13020a1dbc2cb85690a96165c00383e7081a34643218575019634440ce81f78e7607dc1714777ac56001a3b7cd311a321dbc0cf8d108edf1d8468a8d1901be03940718d2b1a3e1dbc0e186131a66344c03f816302ca4ec46618d210dee34b45c88d1a8edf038c68f8d190a92573c69647619a321d760ae80df0385031e19d8237007a1aec2e285c70586031c0da968b24ae05842b1457580ba01842ba4759a68e272a36ec4c70c49))) (q (ReplayFast.packedGroup 6 0x223433e83370b122404c6584f70cb600cc01f80432486236c47e86cb31a624ba480c4f70cb600cc0208043110e220c41987510d3e1a8c4a2870f0bfa0b641bd85df2f1623ac16e88c2866f0cdc40848bd8b1613dc8f84337917a00fc021853b0ad622349218337120222243a99571131522f64a6803f008622f419b9243102122f6021803d093e13a4446865b007e2044921890d30e617f445e490d911a21349038901b19225ca45ec043007e01bc446803d00ea127c287845f094a18e42548041244622f44c885ff132a17d492d84c71d1a43ec7b990f31e020614b6f48bd911a1c1c391806f132217fc2e789950bea496c021874523b1223648786cb006623bc345890113624e3c43892072472223449295b3130a1b5c45e4901920200fc020804312b2243c46292230cee26fc3308939121a1b3c36b8ce312af490c4c24939806623bc1dc893c921b1b2c01988ef0d165c4ca08892506f6093450c487f848a21fa480c033008223bc4ac890f127a08fc911839524420b6cb8a89be919b1b0c3658910917b166c392488d8776518a433c641094120b60a283388ffb232cc4688c28f730104021866f0bc11e7e33e86a08e87094c1df97628cc701c4037807300ea1c5c44a81c3072e415a12fc67d2b45077e0208043284d00ce12f87b9007e010c33192430e86261c36b88cd110e20cc01981df136a1ff4465824913b219f432c879f0bfa17fc416479f807a010434f86a109ee0b643cf895c8ffb096c1d841df8e861ee4021825f007e490c4c386d7119a221c4198041138e27642ef85e10cfa17f432b86710d42232c170894080671d0c3dc804304be00fc92189870dae233444187d5110e20f43fe8915111a01cc038806f00ea077c36d803300823fcc4948301117a232c1219947138e0d6c2ef85e10c2a0ecc2fe864113a221bc433979312dd2336039807100de01d40ef87b90e4a19f44ec48bd8f72010c12f803f2486261c36b803d00820924aed978b143227644ae82d90cae19f4392888710661a8c27b89b48ffb24541bd8ff312520df44a047438e86010c12f803f24861ff44ab865b117a23341bd8ff32706092450c867126b624ea466c70b0d9624023a1c7fd04be010c01f924300e601c4037807503be198445e9421276e16241bd853b0a723fcc35f88cd003a01d4213837b0b961ee4391806f007a0104021807327060924aed978f1432188c3a285110c7262dc2d48742919b541410686ef07960cca45ec07300e201bc03a81df0f7221e44388833240e4c9c466890d0cfa6324c7788bd07660924998490d803a5c84039807100de01d40ef87b9130a1b5c394893d07660edc45c8924919b24343dc47fd84be010c01f924300e601c4037807503be1ee43fe88cd264e24364c098c913992336021825f007e490c3fe87b90082221c44188330ea248844868683119a24242ef85fd121e568c47b48cd8cd21b249db900912711ff6334825f00e601c4037807503be1ee4b6095050bfa1ff444388830ea2488448789090cfa1b24b9b93b68ffb1ff45db890f319223f23fec9bf319225fa331c95f0ffa2534331804304be00fc92189728cc7262c3dc86d70cc601cc038806f00ea077c4b08725110e20cc4cc84f70d3e17f42ff88cc92c31ee433e899892bf6234038806f00e601d44c949578082010c4df85e10ce223123c9c0470f252516364938e866f25cc2cd898a857b0af419b4939a4421c2c1c688f492470edcac7490b9212182c4874843938e182c4ec4743a67247fa12fc07300ea097c2e586290e86210c4a8825f133e1b143dc86cf00e201bc01f804300e601d40ef950512ae1804993888510421b7c959856b279a252a466d5051329231e02393d49087262c3dc899f04be01c4037807300ea077c4218998917f22243a992309173094cc8d48438cc619f430584f72ada611a40ec34320f1097e40e87430f721c8c37e806f007a01040218075108633344e1895b311a178439f86570ce2338c288825f1191210e40e87430f721c8c037803d0082010c03a884313562544c4685e10e7e26d4408863f0ce226c428886c30b12230433e92bb28920b6443897c5240e13b4c2389671097165c98348438f721b3c40e87430e4601bc01e8041008601d44c8988d0bc21cfc40886570ce214442c4884312ba22e44ac86c3289219f495d887710e20b6441092072f8a1b7c2d7984690871bf401e80410086210c42589d904bf19f427b8ec921f2474c71b869f08e2097cb9d484b8d9e00fc02186c3287621dc41086df256615ac29b851712e5210e46588c5287619f427b95be903b010402185fd0bbe270c4df86052a0a26ea409c59d31811d0e3dc872310261d0c40e482daa0a274240ec81d133e010491189990c16264240ec99f008201cc03a92230c52440401f8fb310261ee4367882d13b226fc330881d121d20b60209101007e3ecc40989a10f721b3c32d957711ee207636183130622303a409c071007e010c03a881290370d0cad4481180e200fc02180751021204e2c988118a76560c29c47b98f7226923fec06f007a010c03a85930ce6127c3acc75909491fb62df93708fd7099c86d47b9afde1ee44cf896313161fb43f588110a2e00fc02180710f7201d42c3853b0b121b0c02087fd0bbe17842fe86570e12641c4cc48118f7201c401f804300ea) (q (ReplayFast.packedGroup 6 0x38346b08db3064a0c446f9488f8ca6128243fc2dd2e4d204636598548e9b5c3c301470787860eaa258c311205d0a9615289172e1e243c01988cf11ee0b7c037807305f61a041c889150cb61bec1528917007e005c00e804300ea037447d89070a1e13c4bed8f0f22ba376c4278749248623f4211859922a245642588733241e0abc89e46c587565e2a238c3c327250e461c8870711ed0e46238806f00ea1d34362871d0ce6144401980730cea0bdc383988d0082234c49d893d116e24ac0ed82dd072111c6037874d006601cc362871d0cea0bdc47389b108e22302383c03300de01cc17d80330e0e6584362874d007a01043fed13b1d4609a486f47078e9a00f40208295118a1d3401e8041052a00cc45886c5007e0b7c89d8f8312323a8a362c74d0c066234383803300e201bc01e804100e601d439e862905f60d5414a86c5102223243fe88b1116623141a182df0c1644a2408d88d0c061cf43a6803d008200cc037807305f60a5436299611022270cb55891090231d3403986030e7a01d4c468629006601bc17d803d00820a543629961102201c41aa8d0b1215204601e804121ba3a8413491388d8b01cc03a86290066234c49d88f7116e24fc49e860b0d891d363a687191122180c44783a71e3600cc037803d008201cc324887e8e9b1d3440848958e3619d41d348918e9a2402447c74d120201cc038874d06aa180c019801b28de0c0c1e1868f2b611d363a686030e7a6234039807507924cec39b86230c72190c378871b0f731484913474d8c061cf4019806f007a010403983cf0e991ec616f90668e9b1cdc17d86390c92387a393c6cd28a5005600a917306263e22362c03300de0104039825b05ba076c17b90dc8cc71c5c8394603854a2692009c0131e623ccc2558f2e88e36234037803d0082010c03a82dd1356241c0ed8e8721ae4d94288895108ea43621c8c4f721b10a96498803300de01cc17d88e10d160ee430182df054a09141c8978b06f611ba1c8c8e1054a091430182df07721a2c1c888b306fa11bea6e83de87232384152824506ae180c16f87b9311a1a2c32f837f2c6e567c3d8884d08b25d2cbed846f09d20e443938954872300f4021867309410a96470860305be0ee4019806f00e60bec3dc868b054a00f402083910cea5e2c965829906f61d3411e8649125e19645f382b326390e461c888e10c060b7c1dc803300de01cc17d87b90d160a943fe88b3116a11c433188db115a223a331c659007e010402190d51ef644bc18885cf2a0511c61c9888e872301bc039807100ea11c41cb8391112911c6301865f11c208fc16f803300de01cc17d87b90d161bf401e804100861b1486a913b1d2a44bc6e9889103b6173cb9e845908e223e4339866309492246019806f00e60bec470860305be1b141dc912d054a0f043a646c591c2180c16f83b9006601bc03982fb0f726234152803f007a2244362874d11862292448c8e10c060b7c1dc803300de01cc17d87b9007e00f447a8891118722b47c18ea332d205dc1b2900c915b01c4037803f007a1c5c0e191b306ca2d4a362c60311c20b7c1dc97290f6e4c72301c03300de01cc17d87b9311a238434586fd007a010402189bf0d8a2494965890f118a0e4411f8665273a076ccb099031d0e435c86a86030e2e1c542388459094a2562362c6c511c200fc021890f06fa243436b89568d8b267c46188ad11861b144cf803300de01cc17d87b911c2010496588c510ea243a461c6c5133e00cc037807305f61ee4c4688e1054a0104ac489390e9a4b2c4618875121124e636288e1133e56243dc988d2fba2422362c99f0d9e24e44438833006601bc03982fb0f726234470868b008224f449d86590c161a8416e88b72f164b2c47b86c506f6243249cc8e1302624c2497c65907721a2c99192b725bd24660c1888e915b1b3c4708925121e24341c388ac8f731ee4019806f008201cc49782fb1232437a497c2a513b224bc47047b9854a276447087b9125f0b7c4a047b992320a944ec88e1006601bc01f8041008601cc4a082fb07723e0c48a87b906260c4446583db03be1f9c4e388330cb2640c3cf492782ee40323dcc919054a2764470868b0dfa00cc037803d008601cc12d823f0cbe076c17b89c7229e3a8c6f489270f72213c4ae8471241d249e02080432fb2177c32b9734923b11dc8a4491b86260c4475249198e461d12486c30129b11c9e470823f0d1623e448d93db07761c9c3d849018e2e2042362c8e1054a249c48c874d11ea1b3c3628343317e1b8246dc88f00e201bc01f803d03864eaca274015861a0052466c04100865e7a44dc6770cb600f40208043052a5e3c16c84a50942162427496c930a92236019806f007a01040398677049a21fe17d8298866f0eec43f42a5911a00cc01f8043054a0cdc4389207113623544a898cb1296490c4ad855d07764f6448d489b93162334364888d0cb6238444d88db123a0e3c99448e18066238246dc33710e2481c44698cb27b225ca466c0412446264219bc2a5066e1624446804130aa508436588f924462422152c98b11b60a9443c88cd271d0a960378075111a11ac288803d131613dc383872311b61cfc764804323a611c402090f91c6e19f419b85891202196c37e8033106620fc34f86a30bfa173c2ef89c311d60a942ae48db9316) (ReplayFast.packedGroup 6 0x3e02883e080131974b66400588ea00243b480a7000a003c01e48cb829204142a5888d2c0d01062d78040873f0e8c1cf8a1c912322441d1839b07422ac2464c7510faa0c04aba862f06b50c7633884092446075c0f3831d313e004c204851b05f24b3405884a491670c141e78251040e22cc16b48c58e8a432a02fd0a700bd230e2c788aa9183145c2bd8534917718e431f84e0916f39fc8598475213d136e029804f0af615920e3c5b12169032e0e380ca89a7136c2698654916b05e4b1448b3af1206c419d48b180264a2498448ad894a128c22580f30a1d2296133817d29a5226e009967691235294a5389e0911b1dd43f880c5001e10423adc03501d21d6a421d6952c0614ea406c35106651d5e03d80790c4d1d36369867f081e1814388c5e7101a12da384c33928b60cd236ec0db0d320f149fb4141828215a2362c4512a6d1a3621b843f2399199601b80351cc1180e32c86d30ade621a2f2c6d30ade56ea2eec67f1066203c27694148bab116c33f84b68a1703ac02d4501855a0aac88943619e223c241548f2884db197c11f82dd04d909c61c282430602076c366866510f221dc43893910f6e1f1c91c921504da63e413885d5063a0d8421d822102ee053c28044b9841a5c34b8e4391805200b40ba4315a12e0f5c83c42f788720fea152c677049e02c414c42a3812a05d209bc14d026d077e12a80d9013d01d627b84ed17b101ce33a8071852a0a6c0e581ee80df004c0419347046e1bca021c01301fe2db49a386f2808305442a38573270a215201ec03b08ea10dca0040338c72192414e401da0b23bb4158904480270e44019801d00ea0a943a68603002600f42fe804111e627644ae8941119a010c4e38843119617fc3ab89db13a224a4bf2915f0845010600980410e9a25244ac892b0066235432d82a52a0e21e441997db09e22542020c03d0bfa00cc3a682a5119a010c36e8041118a22c445b88bb2a0e21e441998e71181010615286cb00661d3402088ef11b2234c33f96cb09e2239a020c2a5007a17f4466804100de5c5c49d406f807a17f446682a500821a04365874d2d965c5c4b584f113550106021803d0bfa2334019806f00e60bec1528391008224f44df996107625aaa01ec013054a010401e807112b224f402188c5273a488c4df4071807a004c15283910d0201c44a0892b0d96196c02188b7073e0b7495c4071807a004c1528391008200fc4ae804311964e7491189c6808700cc037807305f60e4444686c4807f341ca83403d8066004c3a682a5072223cc47788d911aa234c365867f2b8622c444683ab1135006e78991450562441a00bcf45238e0ac489040138e9a004c496874d0066004c46c896d0d020e444b78667054a541c16f887910661a8c27b896680270a8c01988ef0cfe0a941c888f30d9613b400988b12d96234a009c033054623bc276867f072223cc333845b00de01d43a6846b0a16180c152801b008201cc0098597007e00f443c880f106612dc34f840d0bfa005cbf2820f11da1794867403f8c060a9401f8041008601cc03a90f11f3e0c448bc82f7062a01c499d81df0c4501c603880732a890c563018043054a0104878803f1f3e0c448bc80070e061d3400e807523a20c54bf2979108460c8492e43158066006c00e804300e601d4107842511da445c2f291c885ef010c39991d2855f0c94bc840138c066384009403d8cce1b2c385870908f2224200bc0330082010c2fe85cf0bb9004e01982a311de13b433f839111e6199c15286cb00de01d43a6846b0a16005c06e803f007a006c00e8041008601cc107842511da004c1578315096a3b1c7d390f7223a11e417b431580660a8c47784ed0cfe0e444798667054a1b2c03780750e9a11ac285801701ba00fc0208eff1db212e478382f786261c442f295be855f0e4401988f30cce1b2c01f803d00823b0c7d090f508f20c4c38888791066077c34f85cf11d50a8e15188ad00de00cc03988a505ee01d43a6846b0a16005c06e82a5007a0c5416e82af04ca22cc72e43158cd608fc037803300e6229417b868d08b601d43a6846b0a160a941c8803f0082377c7bf90d91bb60c54189920f2f02213c43c86a30e162762151c8a50722231415188ca915b13b445648b3807e00f40208e691d163a6c18882ad05563a4a456c4eb136122964528998855f0e444ec8667054a1b2c37d868d00de01d43a6846b0a16180c00b803301ba00f402080431b6643c477f8e8b08f24e2443c88712f6e61241578925079243ba452c06f00ea1d34235850b0c06005c01980dd008213b415188a51b6636d477f88ad079e43ba456c65d055a0abc9879831109922964528391006601bc01f807305f6250416f8f7e914b0a941c8803300de01cc18888a505f6250416f9124914b22941c8803300e201bc03982fb12820d5416f81df22ba271c37585cf22b522961c8803300de010c03982fb12820b7c8a442a389da197403780750e9a11ac28582a5007e010402186fb0d960a8c3858709112211e487883131f3d224601f803d008239a41898e8a897300f40218f3108f23972151c4ed0cba1a3422d806f00ea1d34235850b0c06005c01980dd054a006c039887910e2203c41986a30d3e17f444884b91a8e1034c1897e50546083c783489189da197401f8041055a0a9c15598311b8e)))) (q (q (ReplayFast.packedGroup 6 0x44a26b8c217044a08848834d6f834e15821a4c1492c4e58941a44d6da88a00c26b5d12722fe1a748c44c4d99c613dc2788c4c9ac31a4438297b51295354655e8a0713c20dfc5044d4d82f205f47304d45a73e3d5a005c2ab001502a67768ee91df63bac0548ef4919710c425588ca9a7363540524d05896a341269bcd371a723b342398ec09a7311d423b91d6818f1cf4063871b0c72351a69bd1d31d9211e48f840c79a6e058c69c873d0e0235149468d470c72192432386430d1e605406381c315e601ec03380ef0de2027c2bd852108521b046a4c3f712c5351e39a81a10e6d35161fc80071a6e058c69c873d0e0214ac378844f2a924f140e183cf00ce03d499d873727da192432384051a83027c4b14d3f9e2a12b48a94d3ba3ca12bc2558f369a731cf40ca952a9a6f1cf437a83cf0e724cec39b86972792066c58dc0790e112bbe8ae8ec91e7a46e4cab8aee8ffb1ff448ccb1b1231249e4938ea2818f1764377934f01de019cc0a85c30bc2261ca8683cf1e3606540cd86490c8e031c04f81e705f214da696c6950b4263d2694c4010061349642898849a43187c22492872ea1347649595549a2f431c0c48e849a2b431c0bd8f68917f22fc4094a9585ce2a5247ac97f11e911ee32e8833100a11ecc41869e9a2724ac9584d118492170c33886549a171a4ca2a4d078a2e15e429b4981809a2602682c0e1119532f6bc48746993b09f464dc1cb03d504b621e812c99331afc2994c978c96190c2704c7b812a026c169476d81f2112cb3f445388a6143a209c42f07ce12b4b2384130fde1db263cc2bf15f11ad637d86b490770ed41be883a98db1a64c5b4c37a13611e473e4c0f8c761c6a5f0c72317b32f645704835847e13dc41a4bd995d2166c56f4bd5836e06ec06d85a895b713dc56d4bd381e2020a5e7d91102e92ef67358ea906223a325dccbb91d9639ac0bd8e7097732ee481381851e992ee60bb817f1f552ede2bd851711464f749a285650b462e2a5d9c04f00a20ce25d8d5d1038206ec0778082975f01441168082962307340f84925924a2c425d1c1831ec92e465c9859b17191faeaeb87eb04c609a474f47eb8fd63a325bcce7920f6060c7ac4b29968a13b45944b718b52067c45d4a6589ee13ac5324a5f950a293c2768a5e95b713b456d4b6d84d22d362e78ae2941b13c45064b2580ea2f545f9407580ea2f4c2788bce963b4034812869d20592c4687382651d5d2bbe156857495cb4ffc33687010dea148429586c12e8207342f04ad1a12a173c8454ac5a0d640d41888f58955b389c9bc8cd0953713dca504a959066203c278988505ca12ec25b843527652986180837d06b521ce2db88730e1d296e360853307f2001a2a0c6d3253a2084a2e85e70a821b7a515c30b02e20dca50dcf93062243a250cc6730cea28643fa91a30e26467250cceb70e263ac2358c67d04860b841db837f2c6e26fc358884d2f0927ee1cc824329ad27e699d997d0de5276e03f942a93b319ac95549d7a47a0f2c32989d5925a081cb8647ed86021fb24e8c59b199d271e10689c6939f0edc956921b29051a0e341867d1699273611a82310529251e0838946919300d40739316908b1704207884487130e2446449a58cfe13c44d24577821205ba061c0c305c20b7458840c3980a0b6c592400d8b861b02005c2152a5e1dcc061800b001a15da4e3c6910bf6107406d83cb05ae09541288963006204fcbcd49c3877652324e0c6150de526fe121867d05c26094ba549bb8e7a5432355c6ab325526d62ca8e2e936364444b149aba45259ca05cd655017120ee1ef883b10b526962d997e10d3d268632d82df25ee1c3a4cfc2dd2ea900ae098802b03d5266617c83f6932b196ca4c98ca93171b2c4c54993806a00e4170826a932321bc96292be931700e401b83893079261e0af93dc8b7b04249b787850b7a26b2115c893199d004e009822a930b004c96a42ed80260bb24c0c013269125fe0098df692e7004c6d3496f80262ab24b6c013324925ae009969892cf004ccae49658026615a4b1c01329bd258600997cc92bf004cbb7495d80264c4a4adc013268d256600996ba92af004cb0f495580263cfa4a8c013283d253600989f89297004ca484949802652e24a2c01327c525060099218927f004c9f2493d80264f821fac01307e924ee00993629273004c9b3484980262122498c013267924b600992e29257004c96642f980260be2494c01324c100c600980308107004c041491d925224748ab84752299247623c891c92533a7474d84731d31249613382631d15246675b826521d9245e1b283aa8833004c20c491585aa5902488d7c33255243e34b868f041d242e42f992c9213004c2289336920f052c09a44ff895e16b427f92112ce524061dc8eb891fb11ac8f54041887a010247dc58f320107e6aab81f891f300e4c8448f78b4663fa46ac65911a9175627685d491eb1c14a1240c1808a0302479c453247523be323992691db1724ca848eb8d963a9a473c45f26c122ce34b88b2916b041c45a45cd885e17320efc46703bd22e61cc9638877f0efc45c421384265a7228ec51d309d238607098b489b7145c26d48db87165e3246cc64730a5174e36385d291ab19ec99148d38dfa61c2467c6c72fad233632f95a48ed35e8c83043e18d9e5cb201ec03b2cbd) (q (ReplayFast.packedGroup 6 0x1a7485090ad08e600f25c4d05b20ca418c77684b1096a2e22373c67709451b96aca932f27291a9e37286a70dcd2eae34e8b5297132eac5c45027a142431474190c91df63d9c85b8473030a652a812c1851ce540260c28e829b0336043bd4fdf860a22c27cad06307ae424a1f7d6d107de3e527dbd91f00613c9619a896308021eaa75acfb70d3a3c9487591931d6a0ab413285749f9b24b42704fc396e601d47e18d019a023eea7e1d38306fa0e145674fbba1aa448c1888f7a9f730f0c4364aa385c20b7c5514fb79f96356c7bd4b5796ae13c45ad4fab85225a7a7d0cf7f1ab63f327cfc709067208a411382949a0b18fcbd944359f1e46648d08fd7233e3c7475784351a093e662348f958a3214e27c9d0e72342173c8cb4b6596ca13c45b44c358cb6196461a45d18d9a1744c2c882e975b5e241e7870897572eb43058baa9a031a746804f89989a333241dc2df10753dc60ad93bb028a161a4ccc99900613cbe3e9906e970b5f8435140c38dd25a2201cc03b007240da00dc2a7059a3854589801b018637224a3ce93054e3a345c2869d1e5e0f5c4a34b85a0ca12c45c24f4f82b65a242c38081089a3ba4b4383cf1e9b07341994f058dd23d3267fd543009e1cecb87833312c6191c35f92d319fd0a9e85b906f211a41741eb8c3284bb097415385748f5b1eb47a78f55061a3d5a686cd0d1e0a3e3c18890e69e8b3d147af4cc1829e3302258cf5309624152686cf05061e0c347b84b8599de13c45c2860b1711340600a90ea8fbb1f746868d009e8b41bc18890388197032c7af460f8c1e41bc81c8f45029e0c44be84f8783c62dcc6cc4ef98d9664aa721d04d1cfa42347218ef89e0b43847c3831322d901260258049008a3c127b9c2811ebb503c3604f5b85020bd27a6c4552629399e9fa84551db100de01b803b006a399a74ed68729e23a727a3c3f9000e1c0c140822f1caf503ca7e40a98152395a620c3210d8219346204f45a0de087481c4de9809637a279fc55505aa496a306c60d1e8e052c7aa4b7396ee13c45b94c3b88aa18a4b6e807d1e5130ce61d960d18653cdea8997569e67188479946078c3e181a74dd06d20d241dc8188b6d1ce91dae21398de8c0f3aa4303912909eb3aa474d40ad8b8a187cb194005815a3d6c7a38e611eaa10dc00240ad8c1a04a43c0876b1e6e10dc27a80ad1cf53cde3c98cc100923eda713ce2701d6039c73e4e63806e00e401a8e629e670b54995858681872c7c16f80c29b5311443ac4c3d9b6e30f45714d1f800e0a5468f8dd51bce2db46d44f318bc218e439d4f2fa12a1a748464bfb89e213dc5fd4f29888e4cfa620c2d318811a36218868c9d4f17642ef8ea711753c4e2d392709e233e646ad8fde9e1f187c738860720ed3c2e1e781be9877182c61d4f0981da02346ec4f0781da023406e83d12e0d3bfe7dc869d1f853bd6830869d21893ba6af395ed25093b867dc8d5b1ea5032e826906f1ff2032c81c4edf8d3a55ec7464ed98c4e187c11997de9dab417483783d920fd3b4e34a84e31d87137c23284269d273a4c7af4e1780d6258a563cac71c2d3b06b3c9543250e15a275cc3f9000e0a34149827f0bb6598432a4947a082251c7ff4ac781d62b1a754c2230436088410a90e29d4f5a1c01781c929ed3a6e10a8e9a9d432c440f88e9d8b921b0210ac2112bde085274dc21d044a437274cc26315c53a4e7a9869d1ecd3a3682a869d20ed3a2e1f884229d0f0f3419c49218072173c21d89209cf308a44874e71843a08948204e6b998608bcc1496869cbb011c72e4ad195a240d2734c0510452020a3d6c7ad061e0c448194d6f9ade1592307c60f1eb60f9c7ae4e5d808a3b7a727c0e91d09385670a8cef99de3332721c2b10ae933fe21483f68c1f3d7c7308f5b1da6021c21b953c8c1b053c0a48fba814b096c052400582960012303c60f0c1a181c67f4d399dfa3a140438d3897a701345e94e4180a2020a71fc6e90e9138f63af8744989331248fb843523c1312621f843123cd13e63bd878126de1dacb3984ed2d4113ce27e84f909e63122713ce7301d24172712ceed01c239ca711ce2301d2039472b4e239cfa038477c4e21844a10d46604e1b809a03b40414e17a98e53047874cef8c0a33ba70acc4d0c16312a707c65b0d864ae2552d96705c20b7c5524d399d0a3da469c8fc4889f113c1f680990c2a10923acc7590a21383631e864f094537e69db86c92995303634997b4965330ac4d28c0c964713b46044b13963e2ca45914ac781c63be2061c0c3158e13b456440c385ba030c2768b129bef014c22180829be713d427d8bfe9be309945714de9808a3b825a6c2651699378607180e71cad377e37687489b932a9c6e44ddd83aa0be26edd40b08460fcc29c4dd9af1203726e9c04d01ba5e9c17c4dcd9f66369c7f84dc9959a0b7458b4dc785520ab476a4dc581f214426dac3ed006136ce2c78a7e9b63166c53f4b9197222e7a6d3c5870a7a2154a4994f49b27111c2ac815b0b0d362e35c83349b031e14b1340c181821e2a6bed69b32d535ee02380eb27a935e6327863d0e02165429594369aeb1c0438187448f5335fc6c78d550c9a36441bb830f02f228245038d5102161ea26b8c63b0c9612823bcc4ad2d2e1de42e642198092011477542159ae208641118215221508666b891030432) (ReplayFast.packedGroup 6 0x15ac7cc81ff0522015439787030f4a1cbc38194ff21b602c433b80b3256254846c9909ea1b759bc20597f12f3a0e423d2c27d2ef61e92148c2a700aa1c0c0ff94fd0ad61bb439e828b0826165c3998b951f321ba42c1872f0b0a013c0d38305065e0a4411d808301663c1c5d5902c9e0f5704458cd0d16cd0a4602a829104fa22c43d241ff8ad60a9c376873d0516104c2cb8733172a3e6437485830e5e16143d585390a32146c86d94231dea612cbf88f131c36023478381ff0061436e0d3837306664a14a7f90d7175640b47dbc0b101665ab25d5cbab1f6d435eae08d0d18322e745aa8a09071e3e4a7cccc3b1d061b9c81695c1146628ec51a8a45147a162c36498c2972b0a2c15385850dd21c0c5ca82a700aa3e64291905b8e7a409e91383aa9f330a9c20987330e7a1bb43d58cff990a069c3074413854e16142c18703082614bc7468cff27923d164e293dc9d1b141ca988677094a192c9ee4e158b0a4f726eed095207133fe153858508260a2c3748703172b58cc9ee4ad1aa26141ca9880718cee01c23d2c055052209f432a96552cc23e62209c3cf08251e0e8168b530d3a3852209c28b0e76104c67a950b054e1cec145841319ea3c24b6d80550dda610c3248703022e416cb8497388827104c153873d0dda0eac942847088271cec324863905160a64a8582a700aa1cf41d59227054e1cec31c864905160a6478486970dd2160c39e85850dda1afc28c851b0a460de40479759037e00c467f8201010603e40598413205a27f482e82df1e8a2d9a209c41318ca2dcc7468ad10f0612c41eb822b0b1e305a209cf450f4a2e52145c2a70dd21c0c14585250a5e104c1178e9c88270a9cae784130e661cbc14585850b06377407b8279001e020c17790d7131242826eec2a70e7a104c399828b1bba4364153828b1e5b161486b4c0389ee300a6eec5850e064f7435e8469a496183a145c4130e5e1ccc15385830fa2573c39e85850dda1c0c02a8f2d051608bc13a970108d225f6a7894fc88d314e424f851908d2009c0f7428b8e5e1ccc3e88703204e015407b827905165954734800f0caa25f424287ab1bba14e2813cc3b204d3cb602a85830fa20a2413b82870caa003c79694fd2cc23e7e49883aa9e5b1eac29c849f0a325b44307d6f10755104eae782a70b0a1bb42c186e904b6183c7cf852f21b6228c3e88703045e40e4b808bd31e5a171c2118412a1b71f4486d80f721ae192ca99906ca1b7435c86cc63b0c9a0a7286bc70327b9435673e817d1ff13e7e1e78f9ea19f53c49c65027af1e1b9c8168d0d141d3e7e153873b0dd2160c6ed97e50c1e161437690271f3e03dc73483389f3f1a5c7cf50278e761924ae786ed204e00cc78481bd011e4132813c22f29e24a14199460f854e161437687030c1e228c4e593dc8c1f0f3c3074e8b823a0d94c22460f854e1ba414482771d160a1c140825b0c1d32167dc83aa8c1f1cec34b95092a4a015482295cf0e7a1bb437486db312a5d641d5922725824bd429182f9034607148138c85205a183a642d893190a17fc6328f45172932166528c850b323322153c2a72afe1d22856c5c32071428609888a3004a427e06e97f0991f4d3c5d64c659896323c62584ed18c9425631d864d0535422e24f8c3b0df240b485b5077ab721d22836d6ad016d416e39881bca09b0454b8481749f6f421c7b3818721893a0e31f94389ba70064976817499eb18e4c164c6985f23eda61dcc3b18d239840c48f6298fb30ec63493bf18fa3d8a634c1872efe39fa61dce772efe3d5a4a3d0871ece060c74146e58c16181463442a78e060a9c0b081310226181e0858748854f1b9416a872f0e661c0c02a8cf5050e0a4c13f828d2caa195405b92232ef630ec7458dd30a724f2428d984b12560a9cbf888b31e250a9e16a99751ee2181c4a38b531df61a741534efb9d263ffc0bd90c49ba733d414986e500aa1cbc6e987489d1750247454dd3b15a364a67ac0550dca0b54cba872f0e061d24c568675279233d46c98efb281263ec6ed97e5280e374c82694ef20b53bee372872f00aa1d24c5686751b2633d416a93c90e0654ec77d93f525524e0413d8655311e5fc277dc6e50e5e01543a498ad0cea364c67a82d5279265d43818dd3209a1134a7e858700fa53c477d97f0a09b19d402a872f0e06127c29c85192fe2413477dc6751a0a0a64a2a824f01b9374e3728749315a19d467a8281206e1cbc02a8d9305aa4f2439997f1057e03546e998af0671374e3d58dd30a71364e38197ec99eb0b549e4867532ea1ccc12d815b1b26069c06185871ee206c4bf28081089a3d3c3d5849f1cce0ccc93a8299206e0a8467a8e151df540b652f8a6509e2292277dce830aea3bea70acf671d0605dc7ff4cf59c2a40b437cccf50df140b68168f5ea0b719c42f0829929fa10141278962a09b09ecbcb8654a08b111c214428f84f60a3a820d4fd093d40b67fc81771cf91b963728749315a0f3c16a93c9205a40ba81cc16127b940dea4096fb0b0d1b961e786e505aa4f247875035862223e2372c15b0b0e3dc4bc48f4f2df61b92817cf09037940b60478175022a3c3ebc4980a9a7b1b9c1c8840a8827001c7088d3d1b32365c2098d189deb023cb2b4eb984fe5dec75c4e8b8e065e44bf28e8b24f52e267878e93054e3a3477a814f1712))) (q (ReplayFast.packedGroup 6 0x160ff800f1f32003c303800503fe003c16a80b70126093c00c8d490a56148438185950e26195434b868f206e1c3c7338e9d052d00660ff8489001f07fc2968521000a58442c186ed0b0a003c00c82bf011e385c2358677090e02cc9e4827d0b8e171432180070ed638742118dd30c1a0044108803d1b2d09f6381827d0c921a5c3988695209a602a1a7c6091a9d0afe00c82bf0e625652172c3a107260e1c5e542bf83fe001439e80190b2a02cc9e4823bac7a40ba0acc0791d390066007873d0b0a1bb42c186e9000a07fc295852d0e061ccc397823b034e0654047860d0b2a11ac33b8487016609f435e8007151e583c0ac95f50022508c0ba8019042200f498b8d5f2cb635ca13ed2672fd908ee00786ed03fe14b40028e1701664f2411d82798d7a1ea211dc1ff000a385c05993c9090e1ccc39785210e065564360952104fa09e478985850dda160c37497f13096020c197823a801f1cf438381ff000a1484376873d001e1cec321905a801f09fc38187330e5e003c35e8cfe84eb0eac019c1a71f71003eaac8e18800b07fc2908703001e17143479251006609d4aa1800506da1d24139c7132fd900160ff80331f320d3c0ff852d001e5024019951f1a8a09d42c3815b02ce352429092510a5624543a48713147200149159480800b63ec12d8e83052a389c14d8ed5039a093c816968731be09cc20e803102063b84172800484eb0d3c0ff800f281200cc2c381672a3e1a3c2e287030e6635346ef8275122a0afc08e85950e26364cb2e8a392bbe35848168ad0857f00cc0ff800f1a9a0afc13ac7332812161c0b3852124a21a3c2e2852b0e0619dc80582750942509c79f9406a01719dc34798fb0b8a1c0c3298fde857f35340ff800f281200cc2c3815b2a3e1a3c2ca948128aa49a42fd82bf2fe1377e0ff80331bbe3e662c987489bbf07fc1a7852d001e5024019951f1a8a171434785950e265e746c94d4d8e660d3c0ff800f281200cc2c381672a3e1a3c2e2852d1d061d24389859324ce364c48a8d45147257042d3902c9a8b35146a697eb1e950d3e0ff8489006707fc290800f281214ac38186e90b0a5e44019834f1cd239acbc78ddf0cee57521a7c03303fe148400792510dd25e440e8852b2bda1a3caf08294806707fc00785c50a42416a007c03303fe1d240078d49069e14ac38795ed00e65e2481b40339f320d3c0ff852b0e1e003c29087031cd600ccaca4f9983fe14ac38795ed001e148474182951c2e19dc25087031d3a5c3ca894e179bbe07fa1a7c34f0e1f1ba4a9d434f8e1e1cbc00781ff0a5614847cc86770e060d3c73586c12f1e576c25095212baa093c00182fb07ee385a7ccc70f001e07fc397852b0a421c0c735978f1bbe1d24a2a90369bbf1cf42ca470f801e07fc29585210e060a5478295ed0e1e3a746a4c0812a711c3e39e870303fe148400790950d820a542958f052bda07347418e8f0e1e19dc25094d50006093c6a4470f8b2a07fa007c1ff0a561c5c007870f0e92160c70c87070e7658f43e884a68e1f3e646ef81fe8b771f74677865b0b761c3a6efc6770e2e14ac71f8ddf0756093414c8ee908e13bfe39d963d2a26129a4a0c60d1dfe011cc58400f83fe1c5c00785830e91003e397873303fe1c5c29587031282165422f8677094214148058277001e256c3a486550b0a1af47348332a01725040ff87170b2a14ac399872f0cee38fc6ef83ab049a4b6414c86bd1dd20cca4a0c72f03fe1c5c80595130a0e1f442408940998349ac6c78cc11aa925061d589412561402e397873303fe1c5c29585210e063e6433b84a10ca6192c360900b001e3e7a805c5210c961b0423186530cee14ac14c8f051dd20734af682cf2d0e3a3c03c89131256037408b811d036d3e6670c81fe8ed7171c325876a9eff19c4ba84f478e06171481c4f45846e2f4a73fce7f02fa3fea73ece7d030a42ca0ffd70f03fd31a602a95ed03ce31a41d5830b29f93cb66ce8d91030235fa280c50106c13bae0b393bb0b0d3a367aa8e75030a41ca5caca8f192d0a9e22f973085170aa41568eea83ff0a9c37486ed03fe57b4aa8940b03d25f941458e8d0e661cbc5ca93c9033603bca2b87089d1b0a2c15386e903fe57b42e18523172a4f2407a905b19ea5652721c38707422f2a6eecf7f02f2402a5cac28b054e1ba40ff95ed270255440f485c30e0653f420285230a5e16142c18b951b82020c0578962972b1ba49c085070e7a1bb42b58b95187640b476a8412972b170c82d428b854e1ba40ff93810a0e57b429795510e7a1bb42b595cf1e8e5c0461d902d08260a2c3998ad1a0de42341e9907e85170f3c1454413947628dc51a8a45141228cc2c585990d96630a145c2a70dd207fc9c095ed0a5e573caa897011e8e30ec816858303d216145e9850703ce096c39d890f1c8507fe15385850dda160c37487030516104c399872f03fe4f240cd807901de3d14a2b8ddb0f4b5f94384451b85be0ed41c0912c83ff104c397873305160a9c39e85850dda160c38181ff0a3614bc746451b8a0e160c02a8ad10a3611fc95883aa8a37141c33b850f00ce54c43d58539094a146c682892b03920cca148d061204a3d4a0ffc28b054e1c0c5ca81ff0a5e3774796863b0c9612746e0966f1312228cbf841ff972a104c399859705160a9c39e86ed0b06) (q (ReplayFast.packedGroup 6 0x3c2c08a81a502ea009c10780a9093228e2054c2f516f21eb40548b9d16060ab444890568caf5e2417a870300aa30ec08e8a3902ea009c0f684999aa21eb45519056891700540be848b0a56129caca448baa4a565223fc015000a1cf41d8974c8827064cb6c98bd0e7509d6295952480b3005400280592c8a542c0e9c3cf037901660be8015079e1cecaa190450c86191c32485850e060164290852b0d823bfc1fb84a732ea26040338d4080b3190c32386490c72236425288ad00ce10046a094fc80672d4c34e8efa802b05f439e86ed0b06001438187330e5e00540d3827500665adc03c806700b2074c24d857f1b25074e77a80550a7212646c94059811e577c17c805912e655641b786c080b301546ed811d04f100ce374800502fa1bb439e87330e5e005413a819527021b6c01980591e6e4c9456883751a1a2dbc5b58c3b112214ac7c940598db6160c13a8033032a069c9c0870303a60c4c02c852b21ae123c6c98373b32a078c5b340598e064e04189819500aa376c61d811d1b265f94151805906ea544c384431383e23a84013965683a70654aef81f103a601546ed8c3b023a0dd4cba806702e609e64958d291331074e29081d3293a0dc20e9c6bd06de074c24797fa83a72b444584033832a069c9c08033264a3ee40e987ad0f05074e0199381264a06ac0ca81a7187614ac1c896710d1a398c2748e230c1a0afc74d87ad1ce2586a019c4e9032a069c9c08703006609e424f85211d42003c0e942798a56148c61d883683a7398c2748e270f5a2d94189843f12823a4a048c05520810056397873302fa1cf42c286ed0b061ba400283b1002a09e40e996450122160ca9893811e0e49e4588880d03e5074e13c8015000a1ba4376873d0e660ec40be93811a8a074c79b932506e9074e0e9852104f21c0c00286e90dda1cf41d8817d27023514750837286eb2b446868a0883a709e400286e90dda1cf41d88d4502fa4e040e9849f2a2607cc1b9c7ad141d074e374805504f21c0c00286ed0e7a0ec400a817d2702148ca7e84010e66612c1798d450e5e00143818ea11aa23c1ccba847f091603cc32a97f103a6045c01880cf141e2a947dd42f3abbe28ac6b64279802a05f438180050dd21bb439e873307621cbc2cb93810b064f2407796d92b9e066c03c806701ea104c2c485210a5624fc1b987a51d42343419c81d12d1a24ac250865704f22a8c8988ddd1f4109e65588b6916de2194439401582fa1cbc399873d0b0a1bb42c186e9000a0054c2582f32c8a5fc413c8091abca34bc17a8091314d09e61d893810b06219c290852b04f2126c24387032ab2045c360965503a60cbc1ba899890cf1c0c5d594870f0620dc35f83332bce1eb2179c73302fa0054c2584e9000a1ba4376873d0762351450685210a560dcc49282f50e6613a4c258d450e5e1c0c735878303c61b04179811703620cbcb9982d71256219a1bad79108510dce1ba8372941b005438180050dda1cf439983b11a8a13a40be872f00aa127caa5852329fa5f0449282f505e606c419782d685e70bd4bf882f31d0d2496374817d27021bb40028703106f3a846a88d010f072834508401589d205f438180050dd21bb439e873307621cbc9e480ef2b9e066c03c806701ea1e0c290852b127e503c1ba87a5002a354475a4015802a2d945ab851b16051e9607782d300b2194ca1b4015957a3db47dd869d00290dd6498886706e91e0e9e480f500f205f40cd95cf01de13a437486ed0e661cbc2c18413aa96376c16987a482fb1614002817d0176009409884128b23228c0dc4413879e104c002817d292a5914b9f81bc88271ba4002817d017600a4b3897e50122009c05e80792ee65254b9f873d0dda1ccc39797c10762033c107850726d2503c7e1905d1a1a3b54c408b0282fb104c0be83cf0e061cec321903882fb104c2c2924b000a1bb439e84130a5a1ccc2c8850702fa20dc5688a390a5a1c0c3c14837882614b400286ed0e7a1ccc2c8817d0e0640b43c1cf2d207105f639985070e7a1bb437487032b9e1e0c0be8a39106e243e6308a72906f46d48ce83d322f905f61159021233a05f47624783a05a08ac41b90388b231c0c1d690390c9a09d4be044138e7a1bb40028925082616440c985950a0e30ec3c145918e7a16542c88413124a141c39e86ed0ad6243caa193c9031e01e45d647a985624412209c3cf08251e0e8168a391daa0f4417a45db85be0b744f244138e7a165400285910e761a5c17a89250a0e1cf437686e90ad6176c6a287830825176e00285910e761a5c17a89250c920dd432186390e7a1bb43748703279201e42ed81f30f51249639e800507611646283873d0dda15ac3998591032a165413a890f9876243a2c8c73d0b2a1642487d02d08272b442094591800a1bb439e87330762141c2c895cf187640b45688a388b23001437486ed0e7a0ec4283859100f24f2461d87830ed73b5451c4591800a1ba4376873d0e661dac487422b912608ac2c88c58921f0ec43d495e7281e0cca3d4c5071f86343455a8b9d124a219489845db8bb2395c2ed476b8762521a383c1791ff518260bd8ff88627570476f9064861f3eec189830f21a513d62ff8c0286db011c6f442bf8096011c7df427d8392243a0ffcda9093d024e14493a880330ed4592400f89ea3aa4869821f2251) (ReplayFast.packedGroup 6 0x16142c1984b010601bc42f93650de608c4346809f054a0372189c5a700920014381807900ce24c429186ef15ee0c4c0d9811726761cdc4fc9045244609f47a681eb2d6209e2564cacf159a2b242c789a4941b422412cc2591aa1250655e8397155d24e651c8aa516a5148e02480050e061bcc18981b30e6e18e4323864329da1484291849d01f21292189c049000a223c189893180f216144c081b501da2496c5e8736911f00140248d47279209d6323863901fa03d413a4837975e0ce2406d15d223e46047f581ff1e7909ce8ab827301c63ce20ffc0e303fd09d613a94368ed72c8c5ff4609acd61bca157c6092165012615782d52792012400288370e3e177e32b90c6855f16142c18049000a4a3442f8507055e1dac447950f0e3e195c280846d9cfe420a157c005009220dc1574313879e06da157c049000a1c7c94682af0dde63a42838049000a177c23683128bbf217c9e4819b03422c6a139c27322ad0abe00286f30bbe0abc99d45df800a0124492888f101900362ef800c911f217c2ca946b05e9203602480050e3e16142c189250de608d45e99537251a217c82292952a1e20341e7888e901b31f44064925800a012441b89248bbf57b42ef8231281d20de2ca88370e39249600280490e3e4a3428387a8916304c40888468911f228c0db48659d463b4434e8ec88ba3217c3844049809221946a482d50ba1219e03680690b0d21964328049000a24541fb98e92a75219602495288fbb1f747c148378c723c6a406c90f0a011f767d9869d1f511ea632b87d2809301242968049000a1c0c3d447d3a3e2459434e91fc8f5305849ee863b0f4b1c6c3c1c6571c911dae07b8dc100dd18263048f5e8baf0a1cbb945d1800a5502280d02d23e113cecb690c688db08ac86343e9962601d412283e8880b18640414361962606c628083610f524502024c049000a51b41d3409faf820eb2024c00510be4a342c285830092013493881b503621cdc31c8649013e020c0378955053208cc379409f800a4a3499d90450e6e191c324863910be49c4026807901e2033414c827d013e1bbc384409f8de60cec18394b3060a258c202899880931dac04f85d7079e01221f4cb1300ea2dcc632987f0dfe19643ec85d12e9e10dc23683e9280101262c28583175e1bbc002928d10be1b6c39b933b309618e4822808300de0844119946d07561c6c29580390092141c27995c121322b1c7978f5e89e713cc5898b7309620b7c6f9996f222a1f4c15490468ed7027c9e4470f9f4a3b140bb90208baf00149e4870e87ef4954833409f8bae2bdc377800500ce01e41e7928d0e061cdc99d89f90c92191c822946d07564ffc290852b0d820fdca138963051a027a2ebc0050bae1c3e1e7868d8de61c0c39b81b70c72190ca3694ed0756148438d45d780ce01e42c285830e0613346a38939018e068431c86490c8e1a3c2ca8299013e1a3431185d70f56183a346c6f318d252cc30746578456243a048c0910a4214ac6b886c0893304c49ee8025248a0162245c45f26090016b87800488ff415c73981831ea50fbe2ff89ec86eb117c33984a284e73f9c8be911b1e7207fe0a5800a83a71904447416b9bb206e20adc463013d006e91181ff2609005678296a2800b056c00d8015000a0b54b5b96452792074a0adc0150036001416a80bd02d61ccc83b82d5248a02f423196b72c8a4f240db815b0b0e1134244849d0ce61d220c4c181031239ba12cc38107360e5c561402b99de163c3ee401b803614bc29680151a86127c015801b11460584925801505aa09640dd83d12141096600d8161002a352416a802b0a4a04c408892511146323a015c015122a006c29281610262044492888a30a5a14bc00287030e66352406190390056177c12c8bf1205a1be471a4259802a0b549a7833483ff579c477417daa862eb200dc01500360014381817d0b2656e433982d5074e07fccba844d0946161c0348931012105f600a874880370054775801b07de096400a8915000a3ccc23f87490e621c0c1e4817d205a354483f417d987609cc2e180ac80370054775817d2a861c3c1f78259002a245400287491e66550c381848b02b63d3c2c392a91f0e1134845852106ea35140d194eb00350dd6816837489170b5478743ef802a54a212cce19002a0b549e48915000a3ccc71387490e2a0e9c775805502fa1c0c1e495430e1e4114977836902e60fbc98580dd30163d3ca7e8f31171105f600a82d5122a00143a48f331dd64f240be871704b206ac23fcd45062740b43b54259802a1d240be87130e2e1484775872f0e66352412c81a70afe1c0c36083031b25096600a82d527923bac48a8d452fe240b47a7837482fb005416a93c91dd61d243998d49122a00140be8c3b2d7e40b40f9837482fb00141d380150e92015438187330e5e0b549e4871502fa148c913417d80aa1eac29c851902fa64841bc984b04b20be20bec36b2da2195200ac7030b0616140be80150a5e14b4189953127ba104e31d864b09390c4e00a852d0a5e05f42c2870300b24f72054c3d720ad016631d864b09490056002805901525ba404796b90b0654c439e801507621ba4381974d02ea58cc08e40a9800a1ba437685850e7a05f42359381002a01641d8841308fe122ca8989810cae14acbc482f5072259c4bf287030626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bd27a9cf4f163613cc78290ca9e9f15f458d924b032a069c76fc4f31dbd3d364d58f4123f612bc8f849ab9d9a3eb47a08fed135621527a5caa51d2745748b28e9320593cee18a906696373cec0d581a90346025458d8f3f8af61d1a79ec0f332e92c6e3af97892a862c6c06e40178e020e9400b4f3b9e6a05949258f35032606540c785170af614e476087468aa7137c10a85529e73064c9514f358af63ccebe98746842b192c32184e2802f005c0ba400f842a003a798d4fb25453a2e2bd87470e921c0c39887151d153cbe38294509cdb39b41328fb49e1f19dc68284a49e17301c2ce8c229e0f2d042ce8b269e0b29cc52e859d14fd3bfe5238a350b3a28ea589c76b05be2c4a77dd0671dfa038c03a4b6ba3b62dac8a74577811615da77acfb129ea3fba770cf691dfa3a14a7c8fc49dbf3da46ad8fc49d230aac7484ec59dfa538c7424ebf88be5dc426e4deb9bd637b481c4d3993be0b8469c4eb5862243fa5b2cb6524893aa622f96ac9d3747d4a8a91668d731ae435e90389d273a8c0c28f829d0f39ec3e94e7f9f52356c7f54e7d8d3260d4b77460fa4462ebca3381d50c1d39ee3ee818510c9350626f8d409ce709d44734e6faa96027a710ce2123de3b2c23a91d49cd71ba4a334e638c52187c03c822d2abe0372730ca212fba282a72bc659313938ce7ca90749bcb38cc6f2869d1c99328e0b3866d295e0d52635cca3299a3362372c6e518d5389e95792b70f3d38962e385c50c96190cc6e40158e2a1c04b379645090a005413f8d0b24ca49c245bd1b72386450a024c049116d38867108ebf08e63b1a710c47708f2473a61bd0c920c61a7485a4049809230da501ca032e32281270ec677093e552ca7782989c2f163c59f4df3a1863ff40bf8e809bd3515c1668693045a484c76c4005820200126f0c2f105de020a196c1bd065a06e26d8cfa722fe408c79d91f323be053c08380451c412e265398db114d51c1ea858bb8830337843838f6303023d2a383cde117121c1a6f0cf571712420a6efcf811f5e1a747d34ddda26e46b434e919e9bb3430c7fe817b1ec9127620990390c7a193c24e4dd38dae1c94972854e97f7117c45d849c8ed72fec3b54da9add230ea3d1c7a31b5239bc0c28f4a9b5305fc0bd8e609b2739f47af4d738dae24326b6c4672d5d358602881d104f100ce01982ae83d307a4aa84d5f81fa59026a7d5730d45353632c865f15c50fbe853833486c30fbc571427386c209ca6a3d971218d31be9c194d098d731bc6354d419a6e33fc5244d3b8ca607544954d2988aa5d4430f4d158fa621940bf8b1c9a1b03f4cba4d0188aa4a6267fcd3b32b64792189c3131ed133760f385e0991f03940758f1498fb539c0dc4c69a18a40247b34c61aa760fda61ac0e701d24572601c31116e5225644a83aa97ff476c23a8ed09797087410b90d093f3196cb64992a93bf37847124925a0523eb40bb8ecc800b3374041400380060014a86491988a2127a024c47708e639ea001c0032bb20122186c30d1f7523ee64d86548ba3113404c966109c1000e0018eeb0ba1207e32b95988ba3001402481ad2676069c0018d490ba10c4e0c39088801b078c5044003800a00342288003251a54c2001c0030dde207c00684510092001438185a7035a141c28795130e6e27e457b840924460c4c2908f5c911f356c7c14003801a0014379881f1bea012422884e90b2e1c0c2d381ad032a217c283850f26761cdc9b2938100ce000c321811d111e0c1449294b304f205cc4ef847f1556372448c88fb15c5277e51c87fd15c6278c4f998eb13bd24961b483a8911f190ca7e86c10a420c4a40fc00500920034228888f0dde1c0c2d381ad0a0e143c40f951326761cdc4fc936500ce2bdc67a80032446079c08e827902e60eaa447c005001a114402481a70de6169c0d685070fa2544c39b93810cee192414c827d29660cea006c005009206b400686ef034e13d699d99170ba101d68338efd1f8a002c829401782160472006c00d009206b400b8005011e1cdc321870300ea047444787b902e901d604787370c861c0ca7e811d29f65c940ba4017801a012400281ad1249003602481ab179600140d687370c8618e42d3933b10be1c0c3798bff0a4214ac00686c10de60cf42ca871d06d20c8485c8b1300ea31945b9970b002e13d460b4bff800a01240d687370c721c6c2ef8bcb832a01225d5cf352e2244625c4c18702f63fda5b5c69d23a52d9633b827f0ca90c3e0a4814f1fa50c361878f79061a3daa5abcd43165314bc24f493f8d7a1aec49f4b239a2a4002564cfdd2a6a4062506c6770dce14ac250493982ee05ec0bc8eb0926305dc0bc8eb6911f5dc439b416da6761742015c02b0df101261e780492a520124002933b2a76217c0b6903707ed1a367f88fcf0d3a3faa291c67704960a62189c63930dd01262c185a700921c0c189850f0a4614bc29684132071148e2918313111e00142c285830b4e01249b28597079e143c002885f0ad6612c39b948900de020c34685fd0dde187411996db141a28e449c8c351592162461a8f0716522d941d193b48d1b24ec37945238b4e0c4c447800500920f3c291460f80d609e2291c85f0b0a160c9b287032676612c39b904500de020c32486430a4608cc307809f054a03740db8117060a09e2291c7370c92) (q (ReplayFast.packedGroup 6 0x39c9e34d39ad3610ec8fb4d2d90aa4d64b3d4d15a70e137a686c00707f254c402c8506992b13cc81690b898073ec46d38fee972b34a45d792da96cb258c19a49118cfa24424b7c19d12dd25b6128896c965308a49644b1b8cc237e24cfc65f133d1ac632e86b09407196cc42482b877220aa500c1492ab525f65ca821492bb1bbcb33495988ca34b23d4c23103d5187630e81e884fb089c13e451d88ca1472159c6810565010e22880428e23168cc7246b987962572322c6850e21164610e97d08a031c144ac4493992a13b463342eda0f24a3c7b4416ba062099473a41418b8a1092011c94d00465d0208ad65516c9005600a814102d6598c08a416b82d60452139c6571a8e14020b5d3df004a15ec451925f0e8e57ac2d2970f02d5050600a811500aa15ec28b87470a721694927831f1ee23b0208ad5b3112900560a0950b04e6050400a811505da09cc2978015093a249450142ed8a5e15ec2bc857d0a2e03e46e295310926168c2c8808d1c36131cb22924d200637ac13f86b90ad204340d782ed0c1e0c540569469186639522c8c5a30b2109ce0a0950b002a431c08a8015164615ec2bc857d04e6419c51c83151ed206bc6d38fc488434d94b374273822a0054139857b0af215ac2108b2320ce0fdc28b86572ade187c314990d045a0ec451c925914011086139857b0af2145c00a814126ca4ffc38d853905265c0c03c946707ed09ce0a08517048e14e2056d64504fe130200ad94f0282542c38082730af602b42bd87470b4a15e428b87010a7201542108f092c8a005434a8eb8884315ec3a3950b2fa509ce0a0950b022a1144a988dc50af61ea20a0c11504e61084322814112fa280e32b8e4b1c9240e239ac5a528361cd431c8d2892fb04541398421028224963808791981e40e20a0c57b0e9215ec2bc85170e021e449e4874700ce03bc2d28f470d7240e42a985c7127a10940a047918e0215ec056d0ad015a40e2322c421165209ca210c273022a114421096d32c82141c03380f30b4606e40868559127a40e4322864f09cd1d9606b8966884315ec13984210a5e1d24b6c80590a23369481c44f98c7a193c25244218e0214bc02c903884e7144427c81150eca15e4b69857b0afa070c03c80df01de1e4432b87d304e61d5c2d1842101a51e462bd85790afa145c9ff871b0a72519c31c80990ba234543ee8735205a3c146d38db10aae17d437c8fe88ecb144427c857b0a2e0454235956f124a4f2403c80df28ce345458e88650fba022405381070eca05be3c8816e924b5b64288490f85324a14c3145118a2204543d184f90af615e428b897d121e1c6c31c8735124a168c26e47358b4a1cd226ed3ff0e3614e4b30863901321372492c1150af613e4288897d0f463c148168a03124a06d48654a03822a15ec27c851112fa177c38d8675034a22541e28f4a92fb4d9483390b90d3a433470e83b08a2313e4288980507922252288c1150f4613e42bc851712fa141c28885a301e6280c487c90f218d280e02a8701065b0cb4360497d8f4615ec28b856b08d655bc833897d09522c6c06d8a3914030c5416f83b31406280258dc7a31d8925f683387a31e7a3c1451c8d390aae432a27cc57b318e13e247bc5a309be15640dc44f9822a15ec27c93c90e8e03bc2d288f7246d20de2c68b2089f320dc08a87a3205a13e447b8925ab8228e247bc57b079e1d1a41bc11509f215ec02a8517093e552ca928e0d2ade20dc9e487470e9201e4bfe871512fa387a41bc11509f2145cab7857b00aa3cd4a9287470e921694bc4873b0792493c38a84a308c6037403c83a729e2341227cc57909f2168c41b8d5f0a2203ccbcc48378af614149e487a98f52131c3a385a30ebe06bcb2147a98b4606e42ac99590e8d13e62bd8d0d1e7a3cca139d1f1124a40b20d2c1b70aae06f208acb1b022a06440d48095034a5764b37964504fe0a4c14680610af215ec02a922304e64994260883684e73cf473183f6834b576408a81a303222c6c76f4115963609cc08a93650e360a4cb9f41158afa492c13994fb1e7204542d182730af615e458d81a529ce37143d484df08421d5a0d2cb1b0af6145cab7845f11ee187c866802b218d04562be924b0af209cca988b1b29f6069479c811484af3ec475a918a834b5cfc32b828d1f5a461c87e8c0323e104562bc82732a6213e404794fb0af615f458d8dcd009e069408a855904f21ce40ba8cff04ae0ec414680b30c1e1f4c74d8e011e09373648b81be89f309cc04794fb0af615e42be8b1b0aaa0ec41d5828d04fe02cc0b8860f07ed09ce58d82730e024d949ff871b0c7218ec31f8dcd09f2168c2734dcd8a2e026481c853889f32c6c139871b0c761c0481c84f8906f187c1fb44f98af22c6c13993ff26ca145c29c840b0a0e1c6c33a86391d260e441b292a5154909ce2be924b0af62c6c13985a3095215e42be85170a7a13e40c798611356195cab7861f00563ecc76881851b9913e658d8273028a13cc4ef84a91dc109ce2bc8b1b04e61694c02941b06ca0694b218391084909ce2be924b0af63d3c2bc851716363d4c0c78193106e01e407e84f91d0e1d5c314991f2ade590c1d896f30cae496413948379ea6063c7a78579163614f42878f4d16363d3c7a9818f032615e428784f90afa20dc73d44f99e0a39fc7678f4309f2) (ReplayFast.packedGroup 6 0x17142e1800707f2024cae7857b1a02032c06b80d90e2e104c2eb8da100921b9206cc10b2a59035e3a48da281971d1c6d14093802a001404980cb02161322065c00508a21f44049994f09b1024e00284512a6e005418f96d93311005600a80930196035c06c85a30585036606580d7000a573c049857d0a2e15ec2bc8701002a1c543a389590d2a59e492790392afa3a2c3d5978308165e1c47b8f5b1e8a4aa206bc0cb0b46024c00a87010a2e14ac065851d01ae09cc02680d912cd035e2bd857d000a024c17a931f04b63d6c06587010af2145c38c852b03d21c5c9fa851d0b26175c29695cf002a1b04ca9876528d242e472784df078e1564306832b01ae33bc86642c3a6ca145c2bc892509b909ce34c855309be138c35f805308ce259a06bc2ed01ad032e06585a50585032e27d84c7000a12b42eb80930e020b0c81c82730a2e493c3d595cf0afa15ec2bc801504b60e94140931f2aa20264b308d3d2c861e8c197902d0195131e04985170586493c002857b1a02550c1398237098e39ac651870120721eaca7784ad0bae573c00a8e8b0f4640b427d825b0656032a27dc00505861326bc382f4898f624438d44ad81261c04161903904e6145c92787ab32a6001400a84010ce6131cabe84a308c6258a161c0052b9e09cc049857b002a1d1c9b285d7124a3252139c0930a56001438085790af6145c38c81e927ea164c38b95cf002a42e47c48c650c1643320f4c2372dfa3dcc2f041af8d265fb206ed6a10ee2238206bd0b920a6410c27d88f88127024c00a80050b46573c06e8d151c7a03c406d80d705f60bd405a8229046a08dc96d86f303d206942ca95110cae33bc8fe41a588be283206ec0052b9e024c2d180150992037406d81a9035e5204b7d96490af61d24601852d0a5e5e0ca888d471a6e293a06ec0052b9e024c00a891711ed024e06e8555000a573c2bd87490afa15e42d280931ab206d40d58bd3013e0bbcaf182890585024e06e85550aae0014ae7857b0e92005429e8273095a06942d085950cae392c81c80928983193cbf6427381ba0014ae7857b0e9200540d684c9098209ca264c2872b5e0f141d644c188d603740d68557000a573c2bd8749002a14f42648e0d20721302264ce2308d614f4296868c81bb0014ae7857d0af2132402680dd0352068cc4a8de107610376002857d0af21324ae7857b0e92005406e881e8587369434d8af881bb3564078804d0586027c1438a0d1bc2118c06e42c381e20b0c17a95af0b760372264c0150af61d2400295cf099262cc307857d00c20eac925891706d24e1c2ca94fd09e63502307d8b30b4116ee2318a0c8b4315f403083ab24960da404844c9800a573cbcc44c78d2e56bca9244c19c461a32249c60f092613c462744adb166542c0d244558a5e34da1e3c5a31a2909ce2ca827281273d048f191f1095a26aa00ac00508a21f44a9b845f028a005433980932cf20c7e79f936481271c0407f8b2905720bec17a823504ee024cb6c84c5098213242b486bf328a06e215cc2b9058a195200ac00508a21f4400a81450b460c7c2639642863f5b640df4015800a1144a9b87d108be0c7c3a285a1002a0bd41e383ac863f5b6400284510fa203fc59492db2a6e13a41bd856b0af634049c090cd005616ea060c65b2d921ed200ac70309b21cc40494005802a00142bd8488800b00140608b4b2db2368a073c5c30b8a1be4c2040c1802a0014295863b0b8a15ec6944005802a039c00287171c7d001600a800502ca039c2bd85170a560304a8581c3032a0c7c03c8d79031e519c2b48f2f023a18a42f685950e326112060c0150a5a14ac28b857b000a059407384550a7a5b64a8581c300f203bc6bc87570e6a519c36086290b2a1c642f0940f04f6257412d8711028a030431e81a115de37a4589463d88aa15a43c285ed0be2655c1688b128c5335e436080672db214ac2c9827503a619bc7cf86548c1f13dc24943e98f122152060d12b22ba3f3c7c18f15229e1dac5b9814910aa0cfc060430986120e9a1b1cf9d1d7a05dc80e4211924e3e0a002c0150af6122410880050a2e3cbc0478da50d5d001600a80e70af614ac002831f88aa3b6430f8f7f0761001600a80e70afa145c10884551e5e0c7c2ca87010e320474bf681750c921a4400f80950a0e00141d3431f802a164c1d5422d8c7a193c25042119abe039c22a80150af614b42fe837b186a4d7c28b852b028a183cb378595036e2b1c47b80570e021c6476c83b30d820bfc58e83630bc23dbc3148079042208b405e977924b219e418f880d0c1a0fa2307c52b0afa145c22a859309360ec414680b324462e54314806b1a5a1554307811f06160eaa696c1bb037259a41d5460f88aa164c1d8828d016609fc058860f04f20c241d54c3581ce115400a857b0a5a05142be8c03a0023da47e293ab1b4d2dae7a48fd31fc63f1c7e4843720692c76119828d281d1a367b48e85200234b47e240e78d1a5b6407347859e0a300a073c68d002a357c295853d028a1144296935f01ce3f12346c1450d191d3e0bb8b1c8d1b1a34a858d5f07ed1a366af868d008e15ec00a853d10ca00d4295852d0fba052442a8c3516d61e2c3c2874f04224a44007474f9a721d3a6afc57b09120052446c855111a1e2a073c665008e3a147b490cd20ce428c0a488550446))) (q (ReplayFast.packedGroup 6 0xd369e487452b9e35d40b280c301de542c13285d1069a1c5c55683912ce2293c2a98d6b1bca40e46ef83ef151228ec1db8a2687df305c1eb8e9f030a458a1a6c18f27920b543a295cf02ca030c36d80ef2a1656e455683912ce2293c2a98ddd1ad60fbc1e9876b0699293e45b8f2b192124f60f587658fd62b822e8d3c90e8a35d4077806700f201eca85826502ca2ec455685d106f61c5c38a811713fe04fc383893d2071045e9e495cf1aea03bc03380792a160b34cc781172072081c19787072e9253f47108a4e8ba34f241328745155a01e40b2807b1762573c061950b2b7204fc09888a5164a2ddc52f83870eca37742a944f5955a46a2271c5950cae47ea260c4df088e38941c894f731b617cc271863f09810996b6c8264861f404c7c681771d5909960b282650186066c27a93c904ca059406180df00f201eca85830f032a067c0cd85a90ba2490438e86230c822dc420e93cb1ae1174625489b122ea40647ee975d1e4d09966d2819b033e065418793c905aa16a43798e3d25e24f24adc95cf00f2542c0b28b0d0e4255fcb5f863913d6174460b8265072e2b82132c3ef03e60992586d5b90a5a14ac9fa8d7900e62c326bcd3f5219e01cc1324b0d957a2e4a132c265182e2c341db8cd099ef2d2461683b517ed2b969458cf68f57195c8d544fb9d4a3e140bb900e861f5b6418744f99a2214bc27c9038861f573c0cf830f1b4a1eac2d4430f861e369490e8da7061e3694ae78195033e066c2d4897d2792542c03c80671af20b5429585211b621c6437986c115ca0ce43848ca32d4a0e9c4e085f103de13ea572c06728e26484185836715ca252c5794db18a56165422f8a0d03a6027a432cccd19de57da3eec65b29311d3e3ee874f10c9369e296830f9b4a573c18785a9033e1eae953869928ae0e9a187cda50b520c3c0b288b1033e25f43809038861f542c6d28195033e066c0b2830f2792030c03c80670b5201543d5870893ff2a2451d8a85318a27fa3d5c6910bea107469e8d711ada0e9a187cda50b52542c0ca819f03364f2403c8da71b620c3c9ff85d10f560cd24f5c9eb14750c3e25486571f5a3d047668fed20520c3c1d44db1834a0dd47374da78d221c225d7d3f3175e1bca6d2c003199535c65d98b64981741842d5906287530384a9a40a5ac4e1e1c1d48767014930163b58c0b09d6301269ed227060634f26afc00707f235c26a0c2f90a6934f64a883789a7341cc7b18311207934b6c4d8534986730cc618990b19c534ae898918f07ae45b2132c265225934a635e86bb14b509967569169231a3e3413290e497372e6c2b78b8c987f01fc61f491b9cca246c7444237846e1bda688c00707f20162452d1592046467c7638fa7114a45fa49bcd11049224da68ac4d112750226044808b1cbd340677683d71ddd22d67678fb1235e462c452c8b5290a229266ec25502b50af615e8334869b3e9c7639159069a45fa651c30506691e5619c84cb0ded0f5689b8f230556443a025c7210e89011602580451ded02a61ea907b015241a22bbc5770f2a530a64fc09924a6079ccb14023881219bc0114c95b2aa33ea63ac6d729b12b6ec26872495ab2b5456d8aea98df39dc0bf8ff68ce319c466e4c658da632da627cfed0a92478a61ad6eb0ee5300eaf38c9b2e191be681686f886270c4c8634b1d963a424a5f7d06120ba16c482f468d89261a325e9c20d06712e5684790910b624232594d0b7218a16c485f4b1da11e16ac8484b138d061caa557c3a3155d27ae4f58a26961b2fcc5f78b5b2eda2b024e7c6d7139d27ae5448a85149e1ac44f54919838e246257cca390b1a2ff2577cfc12152152485d4aed98a21ac456f4acf86fe5e323f6c6ff0fd92ace55e94a9156123de47b908293f7124c67d49c3834e4fe24acc959218d198633095c693635ffc6158a3b07422da24d5c66913f526664488a45159e0e745b7425984b231ba48cd0bb218616bc85941c79232071a4aec07f29c10f66125803087ab0f641ea83d320a90f6683583d920b1256686085b12171249e2d88925aebe423a0e3c1c7217924662d585ad2161245e5768c2b159a0e8c51d48f9b03230a247bd0810b6241fa470c74523551e161c18381150d1dc61028bf68ed31da4c01985d178d1da65fa8ba706fa30aa3b2d01b1f3605dc75d422d845a129cbf647578dca14b46f947358b4a5fe40a2868f17591cc68158ecf02ee3ec22abccfb174a2fcc2ab8c2884f302c413c47118b1e339237cca6514a91b967b28e8102ee3ff2357c58d18b91a3663a84eb193d193e32782a98d1a0aa41568e588d1b3a4472d464f8c9e05dc34682a9055a3b92346cee705564012327cdc71eea0aac76b463d9dba0aac7bb42658622099455946298ed241ca307d3b7198d16ee337974088e7001c23c84731a5516860a2855987960ce22abc6cf076e0c04c3686e28aa72fcc61483b719f514760b3931e89f7341414c824f133113768e283d72315132677182ab1f91131e7a882a91eb110ee2268918885f001c21d842f1c5112b61018338878f1f6cb5e431f809a014c26f42ed8e7a4b5a161c9b1066909ce2c7943e84e3199c2c584eb10e50346068945683d30ed4c3f40d991061f5449140cb81960edc1dd8b1881972f241dc8b0c8127486c4e14049b17207ba00ac87904e264ba002c005002a) (q (ReplayFast.packedGroup 6 0x62cc22a95d906251156b8098b30e8a14b4b70831f12b626c49da8b9086df1d14b2094e706dd0f4e04480ff01ee0dbcc5e88e686df165462c845509e50d363a28aad21950c566098c2d0b3e3022161c08f002e5ada069d8930e2e034c842422b96162c1459789cf169101ce53982c300e60224865407384560b0c9b287010b062ab4198903900e608ac64a8c1705864d943808089069a0c542c18521155a0cc4196434d955a108406d8275275d0b0e53986ed04561c040398089069a0a142c982c2850b0a146ec42c381120b0c60b434d80e608ac3808089155a0d342c9845f06de14bc27c9039093a042cb22837886df2ab464a8c1700aa2d4c0f982df2aca2cda1a6c07304562ab464a8c170dda1c042c1858501120b0c18a805f0663192c3218e25103255aa18acb530f460b7cb378b37079606f2161c7010a4214b438b8d45332a59bc19642859b3e40e2115c0890e8a08ac04480730e8a0a145918da30a210a160448073118a2ab464a8c170e8a0b0c377906705be0c5459b80db0d3206e4198828503e50b0e2968c950e8a160c1fb935f274501ce0398a7284572e248654159955a46ba048caad312501ce03980890122030e86581f320cd02460398091011251c41c890cb155a1d7448e409180e6024448b80c3227607cc8d740c387620246048824d25260244126817300e6160c2c2808906ca0da4aec97590186148417c84f3051a07542ef80b312522eba061c3652eb225cc913409180e602241d580910626043c0ba809b011e0a6c68b86770f5502461d580730112231460b8aad0ee216543c2913b1c12381cab282c280e7161404486ed01861d14039817302b208acadc973f2bb21d14380858501861bb461d847f0e26148429585d91d4202441e292a7155a1fac7198acc84571d1438080c301121c5c1b495d900aa53f41158291312607ce0f98c1684570d94bb496b72e7e5dc44738aad1c6630dc61441598e024b2c33a83a5049a62b4adc829b0a4214ac05b95ed02b107ce5ec82e1192901ce2c281f30e8a1c0404483a72b7262e41c8973f00e61c8461d863b00bd01ce3a295b92e7e1c042c280c30dda0224389852d0a5611fc2ec81f101221d7449a8aad00e502461e98dc9012107ce3a287010112042c33a811d03e61c5c81c822b0522624cc228c17155a1a64161cccb04eb0b7c59b422b811e005a0f9c67502161c040ba9845011e33d2069cba31d010296bac82c281130224a9440918fd62baa044cda501121bbc37695cf2db202440d080a501224f2407781a12b9e5b6404486ef0dda3894739930d01a61c6c38085210c1102469e480ef00ce01e4a8595cf2db2022437786ed0122165c0ca85a912fa08ac08b81f319961c0413a837b20721d3c4ff4275a6ca1c7ca35852d0e9e27aa0f9c1f3034a195c2ca87d3199507ce1d6891703e508ae166869903be0b4c328825103330be46204091a79203bc03395cf2db2022437786ed0122045c4b980a51ce64c34069871d06de1c6a069c4e30cae16543e98c948123022437786ed2b9e5b640cc80d3012107ce8ca91a3236244ec34e8552833360e4052caad01233a6c665408981220f04ae7952901220f3c9e480df00f2542cb6c80910332064c0d0819d02ca0f2c2bf8275018602949868e7303e60224380871d00be0dec39889fe83e72e2464a8c17166e0b7c0f9870100be08420f9c5950cae4592052d3c902ca030c06f807900f6542cb6c8aad01121c049b2805f03e60dec11589fe811339448b3902b1fde3b3c02f8089116a1cc40528fb084eb4f2403c8091033215fc1e5950b2db2064c0d0819d02ca1bcc6ba874504ea017c1a6930d123a2294039c7450096148429593f51d3a01cc3b2491d8ee2325460b8b3710762e421a6c1651aea017ca858aad069a22961bd921d16190d360b2805f2a165b644528a5f114a1c1c5bb8b250a420e1c360832b123909d69e4950b0326068413a95b90b26239c1bd9039155a2c32115caad0e6107ce55684e30456270438f946b0a5a07cc1a6422b955a188c539924104564bca48ecf2322e23f6c89b81ff221d0246b6c809087df1b04a7e852109490f4e64a8b3705ba2f621bcc6431032139a1b7c5211e5d045e69e864d022d09968df916307ae461208bcd3d0d7a0de2048d3c901de01ec13281170122550c769409184ca4f2408b8e2500ce024469e818f10d9024604882652792045cc1b95cf07de034e3b88c95166e305c16f993481234f24132811701a660dc71280ef00ce01e403d950b2b9e05940618d751c7a0f4c69e818f02e60dbc6ba8c95166e305c16f893d06d240e438b94fd0122247462c493d823a577c17c85012bb23a9c5c88e9d06190f4e08b93c91c7a573c6ba816501860994069840d306e3894077807900f6542c2b584c1176204cc49e8ad507a60dec81c8717161b2ee44ff4ad5996633ec5a2868b1ba50f4e45b8d6b1bba0f4c527cbc7185a0eec58b493d8ee22e2464a8b37182e0ed416f90391d2d045e6d281168ba30be49134117822e0994ae78aad07df459c26e8c16869b22943f58ad4822f4f2403380792a16573c1328d750e8a0d345568117031e05cc4b9836f86de0da419a436fabbe0be4360836f07de55fcb5f81f30ec90fbe389829b1279045e3a293c900f201ec132816517624bc41bd87170e2a228c08b870713fd) (ReplayFast.packedGroup 6 0x1c6c27988bb02c23ca20f9c2d50e8e4d94a7389150e0214ac85c9089212e1c642a9835f03e617621afc7471a9233342b5946706be319c679860b17fd0d7ec798cc684eb1d1c8658c170e8e3334775881d172107ce4be953b0d225fb2015c01f199a00ac5448a85150e19f432d89b117125aca015c02b06f609d496789168057022400f82d50e7e09d46a4802b0b5207cc1af8d471646350c297816112d60dbc754808d17f50dbe97a80b686bf007c666802b0b2e16241bc41f38112007c666886705aa1cfc13a802b0b52165c3828d49035a25cc1bc85890cae07ccb5b9565182e3bac17d8f3a83e72d5c279402b8112007c16a873f1a9200ac4628aad03e6351c5918d430a5e05844b5835f09bd07ce044801f05aa1cfc13a88c5155a35242ca845f03e64c1c24788f483e7325460b82fb0f622cda015c089003e1cfc8658089003e333443382d50e7e09d41b789731a92325466786c3325621e4419849d005607cc17e906680573254667865b155a305c382873f05aa352496c95650d220bec59b953b05be5f8c9c0802b22c9127600f886712e602242908f2f21110de66688379196a034c67c43798e1a21c49039847199509d600f873f011209d21afcebf2cdd0cb67b481831d09007e6d2801e822f0f0408b401f94e6007c668431f949e601cc0642b98dae1b5465842758ed211520d2cdc911f1024e1dd809310b501ce3d187171a89007e039801f06f64bc4099cc1707022f8a00fc1a5003e16a42c280730b2e022409982750b26117c33998ad004623d417a8379182e0ae4443872b0e4a0ee436b8b2e85731edc41982b9168a2e94575972919e10ae65538d4d0d462d4c274852f093909d609981a5003e01cc2cb83c10456525c60b8ca10dae0d7a115c3a5293504ce0d2801f0b5201cc2cb80890456164c22f95b902660f2c13a4133811215ac13a8bd530b604cc60b8ccb0cfa0ae45ef852515810ae61db98ef11161d5415c42758e02332c60b851102160c7c81c827516a508ae665801f0b2e08ac570832d076663bc445875517c6236c60b432d8ad6007c2cb8ccb04562b842a6813300e602245ea832c8a9b153460b432d80e602241158ae119960694380801f0b2e15ac17a8dc9182e153409981b72cde4ebc29685108457332c196801f0b2e0f2c1158c168a9b19f42928c530d622f7a292c6d70e4a221444188170faa15345f186b32b21144666582f51b922d4c6c69038865b16142c1801f0b5201cc044984b065a328436b8be309f32cdc260c90d172511561d59088865b036c19643798cfa51ea1bacef9172501ce0398a7283b30edc0ec872a86bf31645708b37069b1cb4c1097ca8663605c615838f178d01ce665807319a10cb634c8de128ad0c4e2c9837480e701cc60b8393172501ce650801f0b2e06b40d585850b0616a40d2807301120cb418985830b0a069c4c78be312e60cc46f087b92bb236a427983690dda0af2198cc17035a0bd459b83a5077257645bc432d8b2e305c5f192a70457631459b407386ae1b5c33e870102d21c94917888b0eaa01cc34c822b131e305c6f083b70573236c570422b86ae31ec16981750c9a04720d2cccb19a226c433e801f0b2e328436b872511061d442c285a9131e034c2c4865708be03c43078cce81e310244a640d38dae19f439287dd199d01ce1158b16803f3694539801f0e0201cc044834d01a603c40d295b90ce6117c18f82f501b64c1c0de837905710c7e380810b050e40e43d141a58b060cc40d282f52ee60cb429287a2834b1c04abf85d71c2a1e8a078c0d3069a160c2c2801f00e602242c985210a5a54dc198831f034a351419686e505ea305c0788c94865b1c0406d832c834b03dc1e940f19bc22cdc1d28b9110761dc2069c01f00e6022418980f101a65764c4940d381e201cc00f83130112034a078c073003e0c4c1a685830b0a1c040448c9501e20d7c9b295b90ce6069422f8d110dd20dec07f875907de4e0481c8e6908020bfc1b48c6b18d2596491e87710bfe2b946588c75166d0d7e078834d0b06007c039953706be55fc260872086bf0d342c180732a6e0c7c00f835f05ea4c1c06d89c71d850d7e60b81690b0616141af40f1982e0d342c1801f00e602242c9953701e21154a35871d09830bd431f930688ab0d342c18073003e164ca9b831f0662148460b81690b0a1c0438c835f05ea1a6491397ec86bf0dec1d28de10ee22cdcc03835f0fb6222c6508f7d19a103c62c98c590a56148429683130b06161438086ed0dd21c5c38993f5128e03c45ec9325072e028c48d8b9081e3325463585ff2a6e03c47349659199103c603c80f10982093474e9776869b160c00f870100e60224556834d0eae03dc14283d38e02164c29080bd2cde042c196434d955a1f44189834d312614bc24f8e2118b10d3655680d38a5a034c8654313b16603dcadc94e680df286c8b8401f811201cc3a28313103e16142c188c5182e3254556834d199e11541cd908907a6351c05a801f00dd0f4e16c858907a6030427481a488ab19f44dc806e87a7117c248930705ea0a1c22a434d81fe03dc6a381a50b290c4e0448073118a1d142c28583069a0f4c18982e311e201ba189c08900e60d343a283d3062613e4aec84f289f302243a28521204e11564d89088834b117c0d2930705e90c4e2c1834d0e8a)))) (q (q (ReplayFast.packedGroup 6 0x5cfc0b887170e32263c62c80a31d461884941932d217213b464186dd066223d20d2c02b01a608e41b2836902e21b5c00f81a50b264d943a393b9026214ec2048c1715c22cdc663981330425ca20d2c02b01a608e40d282f506ca19f400f8ae13076305c1938375199a1d1c43a88cf27fe2d0a1bad73f06ca0da41bd8171277204c4148818f038621b419d807b067a579c69698a12a050c9e38b914707722cda13ac60b28c908e606997750055085e1d292f081a7034c10b99650055085e06989170e8a0ec417a81a52275034e650802b049a0f04b9189610606305c3a297ff0e0a085c11c8ccd01a6162466583272aca2ab47009847110e220c41e875130ca0dd413a8cc8864f2cdccb494812a1e0a1c23484f281a7333433b97ff01a60de42fe8c95155a4e049328cee8473085c015824d25820f04b9192f512c20c0c60b87450e0a007c9dc92270dea1bc49ba846905f208e42fe80d30b1214ec20383270812188c059820b182a65b2069d7ff07c2559455680d319950f866678ccb172600fc59b42178dae00ac1e08c170e8a5ffc00f86570b2a47041dc83e1199a0de459b8c9513a22ab410b83bf19910f868fc83c12e464bd44b08303049a4ee491386f50de24dd4234851905f214ecb2981d5193e0ca4627431f836e59bc9d142b98cba1772099c9c713ad00ae0158be28123075c911402b99a200ac099874726ca33340488ab7063e0ae424e83cb0865024601581330e8e3334048867528d61c6c1bd8ccb09822cdc60b83cb076e2e4c24786c70686332430283e089bf3284664986519050c7e0488ab709820c7c570824317260c0436384df19961bfcc1d867d194233242e086050a822144442863730e6611c22c84e91095137e37f8aad1942332c62c8cc9108a320a18fcab7063e2c1224ec01f057211269019505181a271c2249341084510ce219848f8056164c0998ccd0122007c15c92032a0a30344e384492816108c55685a90a0e2b6c1f991f5110a2ddc41086c702a510ce2e2802b0b2604cc38087130e2e2b8415c86932406541460689c72f92112455685a9326e638cb7e87ea857304cc666809109f104ce09982b887a7225438f436f879609244ea985a8663081c49642b999a20f4c015801f06de1bd419e8331079646541d38249182e332c25c867d05724eb4956436f866232841b783d3876e305a1b7c01f062a305c5c986d7060256ac426862b07963324665836f0dee17f4a5b89911c4e61cc2068c8305b213a406d8e7c86df0cf4180835fab56545a18ac3cb2a0a480c1068c0d0dd60ccc4e38bd30d7e502c18a4331803e0cc46598c13165e2e3cb85890d067a0ae4ace86f7195e17f472b43318dae13e218fc90d166d09d65d386c7079633f465a86d7136e007c4e3920326da324cb90940b31820fcca588153aa0a17f41af86e0805700ac0a983cb19fa33ec32d8bf707662d24b898ba882a700ac1d9815317e62f7c5fa867d0dae0c7c9564153999e332c1c7802b0766196c19b83cb165e27dc36b991510e100ae6688ccb04ea00ac666815317ea2f9c3029577178d085e32d86c30cfa64acae3887910ee20f4410833082a7333c13a802b199a0244361865b071e1c2c43c8877107a20cc410836f12f225ec65886052f425ea4bbe885330e61b7c10b81530866142a1b7c38f0d86196c3858877104221e441e867d2b8e63f461383318c0a214c2a186de84eb332c0158ccd04ea2fd4198865b0cfa1dc4b5942758056333413a8331136e024400f8ba70d8e24345a395052406271c2fe84492816108c9b694cf0a320d7e19e8bd3062b228c29b4275805633341c7865b0cfa0cdc04886c331fa09d434897b5138e2cda13ac65b0cfa0c54b59402b99a200ac2cb835f199609d40158ccf0572165c33e872511061d441c7837484eb00ac2cb827506bf2fcc5ef8bf531920c7e441875111d62d6a13ac02b0b2e0c7c6598cf9071e1b5c4d98ba504ea1b2cb6089c719e26134330431f8056165c3b4831f196a26dc5d386d7121a2d1c4e385a8863f19f432d833706be5b0418f89112b8e0edc36b8c1286bf2c1459786cb323100ae3a283310056007c1d591af232a469c702855306de32dc5fb8cfd175214fc2a2865b06bd0dbe198801f0756465470291a7235e0ae43b883b71856196c1db8c1316d214fc1afc6cb0d6900ae198874506be171400f835307564654704802b27ba480c60689c72e42502c1f9853686bf1d1400f86f4863f1b2c3648ba084eb33ec5f98b451ae62e920f9c3ab1a89007e6d2801e818712442ca40918d9e3192044c2070db900ae18f8cf6804f16a4048401f94e6009c00f802b05aa352404483d328e20bf406190670b524a9c0d24027803e00ac0f9837b303e00ac00f81f306f609d4adc870105aa219c044852b0a5a351405b80bd004e0094127867528d60d7c2d4894b2a76399c4328fff02f23d9a13ac01f005607cc1bd95b905aa0224a7382752bb230ea13ac01f05aa00ac0f9837b2b72539c044852d07a60cb20f9c01f00560b5404481f304ea16a41e9936506de422429693a30e324d9448a870105aa219c666856b016e02f42eb8027004a093c4a58c610aad0f4e00f874684eb007c044827486df351c38d867501790d7e296871707a635120f9c01f00560b54044874726ca2454a7382750b2e16a40d681ab03e6) (q (ReplayFast.packedGroup 6 0xd9e38283668a831ac40328c230aa21acc339845f0cc2307433e98cb110e1edc41986dd15622c0432f82dd0d4613a437098bb0a811b8605083128dbb632c44388330f6e0e721b3c5c50d225ed41b3439d95962c541ce887f133e1b26ac58c188d6726643598c208d6b0bd4555913a8d67163c4ca8c1c8d63019461185510d625dd422f985b0b361b5c26042a78812488c14682a68d631ac41bd86b316de4b3c72146b386f60e841c792cf16a91ac603287451846166c36b85510d620eac7048e072aca1302358c6770b361b5c22f8705049a23d493286830e4a220c3a88c210b1e154a260cbc509822c5234fcb55071e2dba1c5c68507162d82342c39d070e0e84561455198220e8e6118065183a166c57c98cb11121d4c97d8bfc873f0e7c31f8bed19da2ba45cf89a719ce0c0412186cb0cb6511c9998879076620cc1d18b4101b61a6400a8cd901a6488c41c8c0287475c5c1d1899e87b70f6c574439f8aa20e7c1d08aba8ce32ba4673883518c50d9e932836712a21b02330c8f5074e56e230dc61b2bda113437b465187222ecc0ba813f16c918fe2c78cec8c6f0fcc215460fab725cfa304d8d7264212b205dc0bb314a02f22efcff520e605ec7aa45dd85be0b6c57345d586760cd49dd892889bb13748b345c18376228c039459f954a2cf2277d1bf203605fc75d43bf85ea105436e8203040e5d5c1df43db8146318a1dfc92d260d0a261df83c106065bc40b88961254e1a647f989d7076211941449266841f2cfc2778cdf05be0ee4c09861d11161d541ed833d066607d410781c9328617f4aa8458587620bd43a0913a897f1a14207880f107a12fcc1992968b070ee498d450d878a25fc126850c8aaf1a4c2fa43a38bfa0e8a2a9d43f0f6a2e62286c30325ea3fcc96085d12e66081c140850d059915465df839d15f9153662380a315b11516451924b00ee602a292c525195913ce27995d91a8d150632f82dd047e09ba29fc66d326d14965768c108a2b0e0455944ed89da11ea288c33d3289142e5fe88db15a5024e6438b3d01262e6227cc1bf037a04fcb9c44ef89de2cfa1c5c38707162ae2277cced1842335c672892f19bd137e60689c689a3118c17c44c1868e2d9a1fdc22305d5024e2cf809287474e0466c4347870e024a068c69301a1019600f8a72804f5f74508401f804e5c3c00f8ccd004e01941a383c9074651c499d83fa893b22cc22443a3804e01941a3801f199a0e8c24e98ad07f732846658cc9182e1b4c30283fa893b0f2438b848fabbe11261e4896106064bd4913937505f10e8e013834705db0c0c2e28153244d007e0138065068e007c39e86f10bfa1cf41e487370c721c6c321873928be0deca3882ed0e06522c18181a7067609f49e285e119962cdc5c98ae1307e331a1a3c0272e1e328401380650746007c60b834710be1cf466686d31996332426f8605107a21a4c688b92868f2f8c6658cc919062cdc22483471999112639e86f10bfa2e4c437936b2c750e8e013970f004e0f3c1d144338b2617144778463041224ac0898d4087470194013801f07465c84901802d07e6502c29b88a327be2f4a1fdcccb19062b845c9867f0cbe0b84363881a87474cec39e8ccd182e2f8c6658b37068f5f745c94153a5ea0f24c7d815280cb332c66783fb068e333401380650cb61b0cb8784330e160dec1d1979d15c110ce43c883d09bd0fee1a3802700ca0f24c1540d38cde034a0a9c11702a60be21a3c34719950f862a89296868f333c013806507920c0c9ba92f50e06258436082f9116606940a9801f12a25c241bd93b927ba2cdc60b83470b12195c664853b172600fc2ff8409198d0d1e16f865b0f6a21e443e88330eaa5f8c1a2c5fd25fe1bda0a9d5430416069c19d4065804e0f84666876900ca332c66780272f125c3c1e88769003e1b0cc958b9310ee10cc410972124061464a0581530da63282032cccd079e5c3c6658ccf166e2e4c5f186c3325621dc3e38879106620f4340865b0e060c044c58ca1131a263c26f8c830da61714aa1868f0b2e0ae462c8449067a0d1c1a2848f1c1e1a7c4cf80eb09d213bc57080650fbe0fec66384092446127433892891255127633b8fab09410fee3698879272221dc3f695810a2a0fea247c5fd0c164e0466344498d8664ac43b88210f8e0c6437081d70c16488c66343e1803e009c3b4970f07c2217cbc4831519962e4c667843391d621e4407883d0b2e32846418cc9081e21bcc7685d50bfa331c9c08c5887c3332c6678b9311d621c45f1923906022cdc0f48c1686f30ed44d04027804e29ca011d3b90045009e0138cd086eb633440392bc86631464a1743279d9e3b2c38b8eb281a71024ba040279942009c665402b88be23d2013c02701a600aa11cc97f078a51fc98088a327ba05745ea41a587820c0c4b093751a79034e1e08961131e34f2013cb930056009c7f9802b01a608e401395b9182e2b84170839d2e7e05cc17a8dd51d2a0f0405195df244e254c17c40278056034c11c801f06d20d940d2802726ca1d1c0f2c59312fe05cc0b892272772134417c81312e66081c29d83330812572a013c23915c219f401580d3182e0b840d28327003e1124170973f307600ac4bf836506d205cc0b8898f19925d9466393ff0e8e489c9dc837505f204c4b99820703ca1b74c6b8026864f) (ReplayFast.packedGroup 6 0x17440448c4685cf05cc2c4858d106e62b44a7897f15a6174418182e1040e14441f1411781260b9c276949711ae045a173d497106d07960f398cb11161d54444875311061e642cd89010726024c06c816903ca16d42db818d031615ac27484f1014204849b295b90b2662b418993010e8e0d940ec8b2683cb024c0b9867303ce162439083a506ca0da49b2874703b20bd44728aa527720f8c925833d274a3c940d38e3283b325fc9b28173244e07949ba86ed05f2081cca240d9834a024e0498cad0126329c0ec8b8d17ba079c1c984330cfa0edc41d80d918a2149459684f730b60d6ca5184650fce165c1ef82d90eb907660498b8d01262f740f3839301260edc41d80d908be25dc596985b15be271c17087e91949036641d83b706020e4c33e8aad03b21cac4438883111625d44b88c770faa1d5453083dd01b20f7a142c9db26a505fe07e951c81b318bc31a83411529024e0498b9f01262fb40498ce702fe024c06c81e7050a0e9c631854d26f2142a142c1e710760a141739378850b079c41d828505cf26a41b78b40850b141c2d4849323e903660bf9364812705fc0f3936506ea0f4c2c48093067e0e4c36b8301076e1f5c41098cf19c613b462f409382fe4d941e98589067e079c0bf936506ea0f4c2c4859b01260d1427680d8847b633ca16941682ff079c0bf823d173e0dd45c895b906f61b5c085870112062e6448288ff16b219f4c6298cb076e2c0c443888b2aca1d542d48b8107be0f7414284f105ce2e5c9128991186a117211ec17f047a0bac5f686b103ce0e4c4d48ce710762d041a3937906df616c233846502161c041b7896329790d1e6318ce709ee26a42db8829068e0d6c33d89c719c10d6e402865d09ee616c22c847d014220cc124867530ea11ec16c890e868f141c2d4839c85d708f40bf809305d60cfe5f484ed17a10bae2c68bd08127166c0f383930dae096c18083b7068e1ca431595ab11061f8441187d507be0f74a41835b067a0d0419f86330c6a024c2db85b50a2603ac2b6899713360baa289c10b0e0213b42788c470a262c82049c10b0e0216242c688370126144e4a7836f07964a2211ec17f03ce08f42898bec8b672e142db451382161c04289956519ce20ec5a0451399ce20ec2d49379135232345a0828509e2338436c840f09de21bc322929d0c5a3492277c5fd0e1508f60f3839302fe042c33a87010b2656e411e84ef2aca2fa42cd8393318a2c22277c5a917d2166cc6298cb110e20f448f8bd716120a145f3899131da17f49c08be4847b166c0f383930dae11ac18083b7068e1ca431595ab0fae220c41787e1253a1f541ef83dd29060d6c1a0833f047a18cc31a80932aca0a9c9328b3d16722cec17386cd2af217fc01e85e6812705a436b859b03ce0edc39488870b52144c27780928a2705a428984ef879613bc0bd91be89df0f2c2774513964e237c4718a9489df424c7cd920109dd0f8635f8513081e1b6440b929d07c105fe1d3817f2b722e7c1bac541173213b45ba417f86ea079c1d395b90e8e05fc6318bed0a9b339c35882e307261c0441d84f70a162f6405182e11682286434c97c91d2a4cb4757450b89ee197435885b71052201441983db15d211f431889d882ff166c0bf834509da2fa406cc6d7076e2b9c06c872889db166c54d98ca868b166c0bf839318ba166cc6588871112222c41987530eaa16d42b584ed157e0b841a2825e89db0edc285417f872616343578bd115a619f44df830102fe07621bac1e7074e13b45c095b906ea15062c68b7486eb15045dd8abb06ea2dfa2a0c599257e22243a985b724622dcc5be44ed83ce0e9c2d48aad2b720e4c8428507292a467c759854d09e213ac62e41e783ce3042268d3650a0d130656f80a318a110ce2c68c50874747a48f643a18742311427b8c7e874313c462a439da3de1c5c8cf41e783ce2d9a147c599051d079e1ce80650e1a0e840f3873d26ca1cf41d183c928e24cec3a043a38e7a217c2cc8bc5183a2ff458a86ff070e19fc001845b048a1bc44228c1b0c2a4cec60c83b32e9e1f6442d428f89e261a20f3cc1f073a079c032870d0ade0e8c1768c1a83cf0e74032870d074215040f38c0515f2166414784330b650a3e57c8829183e30745fe86030cfe116c2768c1883cf1c04adc8593074e042c2608c1f1266307460d860300061a3c60c922308120a3c0f384d10a6513061d184338ade307a1d1cc1f183a1b1c9fd439d96ce0e74032870d0b320e842a085a907460e9c55e95b9180a141c8cf43a38a820e84032870d073a308c36b85a90b320e8c95f8887107a24cc60e84c1050a306cc7686c913210a162c9810b0cea1c04685869308665fb481c870705090e76386806507421c042a08c230d121cb43398593315a4afc44387b7107a20cc4998c1d15960e74278865f12fe0f1412984150d46621416c85fd27023064c768c1b0d26558449586548e832ff4565880118351cb66028af90b32528495f43a196ce0e8460844bd8d8e15bc9fd43a198421c340328c1d0742163c2cc865b09e221ca22ec83d101e103c94b84b7097a1174b27470d8a82301a1e3c3bb078e61fa385d3810bfe3362372c6dd0dc313ac63946dd8a0e165432b91ee8a835c3c2a046b38b1e2e721c7c38f155d1ac62c68c628cc31d1c38e45518b1e30822a0c5411821))) (q (ReplayFast.packedGroup 6 0x4d6643827118b9028601183c910fa1d5443d879b03ce01941c983032f8e4ee40b4924b031606340918125014204d4aca974d0c9205641d8413590f61e6c0b4818d014221f43aa87530b2e06540d581a70b6a16dc8638e5d1f723f0421e833d0dd604d41f18c690f16088c464415986060f24aca932f02b211c49d2827d1a71056639c833d0dda0f8c48c82d9031e0a6413e833a807f25749a9402bae1e008e0158b9f005632b401181e700ca00ac31f839302b208142cb937919da1d14673803f0b2a083c631403f99ce26a467682891682161401f83c12e4619dc277836719c108160118065005618fc10281590b2a1d142718239218d08160f3802300ca00ac31f8205287e21ec3a985b709d21e6c0ac8393047a008c1d8815908d60194015863f040a50fc43d87530b6a15ac171874504da4b64be382e704ae2312173c4d5032a270a136c63f287e21ec3a985b7191a13c4673425784ae069211cc1952f8d0816015802319d907960ca81a715dd056601181e700ca00ac31f8393075605649bc8bed19da50fc43892392c762d040f2859511c107961d582e30e8a0e7c704956482b3079c01183ab00ca00ac31f839319da50fc43d87530b6a16dc2b88159095207942ca91a92106067c0ca819b1e42405c7ec80e52a6907960f3802300ca00ac676863f287e21c491c81e507560e4c3a28b41211258eca878bf905be44ea0f2c1e70046019401583ab072633b431f943f10f61d4c0ac85b70b6a117c274930701b612a42b883ab0e8a4224793819503360394564415987261d140ac402b83ca00ac5c641e583ce008c032802b0d6607941cd899517310796011802b173907661c0839b16c100ae0f3802300ca0e4c01583b103b2165444981e5210612a4a4a8eb1040a166c260420587263ac48418dfd1bfe46a40cf819503363c8480b8fd912720ea47c8814727b9076601581e7004601940ec85970b362f645568977195648844158871165a48e414489230409076601181e700560ec41c9806503b208e42c7943f10f61d4c3cd85b709d208f64b092f1252605a43208653031a028425184a10a4e489a11cc1e70046019401583b103b20e4c7f987450d6907661c981d90b1e50fc4389207247264a45ee858f072626545f441d987261d148d79089034246541db8bea8057008c032802b112607642cd8cab18a216543a29955041f431c14288bc83b3008c032802b03b2093444985950e8a138c8638195258100ae0ec824d0e0a079c01180650cee083c2cd8aad1956384c01592650d962cb4652995507721392107c1e700460e4c33b846b03b209343828745041e384c136802b24ca08e4a1f8871240e2c4c99383b9166108e659a98c51989083e0f3802300ca0e4c33b846b03b2093438286d7047208f4173802b24ca1a0c39288830ea209cc36b83c1060633a41078ce485cf079c011874507260764136c24d0b52056486592c104af096c0b88191031e57747a18fef1f62589c3c3876730123b3c146981504ad08e61c9858f0e22268cc62850d1c2d07660f3802307560e4c03281d90b2a224c47041e58b5213d20ecc1e70726079c01183ab00ca1d148448e091c0e0564ab2950f2276076465382df16590766844859b235e06848ca83b9076e032c70b8995161d05662d481588047008c00f417f80ce3912078c6d3047903661dc83b715fd024e367834306020edc1af408980d601a41aa8bb2804702245cf808919ce079c1c98089012603640118b412eea19c2011c0d903ce02240498b41004603c49bc859705be26a41c983c106065fcc1df8bd902fe1f9c1f1833d0b2606949d2906082ff197c16f86810f6e20cc13697290d42075cc508cd881e34de422f89a9168219cc1c985890b5a62b4390936517b21d1c32f83672a0233841d9976506064ee40788cd88047079c04480d916820b7c339809326ca56e42c98747074a0bd4574817f08be0d9c670976519b20f04181802282ff16a4646906309e205fc8ac40d983ce022404980d9078a26a40ec859703ca4de20eccc6309ee1ac41e283930b6e20943cc97f3292e0f6cbd240d983ce022404995b9074a164c08b93790e02323457484f10cfe0b8432f86a310ae1d4c2dc856b03b208e2044c089171a02245cc80891722079c06c82e685d70e94adc42e7b196221c419867d1606631416f837b30ea56e45ba40d98112079c06c8092822f19cc01540d9878a632c44388330cfa5fcc55a82e10cbe61d43518b7509e219cc0158b8081130224653808903ce0e4c04980d90b2e2ab44bb8117165a0f140f2d2a72fe60efa08bc3b905be0f7c3f487e7194a1a441e097f310822f8206cc0930112079c48080d9165a0f14219867d2fe6314408b8ade81b3079c4808089165a036404981d9878a5fcc181936503b21d1a08bc66b05c2028e27b85b28113079c1c980930dae166c0448117034a028c59e8c5d07825fcc1a68ae68147166c1e281690d5e267462e97f32e7e2b9c0519205064e1e5c2d49207138e4c9c66d41178dae079c04980d9022e4d94adc8593315a1d1c1b281e505ea2cf41dc85dd22810796adc836906ca164cc5681d8822f19cc2c48721074a0d941b4936515ce1d1c0ec8b3d0772160c904980e8113079c1c9859b0126632c480888911161d4c3aa81e5022e05cc17384ed0b6e253c59084f112e6) (q (ReplayFast.packedGroup 6 0x129a00ec1c504b606fc19481d51eb60a344ef86650472546400e866513be011426382a905be04940c281b1278a49ac14581e4847343247b290ab209e0494b1641f3ab2a5c3c1e7974d210a41ec15198b92a3213e477882b1055a412473c847e8397008cb8783cf037a06ec9779271114607ca0e3c1e70046062c067806500560e4c0adc9132f121cf438183cf2e1e4cbcaca815b2a86191c0c8818f175a034c10f950f02fe1bb4375934f270201ec07a80fd286e10a425184010a4e4f144b19227064252cc15283ab086a071ca8c85af221a3c7c1589190838f37743f583d51551056e1e795432b2a4cbcbc48703038e056c0778197038601f4384415b8c8e1924069817f0382055c0e180f501fa50dca92815b0802258c9e241c78c8e034c9a7816306a201ec07a80fd286e2ec4a9283232789033e01581c7019e034e31d864b000e22841fc9436819f079c011818b038e05fc0cd819f032a1ccc39785a70b2e1cf4032802b07261c0c10f80cf0672328c944892b01a6543c07d82292a7d034e9448335043e05fc10780d32d62072a069c6bf19460ce4af380d3061a08e45558bd305a609546b090450f2908e62c7943f10f61d4c2da856b0dee14dcae485fd07f2246c7b68b1b1be1033e0e3819503ce00ac011818b0e7a1cbc399817f041e4bc40cd819f0b4e019438186eb269e0d449c0807b01ea03ec03882391166033c0ccc199059908e61c9823d1556163c11c8c410c9e167a11cc51908460db411c423d9ef63a540bb900684732aaca1f8aa519a62fa400a8ae684475684119866f11f5087e0ae93dc839705fc0e596d92a163a0c50641cb8cee1bdc0e595c905f2092c102865483970a6c14a81cb05f25bb429b420f87560ec4b7899210d7a0c2c68941c78046062c399872f03ce1cf401583930e06083c5d982190756364405481c711464f7481c8339066a01fc03e94812cba1bdc106926f1fbd0866be381a710d9083e011818b0e661cbc0f3802b08d60e4c38186ed0dd60d441a99381041e364484393dd1eae049424781f7309606046a2849b092e5954aac96032b92327483e82f9206622cc0e7821f252a3c4c10c8ac7124107de37690810dd6421c2208d91317204740d581a703de05d47788fbd2066023cb13821f03ee39da107c35303161bb419e80230e661cbc2d3859703ce1cf4032802b07261c0c1d583b11162258418197c705da112412692b1040a489c0d3833b0392341416c83e30fca1f8c3a882731956337c1f08c8a840b1ddc243977b0a75079682c8ef32096414454141c78f5a5c041178d4531725fb4ba981ea8317008ca86802310be079c1c98703079e3c6c321818b018e0654a87946d0756465489d901907ae45d49a7816301ea4f740c6c9311f2d062e01183cf03ce00ac23583930e46062c844909707560ec41ab83032f8e096c9dc84690356069c7b48efd1f8a589c3c687870f861d9c1de9809055a3a14143906683174d94015c02b003d0566b2a884281e331742758c86814302840e38134814313a448c8717210a16bc840402b83ce00ac0c580f10142141c1d081e5329205648c040a181e210cc0c5802b03ce02841c98507074204d4ca4982702b30d0c6544135a1661c5c83f40f1831600ac0f38023026a141c0ac952932920814a868597034203c4626918123720f5c42f950f22b9056628390b9189a0d0c2b790791dd6430209ac18b0056079c05083930046141c0ac85970e6604d40cd952932920814078818d189a1c5c1d18d2b1fae1524a878bb523322f4c21442058a0e16343578c4718be13c41a1856f22f50636ca495290a0e0e4c0788c4d074645f48da8fe70a920f5c8ee91572a1e2ed4304971d085104d62838393026a081438b907f031a420209ac39300063bac3578ce3068604d2102c507040a16343578c4718be13c42b790b0840b141c85990bb031b15bc62641598056008c050818b03ce0e4c00c99490a0e0e4c1e797892a86543c1028159031a0d0c38b8c4d1a5508162c686af188e317c25e8c5a831b056413283430b32322200cc0230a0e079c1e79789031a1c5cba6908520fe41ec00c9518831b246416a80031dd6352417d86af0c51062e01580a10046031c39e818d0316079628383a12171063639e83d30e360f24a1a418b83ce008c01580a10e7a543439e80c70a0e42e442f83cf212e062c59283b5163e48d4595418b8e7a0f3c99d80c71b46489ca4585210a32069c21593f882b304d4a94828502b21c5c8b898a322dd05668c291830b5e45f209ac66320d1028601580650a0e079c1c985951126028409a83ab233a1b84645413580ca079c0158893014204d42cb85950a0e008c1e4815918ae33141d08c810cba19fc8f890b30b661cbc0cf82d905be4a9459a41598142019444985950056141c64586e123e21d24032802b1126028409a859500460f2418197c72772492c0ca81a7218e3ee437681e5281614ea09accab321e1b9464540a180ca224c2ca802b0a0e079c1c98023287e21c443d92390ea602841d5919d21062c941d0963b02b2165c0ca819f033616d409a90171e423f642b884f109fa54d20acd1a92f125462050c065112650fc2ca802b0a0e05641d091f101421d220acc065112650fc43b88210b2a00ac28381e7241a0564626874923e105660328893287e165401585070141) (ReplayFast.packedGroup 6 0x141c0a9854103ce04d4ca487330e5e1c0c07b8dfb0e26087c019415396e62e1a019cd2b1f1e405407d81772ef23aba015c07100ba007401981952b7200ac2e285c303ba0d72015c0710e2e007c0d381950ce6008c02e87330e5e1c0cb6a97ed002e3cbc0ac8369003a008c0f395eb27763bac01581b12642112419d8153093a0b0c5f781c90402189cba28aa318d23094671403380e2008c39995b900661af4326810b2bfd00ce03881e700461c0c00e801f0e5e1ccc02e95b90e2e19cc2d3815500660744abe8073114606f20e8cb991736000c49241bd8e064a24c2597f11f720cd41d383051fbe24ac13f88ac8067008c399984b00e21c5c339805d0e5e1c0caf593bb1dd606c401987a3027e0c8c1949655249a34ec08a415580e2008c397873300ba56e438b86730b4e65240cd817f0e063ee419a92891fbe0e9c182892b04f609fc13b8f0f02aa1b9a07bc01d210654a45cd91a4819f14c425040718e92017601185a70b2e079c00f801d0e7a1acc5ce839b00ba04ac43986670cb62df202ec1e7003a008c39e8b9d073601c4399805d04320eaa02ec1e7003e033c01187030e5e01c439980a9003a1cf435990831b22017473b906908d6086407b81ab034e0564c5c8e5d1de23ef419c866f0cee1254cc880e1029608a417a862120fa40cc17e8bd327ba08745798921128d03de01187330e0601c40f3801f019e364439e801d0d66420c9448bb30e5e02a402e8d4511464f7465183392fe2188468e948080bb03dc02e9558833313ec11e83d7061d033e011801d019e000c5cc40cf80461ccc0cd80711946079c0bf8335060e24ac35f870301a6087c39e801d043207643978195041e244c37b95c90a6e14d424a84070812100432a86231ae20c54127950f014208f2038c01f0046007439e86b30b4e01c406785070b2a42cc095cb731731033e00f80230e5e1ccc39e86ed0dd60d441a98071019e497c0d3833d003a1acc0f3870327021ddc095837b07560ec4181836b0cee4ac419d8205250a0a6416c83e30fc606363a88553173904ae92f807106a21bb4011873d0e66079c00e8703091e07647ab908102a207da067c46b003a1acc0f380230e06612cbe3820f03b236447fb90812106421c9ee84411a8a3d5caac8497193a041c0a8907d206604ac2e787810fe60ffa038c01f0046007439e86b30e06079c0ca934f2f8e03d40ec83ab00e216546fe8eb1202e087c0bb8f9080e3008c39e801d032a079c9a780f52f8e07641d580fb02fe067c1a886eb0e661cbc38180d300e2087c11e40718e064e0403880a119ba22cc0cc40a195462e6200ec023019e0074a86402babd64eecbf3401d83ce008c015801d019e06f400f81d103ca1c5c125818d07260f3cb8795952f12151405082d504710286050853b163a091ca848e8d124a0f5c605424babd65c3caca8239858623620f2c1d12b7200aa0e8c0cf003a608c01141c781fa54920dec0cf004654340c680cf003a008c1e7970f304606f478485c0831b008c1e78023019e550c489818d003a00acaca9823175a055c0e180f501fa164ca92418d819e00740f38393004657ac9dd83cf2e1e1ce403298231dd6652428780a082b31c0c42e81d080671c5c2d3850f055e01cc4188b5301d61cbc1e7801f2fe23c4cb2282a128aa0924bb182cf04b60a3493b84851db224a401c82bf214a00cc594814707f5033e06781e7004600ac1c9818d02b2069c0e381e526ca321484441e5838e079c011839300560074067818d02b2069c2d387030e5e41dc0f2924b00ee08e43398593058630fc68897ed1e5e14a424f423983ce008c1c9802b003a033c0c68159034e071c642907683cb41dc3818c850ce6164c02a81d19f725fb20e3c1e700460e4c015801d019e06340ac81a70356169caf593bb1dd6497c0e3933b08524fa428790af27f231247e28f691dfa42e4a0180e51119071e0f38023072600ac00e80cf031a056492f8eeb0eee02249dd95eb034e06ac72e85a708d61c0c3979077038e19cc2c982c30a6a5b5428793010a76364c6ed97ed093a199417c8153002e388c852833b0baa10249f482f50392051c634829124c61a7498b8ce3269a1e2c57893bf2c4e39b20e3c01d0e91063639983c9038d056606781e700560e4c0ac936521125f1c1d54159831a033cc258023003e169c00e802b0e06079c397815911465fc483b820f0ce6164c0e88f132c8a51540858287090640e431489272b810746456846108c635c20acc70303a2083c33980730b26177c02a83432afa338c5a9800307ae05645ca41d18726364405487ad1a8a06041178283193655620c6c0cf03ce008c00e802b072606c40c6946d038f4d9422a41b1abd6228c0af90a70ba90636011872f003a3bacaf580cf309600ac3818777031a083c33980730b260454242853a831b007483b802a819f008c00e802b03360684067418b9f1640440bb8eaa830b063480c40cf92266524a94870301a6087c0674125a2de0f5c8c840cf866a0ce40e8890b1f324c0200ec0cf0056071c011978903ce062c39e806507261c0c1e7970f265e5654aa186490c8e190c0e58545023a07cc1d583b106d24bd4224802f0856011400e994504fa4f049118ac52a32049414396fb25d20fbc37b412589620ab4680401d8dd60072022c6430c8e49c4b6b88ad278a))))) (q (q (q (ReplayFast.packedGroup 6 0x640ca81ad001600743a387450e2e168c2c480d90256141c09180d3026902deadc87448143002c00c801d0e8e1d1438987010b46162405081b30342036409585070a2e15ec066856501da02ec085811327ba4f7c03f80770dee02dcbbc80290bda1092076c1590269036600e87450e2e56e2050c00b003200743a287170e02168c2c480a1114614b428b95b90aca04ac2838141036e59bc066d0d50269028600c801d0e8e1d1438085a3028a028428b857b09b6490c47685650eee4f1406686470201028600c95b300160284069cb6707022d62050c019028a00743a287130e2e1c043a385a3014201cc0db8d91092e121cb2280ed011a49c415d955504922204975818d0ab1028623580192b660514005801d0e8e1b6c3a287130e2e1c042d1817f12262ed40cf80d316ce028407a950b099a125c248934f0dee4ee419c8d2b0d7e15940ad87952de61c242e583e5054205f409290131f1a3f548b4810704425a9a050c199014203f449d40d381a62ed4489817f028a543c42498d7057a168412482c11fbd0286187823d03321bb4375893b01420364a8282cd250e046497340d981b22d8c583851b17750286a1b81d3094e3a0c16980a0831b1bac9fa94b282fb3c34803912f1f96452c0be4125824a0f5c21e900f1fa245ac78b817d8b7a0ff20adc6e90be24b9a0a9c391084a1114943822d0c4a357a08cc20719ba2512005c01d0e8a1c5c2c4811902b60f0400c801d07661d14adc85a30b2e05f400c801d0e8e15ec28b81b30aca06840da87452b721c042d183cb02a61bdc5db8b8b0d82051ca40832b001505f61c9838717862f345e48bc717822a6c97c400b8a0e2b1c7788fbd2092002c82b416d8d1a27ea0a9c70102a659aa0adc019003a1d1c2bd8517023206cc2b285a30e8a1c5cadc870124861ddc227966b0ded05667fc81791ebd046600c95b30231048e51584db0af656e428b924302aa0bcc09183ed1ac505562bd85171ade05cc2804123845656d40394119803200743a3857b0e8a1c5cadc85170e26168c0a292e702aa06541c8811924be1bdcb7983388233145c2bd92e70a7a490c22786f706a60d4408c8393070e2f1208cc5071eae3ef48409281024604620aac7010032145c476814509b615ecadc85a302aa191c32186c1060e0334921821f27ba4f7c0db807706720b2c04b40cd860e110c227928707da2d4437b895f25520d4449d940f015e0334b5741558e02006428b88ed028a15ecadc85a3020214c40a081b702a64f7403b83530dee1e5419c85e12e8231e404b962f126d054e0858abd1b2105065da821f0b8e0502080c57b24861ddcb54844f250e1bdc19085f681ef0b940ec869e8183145cc33856080e3228c296856280bb30143b58c2880b710f402d40458b5e41fa019c51512822d52015d5df3171008e222850e803f1abc665401d80325c3c1e781452f0e169400f801d3015007e1e797052e1e05142d2807b00f24f3c39a86ed252100761e797052e1e05142d289130e6a65243769767269d006601181e70056007c00c801d079e217c5819097076a2d64a388ab505ea51e2015c02300325434011801f018e65244898019033606840b6401f8032008ca86802b003e008c1d583c900320074a368219034e05c49ef8fc501ee3da2015c01f03ce006400e944d1739007e00c80232a1a007c1d5802300320654a36401f8032008ca8681e7003a00640118195034252240ec8b59232a0ed442f8b028033079c00c838106f600ac00e80232e9a2d6200cc033008a008c39e802b003e0f3cb87801900660114060871700461cf401581e7003e0074038824b03a262ccb8795952f120172038c033008a008c015823b0b8100ce080801f003a150400f8023008a0404142873d3292244c0608717005600741e7970f00e2054c0c788a300661c3a080c0230056011406087170e7a652448983cf2e1e5654038818f02ae00cc0e381c28183008c00f801d018204040608023008a1cf4015801f003a079cca48285079e5c3cbc481532a1e34aa060d5b9008901c61e7817c808b007c00e802303ce01c41d586b307920114015873b2f121d7c33c8b9d02a6030436e4101ae1e141c0a9907e80e3008c00e801f0056011435985952352420c5cc8285000601c2022c02b00460114c11405daa125492022c1e700ba0eac01183b12b8a0f240159789003a007c0aa97c70a8a0c0c97a873b0c8619e432386db2eb219dc126825b0e0617440228f2f038a06fc0ac84e9020211c413e818d173216bc00190711ec2056c81d418da0ea3d9481f815b829e1642080c677065207547ad828d020212842038d1482b32e74359815901832e64a8c82df01810566359818d25f905561d583c9076219dc39d97892a1e4bbc1b4818f049a21b419d981504fa0a6202ec15500ba007c6c880230e0604740159789079e5c3c2a281f282ab00ac00f802302b6608a07bcd81140101760158023304600ac011978900ba072a038d1a50b5e467202ec02b0046056c00f403381ea3c240e18157038100ae00e802303ce00ac1bd839707022d64bce8ab48057008c03885a7003e007401585410a0e054c09a819500e2017400e801f0046169c015850702a615040f381353292609c3998703006638648da8e3107ae087c8ab85d70e1d00ce038805d003a007c01185a70056) (q (ReplayFast.packedGroup 6 0x272c2d180450e02002c29e867501b2351c9d19079012e145c0e6908925ce0a0492e811327ba4d940668531028e25740da832b179640047e290b90362042401c40d9808a19d400582870e3902b60b690b8812f617c8004075874e00cc844405d803256cc02e80ad00320114380800b074e042c0a280971e7606d40d689df2746145c03a40978032051402280ad074e19d412d805d0b461694380800b0a7a025c0d681ab0ca24a8c41689df013a026c35f82990e36089c05b909720ce41e4306822101b20a8417487c10f1204e47e240d98e1249ec97380050196310a04bc019028a011405683a7021619d402e85a30e02002c9d18517039a1b049ee92e700fe01dc0a380d9036e20b404b82cb05922f4c0c040d9836a0cac77d405d803256cc056801900ba06b4798405d815a0e9c14680190b460114005805d164641e40de90b91ed2410c18893650255017602280ad074e042c00c85a30016017479d81b509a22b1c79d85171146042c38080758d824f74195814700e9017600580190b460114268851711461c049b2842100ba1b040db832b101902b600c95b3008a002c844946b006501160c6801902820744072804500320364a8795cf078a5eecaef81730159036607b804503a2039400c95cf01b1039600c81410032168c022800b0a7a0744a8780fb176a06540cf81a10542070c3e8812302ba3e5c7ee8f272346406442a80e503b1038e6ab837081b306240f2408d80160752022c0d90032023402281d10016006429e9175227608840f2818f032662ac0c88fdd232a3e5c79383d710aa0d2407181ff055a1e349da91110f5e579c12d82e883cb002c7038e090032145c0a285632a16059402f8184808b07445da80190b4606540cf819b034203240a0800b024640647ee8f2722ea44ec8ca804502120ab448381d9a45226b20eac3ab01ee42220e8c00b003203640469088824703dca4d812281db610442c81dc80970cb484440399f8a3bf401c804a819b05146c589cb0b4604c481c807f019a03b40db41c59fc23e748e391b9029204140e241c9839245720e7c5c5043d0736380852d0f21072e0cc90888393454c78a914f0ef240320e3c6ed0a3906260c9812483034ef432a40718a2e01c204cc565013214ca0bac1cf2f9d046607a827f1fbe5de2088c5170a7103ce7838b368177228c9a240b7872214b4925810f24be4b9c03f81750672109404d927a80c3228c29695dd27de159a025c0e5118d011607180eb1e39008e840804521090076ad997ec801700740058023039a01843a2804b0e0218ec10f4061839a008c0ae81310222006428b800b003a01843a3857b14b5016e2d7805a815b159c0298948811b56cc07b4073893e24ac7db40238016007400c8073016e008c0468189015a15ec05d873e815b03e445180ad0ace07ec0dc40ad81f2228c2d1925b0159023679f88a30ede023407981fb2dea02b661f81310a3e1592046c8a30372168c61f806127b9008e00e80191e7e01cc00580b70f4603e40c0801d0032008c02681fb2c8a0234b37827f05260a3424180610e8a042c05681152dae1afc4a2955503a904566938560804701cc00580b70f46060400e80190046168cbcc40238e8e1d1438a806101f2141c229802309061bdc0a2876f036e0f2c1928119022903660a08018816f01cc005801d0e8a1c0405b804b039618ec3398c3b13b64f7205bc019003a1d1c3a2870100e6002c38a857b039a228c92f876f0a2e03649a240738016007403980b703b2062205bc073016e002c00e87450096072c380863b0cea30ec31093dc80e702dc005801d00321d1438087470af606bc0e380731146145c9a28d290a6615942d193dd250e057ca40959d0dee132c2d041c7803200743a3857b0e8a1c54380800b039a228c92f8517268a34a406cc0d90a6505b6592816d076e01720d7c287106208dcc5440b78016007400c81c7035e30ec45181892bb2497c92581c90a2e4d142c085a30a661bdc05b844e831311b40c48c6e835f007400c8f3f039a002c00c85170a660fe400381af27be018408941af8392002c00c85170a660fe400381cd114615949a285a3250e136c0e3801d0dee567422786191c1a044c36094f1035e1d1418487152e91071e00e800b03a2071c0ecc1810e8a02eeadc957f0175074600e80191e7e002c00e801900c21d143a38715039a228c28b93451a5214cc2b285a327ba110c1f6928700ee057cace86f7081617b42428114839b00743a3800b118200620e3c00b003a071c0e5c745009619d4339973e838f0064047801d0e8a56cc0e341c9803a1d1a0e3c017074d071621f8d7a838303cc0fd41bd89223714b01824713b600940988d06836306c48588439213506c621e8437213906be6828677054a148c6da84a083330e2c342838e831b051400c40af87da02646e0861d2e3637dc0578030801700743a38019001605f60a2934482b717140d741599e16305a0a0d5b3075504d630b840480672af40194125828a52d49514123933222449b941198bf21a6a080c0f324b503b60d381ad0b4656cc19c89cb25ce5fb41c885f3084903660d381ad0b4656cc19c92e72fda034e2f99286819b356419c81f925cd028658881cd0b75002e00c85a3003a1d1438b800b014206b40ca80cd24be492cadc89db02562b445b340cd8142) (ReplayFast.packedGroup 6 0xfe42e18039106203946e78def151500ee00383f90b8637bc540403980421bbc3768017000e0fe42e18b4b1b6e2a32010c7770072008404640398d6e34a401080390eee228c4e540398072364432686bd06ee005c6a8802100721bdc326863b1e060a5a01cc0210dee1bd4326863b1e061c5c01c8613013a357201cc0210dea1c5c3bb86f70c9600ec9c581af007100ee07980eb0eee008437b8f03011e1b6c2e285c71146366c6b48047007614f42a4968b1b2d00863bb815f24961adc0108d28813736246db8cd515c5008604d87772c0a382c01080fb0dd6029207dc7770136581470580211b2218ec38e90d90c9a1af407d40219c16057c35e80210e2e046c23480ff046a1d141e682fa8043057c09880210de22bdc44d409b8eee497c04d40a5a1b2001c2e180a481371adc69487772c0a005c00383f90c9a1af42e18da30dd636dc540960b01360ddc6c88a29147a0e0c1bf8a9102162b8a04dc717013504ae00383f90d761adc2e182311d39048e00385c31a4636b45a68e028237193431d96051ab904662e487a88227193431d82971aa103ae6cc80eb1b1903ee1bb825881ef436400383f90c9618ec25085c318e236b45288a0b03b6279a047c08f15ae086c6d540f3800e10dc21c8e2c81cb1adc0289557065224fa06cc2991879034e5568d9e819f1c6c2098782819b1ba46d140b7846665ea056d34f00f657c2052cd891b2234645b68da0811b1bdc6a9924a8077001c01d808d28e5027624895468137057c35e84690e66487204bc96f0e75023e56b8dd0811b05346b440899b2235fc0bc8d5480eb37bc4a18ae280bb001c1fc864b0c7612842ca405780da01acc98404b9b1e052c6b44045a926280201fc551182d00e62ca8677019d00de68c8d9103063552016cbf11a51009603c807d2bd1007613c8594803300140014017803200740be800080170bcc0b9803080030004ca48017001600942798019003a0004012800b005a074200bc0250a5a006400595b3028a000400e802503a200b438085172746012c1d3810b002e59acc88402d828a15ecaf593652cde31f2012c019245a007600c95b3003a00cc012819500160e9c8444025803256cc01c801d001600941d38096804b0064012801d0002002c0af95cd176e1c041d781991c110096022803900164e8c00c95b3003a006400580010a2e4f7c0168021004a00dc1d387010e3a18ec4b340398002605400c95b30016007403a4037803a002c1d781ca803b00640058039003a168c01b800124be00fa01cc0390032007401b81950002497c005804b075605c40aa9242807300dc00580390e0251c4085811d2e7100e600c95b3006e00640059739075603dc08d851f1c0e3824360401d80ba002c00c8001006e497c0ca95b30072015c08586750e020e44af593bb035a02242d18017003a026c4aa808d046a0bec0ad82c1084a023a046c037032a000492f81ad0072002c00c85a52b66015c33a805d002e026c84b85a3053208c40468354811f35bc35f92ea811b4d944ae80ac80bb002c000803724be065401c804a80af0eac0254039803200dc00095b32bd6065400594e726ca075201bc0190b46000400595b3006e015c9a789c500720172030c6bf128a05d4975405d938a03d402e40398af61c0410f803880bb0eac07b8e09043e061202bc037008b6524000403f8af600e6378851726ca490c22792e6806f00640a295b3006e023408587010002002c28b93652cd60c7a01bc00102be0744380810b27b9000600c81450002015c489817f0072064c01b8419327e1c2201bc0190002051402b803903264a8c35f8569024a5b64a8595cf105a62ac5da800b327256cc02287010a7a0e4432884252de6027404d936507a614ac007927b006e017433a871902da00cc8d140398032051402b89130afe05fc00599392b66000402293d300721064c9f8709033a05fc38085172c86158c20d950b2db2259c9868d6d074e198201cc019028a015c489857f176a002cc9c95b300020114380853d0a2e4d941e985630d8200fc01c95cf2a164f240b2852b32ae08440c5873101be03bc5d880370442607419580f30c7a13240a7810510aa231c3c584370eea2eac80f405781a600640008145016e0334ad980450e02002c29e85172c860f4c2b183910a5602940d480610cea042ca3580172fda1b0404784c52172388c851825b20f2012c30681a90656015c06c82811df503665e58d7d16d5034e00c8001028a02dc066800b327256cc022851727a64d942b18391014a0184a3580050a0e338c8659079217205641a1812a819b145caec8562816f00640058145000201140dc8421001600646a380712745025e019818480c3011400580610c1e012a030c365074d00e60e780608003006400580450002244c0cd81950e0256cc2bf821f00720e9c019818526fa525202ec1c5228d00e600c800b008a00040d092a30e02244c0cd857f043e20b4ad981950b461694a359365007e00e4cab816d06c500e633a86bf02fe1c04a85811925ce034c29b400180ba002c00c95b3007201d400c81ad105a08a495186bf2b66194404e98b9035605144e585a3008a1c04005853d0cea51ac00e871b05020b042f780b70e1241e430685f305f654248578c491f8a500c73880df000100e600c95b3001601d402e8019028a))) (q (ReplayFast.packedGroup 6 0x346878776814b170c571800d0b8a27844f889ed0c0252aa04dc10b015901d66d1800d00ea181c0674075809600f400e404b8096368a009c01300ea066c9a889ca80eb01d401e8013013602b204ec7bf13c2380c6de82691a65026e0858d09014a042cadc9772811f071c3bb4075801a005c01e809b001a004ccc98017007a1d2400680e7011d004e31d803d002602dc0ae8075013a1c740068b7b1226070c5da9619032a03bc4c28956816f01d401e809d001a170c2e2801d2c0a66546198da0813b003400b809b8e2e580203ac0cd002602b46eb809b002602b4296800d1696338c5af96052c3201d204dcb4f01590076326863b052e001c1fc85c30135004e00e8013021600342e185c50c3e033c05b4013803a1c5c00680170025007604e8777015a2a3c00686bb0d7a170c2e285c90c3e02dc06790950336065408f801c819f170c2e481f0819b00343a440b7801a193431d8297002e1efc6f38e031b7a52ac13189e0815b003406b409d807a005c008804b801a122201ec00d180100e600680ec804304ac03a40138b86171430f960080230034b00400f801a170c2e2861f16962d7c671400d801e05fc006400f801a0044b6c800e8023004400786f711e601f49a9800c802300349aa800f801e0034ae7800f0042004400383f9082618ec390800d00261ba4326863b0b92542c489829b03d6195c04e4013801e0044009800d02ca1bcc57b81c28043003c00695cf0022003c00680170c9a170c31d85c92a16244c14d81ed01ee14b40104013801a4d4437786ed169618ec00680170c9a170c2e4950b12260a6c0f6808e801f004c00786f680271adc6948013001a1bac0088017000e0fe4325864d0b8618ec9a7935101de03d4a1b829b0232347c0918595018e00e410a8f051c9a34c45b68dba8073004400b864d0d7a038c6a840218022003400b864d0d7a25bc1b8811280271bc4056800c8023003400896d900250046009800d004200e4379950b1abe3864006950b1abe17142e3857b31b6005c321864d2792573c48980ef331e25f416889fd002211cc5298a55205a38aa01cc02100261bb4095800d2a16573c03a40218026170c2e2997b12260032009c00d002603f40108968804b19342e1863b05322b745714021801a004c48988f28027003435b800f0dee1bc46948717302a0172008cde31b960aac6a5400f969e003600788a3001a02dc4e5400f800e0fe400680b71986004c0f18021001e1ba400b85c31b6e284a007c00d016e2052006c0b7000e0fe4012846b004217142e3800d0dd2003c06688a30af60044025803d31b6365a006c013016e6654012800707f200e4209805901f2008431d80170c9a1adc3798f03052e00340b08498819b00e402a40b780421bb46d14039804a02dc24880130c9a18ec14d802100721ba42e485c303e2029201cc0130072193431d8025016e124414d80210b86172437999230a5a18eccca864d0536078c3fe8ab08073004c326863b004a02dc248829b00421bb43778038816f00940098021002e001c1fc85c30b8a17242e380eb1abe14b492198db019e02dc374800f019a078c0f88e8f1dd209e40938103198102de00980210a5a033ccca8017016e0032067c021002e1bb43778b4b2c0a023a05bc5c30b8a02dc37940cd802e0fac6d0408f800e0fe42e18def1519009604780550026170c2e480250042023c0098da30dd20274009863b0e42195a04ec64d0c760a5c00383f90b8637f46f18e471b72661474c402583e207bc0129094811f0084009808f08a2170c2e4809d03e24d7c84a409d8042368c37680130a5a0dca047c0210a5a00846d186e900261bb400b84571416285c50883eb09ee38d2046c26304ce346a01cc11900e9004e010800707f2190c325864d0c7617142e3857b31b6004c01c808f02c2023420980592baa11441438e691a5e591411a997505ea139c16b81b3139502362e285c7004215ecc6d80390c960334362808d02161cf417a8c6d0139010e2e185c91b8500e6047800707f2004c06780430042114468685050af605846d180170d6e00e40858498807300e43a240cf8042010c2288da30dd2001c1fc85c30b9259046e28079011a042c0f58c3c819b004c31d871b011b195c0098d9c8087010c009800707f2104c010857b002e170c2e4808d1b3a033423980cf021607c461e40cf8e8a000c52a40cd804202340098d9d000e0fe4209857b2cde195c4be873d013b16a4069408f80260152046c63b0026001c1fc80ce8087004c00383f90826008431d86e90f49004e010852d002500ee00b8b88802700842bd8017002600e60018a788027004c01c921d0de500e606680208027008400b85c30b8a171c37681670dde04ac01c803b08a2004c2bd939731b610bc02196e10dde04ac37680758c9a18ec14c800707f2170c03a403b80720084377812b0dda005c00383f90c96170c31d85c50b92171c2bd803b31b602345458a8d1b9e2d2cbb5955731665bbc2508c4b1c71023600393991b7d00e601086ef0b8a171c01c857b31b610bc228812b02ce004c9cb86ed002e170c04680438086013c45588a700222bec35287931ac9023601086ef00720234095800707f219342e1863b01b100ee377812b0dda005c01d408d8d76584201cc5c50b8e00842bd98db0dde1bb40958017000e) (q (ReplayFast.packedGroup 6 0x11442268447039101060798fcf001a403401a916102ca03fc02080832d1e5b6406f8ea322ba12bca6195690ee645943c4885501f1010600680f31f9e4034084805300ce454c25a80410f16042c9a7912a80831dd43f896732d2e173407d8ea2801b00d48b0816501fe064478a804122ba12bc0228f830a5a459429780eb0b5a453c03284370a7a15e4006963f1d46454c02984cc808b064478a804122ba12bc647803522c203cc7e780ff02920414465915300a6111cb478ea3297e59ca020c193228e064478a803522c205942cb80f31f9e03fc07e845112d63904041915322120b342a582b1253e237201ac0f31f9e151c07a900d03223c5401a815d1f06215402087870f1645743b38775008e01147514047810e0384b3984a912ba11ac00b80a6806b2ed40bf80f5201a03cc7e78547029a011c07f804f00c6070c2668dd701be3a8c8ae803500b503d60798fcf0a8e03d48ae80b781e63f3c08481370f0e1df40b48bb51bae03dc05b40f58a8e16bc096406380c603cc7e78547029a013c09c878f0ffe375ca918572809f064c8a381911e2a03cc7e785470ad6165c07f8f83020a01048ae80fd01ea020c720804f22120b3415888dc821703cc4838fce8207454c69f84ab033e459a07fc91320cd03ee8ae8247229d03e62968f8281ef40347c1817b04224d7c8b240f59f0610b4228844b088a45848a7915302a20f9c25a854308221fe43be8017025103ce0cb8f1502ae070c0798f83031e40340cd916701be03d407e8ea304224574257994d2cea530c8b2914f0ee614ac3bf916102a253a2079c10d02ae04c2078cd95018903ae235847701d500a601483f120d903b626b940b1e2a323cb6740ebad023a8a05bd4f51f0501fe2978f82808b01fc9af91650b12058c89581571f9e04842b5807701d601142a4915309861db429d4045816e01140bd81870622403489d927321bd03ae2c4856b22ce16aca18806481d31a5c39b4045808a2152027c04f27ad039e2d2806481cb005c53940e39806579c117981a81b31f543a886ab03d1035e00b8a4a81a71cf4a3840d18a2e010a067c5170af623044518564819b10342b592e68187145cadc859300321d2c29a40bd81e213dc2788c468173093c1ec40b7829a0414a7940ad8bfa02aea828a76814b56cc51140018002088a04ec001043d017e000805e813700041f7409780025fb2049c0011fbd023e0009844811b000405c40898002134a042c001249d0206000896680f30004b6a407580025592038c0012ca901b600082ba80d700049ee40698002047202ec0012cd50166000952080af00049e2405580024a22028c00124b9012e000865480870004360403d8e4a4c9c36b8a6c80730edc512400babbe002a01bc071279900ce0008986805b0004913402587720eec50f402182e2055200fc37d0125007634583c6801b11dc00640078796001a00dc2f101a1004e0198d508023122c00d400f87060de2006c0e909fd001e12484b88003003c00880130002003400383f90c9618ec00e87212a165b64a9484a508e6001400f8a54803b004c00796d90002004400383f90826195a008c00f000200f472380110026573c06680130b86172408589132a1607b400e40138002003400383f90b8617142e4801300d6014402980571b3a38446d089af137a27240f6810b1186274a009c001000e0fe40098059001a00946d08021131200b479687be805b001c1fc80251b420084000801300b2010c4e4800d001e104c6a180050b86334a012c00f0a06368a010c00100a9004e0008021006e001c35b8039004a346423c802d002500e601b8021001e00e42398017002500e6000800d0c76195c0858721017a0b54002801f0f7d00de01b8da0804b00943fa4037801e00040108503181e195a012c10b0cad00860008d9c803b000400383f9330a0092009c085001a295a008c0011c91003e3b08001801e0004033934f13b9003e000806900ce01b40068013015a00442c38593002e168c284800e8023000400b80108027003402b805300a2013c35d85c532a6219c6bb8e11130500466c1800d00ae014c02785c30b8a226445788a711561804055400f809a014c64b800d00ae170c2e288af114e22ac44b8601069d000600780012c46004c00780ad0216368c0068cbd05e9003e008800f0c761c74009800d2c11003e000801d0042004438b8dd7001a003c48994c4803b00446d18717021600dc01e85c9003a07ac04080792bf500de010803d00260034b0581fd1b4100862968000802300040568dd700ba0004b0c80ac800300dc50a80370b860044010810b007202240678d1f0246023408580008073042c00685c30b9203d4b5c934f03e2078c5a781dd1bce380c6de8d651b0a098c0bc80a48043004432685c30c76008414d803d019e347c091808d0003033c00680010149008600680c3007a1d2400685c30b8a012a008c0370022042c38b8075007a00842e4891303d600e203ac71702166054681950b001d004601b8013001a190c03a80890022025ca5d4011802200846b38d3502ee36bc6c34089969e00da03ac00d0b8617140618b4f019a012e5a58ce319b6394c3008cd2806f01d404480b7009600dc056810b1a12023c0f1800d0139023e31d808f0e39022603a804b01365ba4044864d0d7a0ddc6a88d90816f) (ReplayFast.packedGroup 6 0x1e7c428882131a2283a04dc67b2b51024e2fe950532e5002e515800a80eb1c8c5c440618e462e24a304055a606228ca184051941e28e44f4887514f5013e3a39240809313c436a859d2621010e170804e8053283c1a18a7a804b11ac09b807502765fcc00b8a7300523c14adc8025176a032402187470e2e01248db91bf0b6246ecae786e9116d012651283b71471010e8e291f509e2010c51140258b260092021c3b71469009600b8a7300520144235813700ea04ecbf98043004a27f433a87011232544c61f806b049214ec2048407091a040c08e80490531014600b846b026e01d409d97f3008600944fe80291e0a6474bf986750e021c6c37486ed00aa027c09e8051186e0a1c21d811c80a304f4a89811313020b34a2b84f9065e191c04d404388d601d409d801700523c148494029829a11ac03a8137002e29cc09d97f30e0216a40a2814b00522ed4064819f2d62010c416833503ea1afc1838305013a17ac973895f14c6051c2788f108087244c5da81450cea1c040b19351269e027407f80612d4a4b9c476808101da0fb4a1b402988d601d42d481450296053409d86750e0206dc02880b3016249c412480932b7256b405a973301f20454021808103820c8420b84032abe4a1c01493ed0e2e0fda049c145105a024c19a4051827611ac03a814d0b5205140db814b026e005c5398051029e20b419a81f516ba1afc2f5811514c628fc0808148829f014409d846b00ea05342d48145036e052c33a8701029e045402188ed02024a1c18380ed0941053e0a286bf06762d740ba976b01aa0182028c13b08d601d40a685a9028a06dc0a58137002e56e495a97f30cea1c04080855b00a2107c4768307020a046c06a871713fa009484b414d82765fcc23580750cea1c041c885a9034e052c0a6882d1ae20cd405880790d7e4b9c2f98152829b497cadc991d26ca1c5c460414b800a56e20a4c4f12b8104ee00b846b00ea04dc17583b31e0a63bcadc837b02760f2c4fe414797ce0edc51f4137802e29fa03ac701026e01d40a3801702925dd409c4149802e28743808075140a1a0452382df2b720e94518963b076a09143ec87bd253607d40a48a990d220acc90b8659152505263808075140a0e94518963b0fb220cc46a8a930b260a9a0a3c13705d604dc00b8a390e0201d44fe8a0f144a61f4486801d0daa165c5c4993f14ed050e5078a2530fa216a0a0c55d25be2a5a09dc88311161f543aa97af143e216c5044139948e28145188aa12fba287209bc017149904d62ba93c282671cf406390b8819719f406540938596024a098c1452f3504b639e871e81b30e0c1da82df27420e0c06c40eb821227f2020c04113f90076180837d003901060758040817303ac05c400b81d6002a095c0eb1f99049e0758d4080c303ac030412381d604d2039c0eb00e5047e075836e823b03ac6f0411b81d65d22049c0eb012504660758132822703ac484410d81d60c72085c0eb12d902060758080821303ac20c410581d6258a081c0eb0d7103fe07584cc81f703ac4a840f981d6251207bc0eb07e903d6075893a81e703ac49640ed81d624aa018c0eb0061020e0758082807f00fc51c400188be1a54381938124460a9c00040eb802e227a06fc67d1a9d035e27891f6819758dc426825e818b1a244d540c18cd20cdc4fe40b78cfe61da053c0470e7a1bd2051c2db13dd027e5e781ba8133176c4fe4087a2ae45642d5915480ff15ac35340718cba1a0416f80a280cf1f6444394c880c7145c380804280b701c40ef40538a2e0262027c2f50019009e39e8a85199a019401395b3144d009e032978713fa009c51d404da836136406040478af6000a022c3b7159d0106998820d24061a4cac68255083e25944b1814317b500beb4287a8801b419c0069167033e068478a9147005e442416682b1006b005c4fe402f805e45840b280f31f9e37b40358017111d00be0069167032a40340798fcf0212053414f80350a7a03cc7e7854922a600348b38195201a067c07f877500822ed40d0802f121616a2020cf150952130ca618c8f22b900be017820b084d00d60069167032a40340798fcf021200d48b081370f161dd40cf8f150082457464781a1228e022c4d682a1008a169409680c509e256cc0658017153d01160069167032a40340798fcf021200d48b081370f0e01048ae812d033e3c543c587750116323c06284eb09525a5c8a9876301da2ed48a7916108460f9417b4041801a459c0ca900d006a02dc8b0403581e63f3c0069167032a403408481a1228e067c78a80ff0ad60594022803509d203f40418e4122120b3415888e911ba16f409d85b90ef62ecc97595b30f1a209c19e82ff123e005c46887a70f8e0d64a7a8213062d00d60069167032a067c022900d034203cc7e780ff22ba00d402985552d1e49a47518041229e11d406b8a0d03a64d94be0809f04b244ea020c55501da14bc3b983e91f0500d60069167033e457464780f31f9e065478a91530392040c218888d00fd00360798fcf01fe00d48b08165001a403408480411e2a0134077898112d6020c8ae9153089a152c8a7966d0fde1e3c09d4041801a403401a916102ca03cc7e780ff008214f42a5915300a6111c4b5968f01be03f4032915d0b5a16648b285770a5a0842020c0bf001a00d48b08041008b)))) (q (q (ReplayFast.packedGroup 6 0x11c8d380650b5e375c8d14047828a00dc0c78157032e011c7cb8e0900bd011ea859019020e3c9c04591af1d6e24c40708a7314d61664078403783364222014c099148100261e180fb243d0016002800914fa29fc51c8061141d00860598a38801300840028a5d00ea00a4004846b0a0e165432b91ef006e0192004c009005211ac0028595008d00de2cc8a6a805301d452e800508d6141c2cb86fb0b2a195c71780e7015651d2004ca7b08d6141c004800514ba01d401080e70df6165c235858b287621e44da80aa8043001453e4009b04600160638a5d00ea0084002804f14e60024301807f14d629cc004860b0cfe5e5442888210abe0fe401485a5006d021ebc389fc805315ac3538029147101fe0638a5d00ea0084002804f001219fc2af83f90e0201fca0281110afa017a03fc005009e01d40638a5d004229cc00480558c0629aa004ca7308b619fc53a8a390cda5afc2c4847b105221a41478a6b0b4a5e1c4fe98d9109e200c00483f90bb217f401b802900fd013e0028021009e290c550803d0e8e51ac4f8404f800a00840278a5d0042001402a8a73010e3c1452e8a730c065e544269207102629c428b865d08b601d4404867f0c16269406684b6810f22fc54940558b12607a002c0c71472015438b87190b1200843808a5d00ea11ac2838a731c7638dc04380a5000a02cca3880b5143a04e428b83430492460402e809325ce010c69080d6816b00e42ce80ab110d029678285a923e9021e53987170b120dec00c950d074615bc06440558042297422d867f00ea11ac51c850714e6031c0528019010e27a433a871b00aa29ac2b785990e9a23f43978599141e29dc90682b910d101562d28054810f19fc052801914e6096c17080b51232244cc6b8086816b6334428882114e602d4064c5a514d502d69068a0e814b02943a3871b27fe19d454989f50abe0b841fc80b4814b1c8c01e80390e8e221c8f8972f0149031e0108a7a814b1c6c9ff867515c50106a0292872569008651c8a5d0082008438d873d14e63c1433f8075014a00e4443880f106656f4c6c9593081a27f42fe80cf14d6566c2ab8a768157116c33f865d100a203c419883f08fa4f0c12e80b6814b0104010871b0e7a29fa020c0a51e0a29cc0528a390b12297422d867f00ea19740208a7f007a00e44438805101e04d423e4041947216240388a728043297433a866d0156279451e85bf018e291c77f8041048608fc50f89fd00421c647f94021815619d44f28a5d0cda28f42df80c7148e3bfc0208243143e11ac03a850701921c042d480d10af606940108c9880831bf422d867f0cba234c9078887109e4afcc779327327628dc1d98041147d032651d91f50e262be48f740c78e7a19d406387a101320032063c73d2a5902ae03a846b0156141c09940ab81561c64389866d0cea18e452e845b0cfe01d432e846b0a0e29cc71d8e372346031c17098cd001a213cbb9920f04c23b22063c9f50b3a19fc4fa8039110e203c41984b730e610342fe85f506c102d62358d372ee64572055c67508d6141c53980ab016727a401e8a7e81571cf4063812d00322562052c0c70e7a01d423585072171011e023805480eb11ac8164061aa0e4a8401c404582123c12021c693041a480c09882d7083e035408240398cfa010c01c8a6b0dae032201cc67d0072011439580610b2e64fa022c3b901d500e6022803900c34b7c53b4049a64e051a022c03d0bc60114c23946131de27f41d983b7016a278c51786170036051407a8bd2808b1c8c7824043ab6629acc658a72807b00f44418044807b01d436b806100864afcc09803d13f9011603a80610149010e021875128321aa41cc87b313264edca83804900ea1b5c03085fd0156197c170867d110e2214445883d1066205c3aa981107be0ee44fe804501660f8c9a1859b00c902ce059822507c502ce21f83e306961f2c3e687cf0f3a4c5c3ad98f704d609040f04045ad8e5414454404380c229ac03080653196221c3de87b70cbe0b8436b859b01be13dc27880b3008627f40228a7d149a045c52e4045808a2892021c06100ca13dc278865f05c2096c33e872305420ee411f93350086538c3a2826f06f656e452640c980724ab2059c0610fc2481c03a80a5b196019203aca6b00c301d4445875501560114030817d2b6628ba030c07511161d5402280610b46029203ac06100ea27f406483b70165032603a89fd00c214f417080f904860dfc33e846e80eb018402485fd01560ee4a308075019229cc1dc865f2a0216b42d780ca819301242fe806107720dfc06494690149032e391825b0542010c3a282f505c215ec899407594ce51a40a0406180c227f4539865f05c2167405b92b728c1018602485fd0cbe0b8433e95052b6629cc2ce84f1016e037c42686d52c6e2f9a024c65f05c21e7c426920700c201d407f88510fee032c05595b3145e281ca328a292d8229cc0248be681ff4afc535407580c2197c170879f109a481c06580b3007b297433e84df00ea00f207cca6b0167042405240618cbe0b843cf8061109a481c4fe83b93026482c0fa87bb0cfa08fc15a94610dfa1ab4c9984b3019602cc064d2df2b662f9a030c84d240e01844fe40b3a5b60292055c0b30db6096c39180ab0e8e010a055c5fd0c0a02aa05ad505028d02ce32f82e10d9e) (q (ReplayFast.packedGroup 6 0x1c5c0238307028a05f400c80ab0cea1c0419e805d06a64f7c78893cd07da4a1c05780b9003e0a6c4fe80cb05b2565c518403380921c0401993d2808f012428385930083012433a87010e3655fc2bd8041187e01ac02340418092018c35f857b25ce0c1c18281450cea1c04020811b00e602c41f6808080830104460805327be5672024c5a302fa011600c801101a900d62d295b3003202ac00889bb002e5e1c4fe8019145e20ec67140278182338a010ca691532103c538401f89be009c2d44011802e28e400f970f002e2974008801f15ea12a400b80a28023004400b80e5145a0084535920d0ade21ac3a980a1144613c42cc85b88043004400b8a2d003e0084b878a2280435e1c01a85a5002e1b6c25480488023005c5398017003e5c3c008802100aa011453586c7146a15bc9fd8a3e808b00840088c1100aa005c539801f0d1e011432f86db0022096cb8786c7180e0144c4b85fd2b4d015600880a48043004400f83570b4a5e1cbea8021067a015461c8b19079e0514997882d0e121a1c09281f525a215ac2f48c3080ab1b6c00b970f0b4a5e1c4fe804981860332010c087003e004400b83cf14821b1c02283850022007c2d297d52e1e5fdc31c824306021b6c32f85d305ba1f2402a8c2f03ae4aa4ba38d21253d004600f80210d1e5fe40728017002215bc53540118db6007c022825b06865fa4010970f002e004402489fc80231b6c00f804504b60d0cbf480210d1e5c3c380809b05aa3524a04997501060bf4a8f8161006a0f440749563015212240f587151bb6501c00884b1011a05aa04dc357008a096c1a183852fe9012629f95868043026c1a1804501ca5fa400f825b2e1e005c36386db00420b8432f88cf00aa01249068869106602dc53140499972012459840218136008436886d3197d008604d80e5002e00849068a6a8043026c1a1804501ca5fa400f825b2e1e0e1418080170d8e1b6c43188610f8a1fec18d87271ab600840568cbb166601263368048815b15bc2a78cdb081e321a04dc343008a5fa4043c017010e007a024c3cf0d2e5e24459810b170652bc101947d0959011600b8a730092011400b89e514d629042b786d306020d5c00b86c7014228d406386030b26026c51e80b510c61f1408640a1ae1e007a024c01f008a005c2d28a4101865c3c0634045802e29e400f970f06fa1b1c1808343002e007cbee89fd2f0e29ac90688630f8a0c640eb831b024215bc00186db008a488c0284045800a1b6c283902d149247b48bd919b27f64eec38b8a531bb6480a00fc017026e02b4ad980ab008a220c3ea801f004e27f40658142803f005c09b86cf015602b4022888510421b8c2b598d10bfa0514ad980490c02007c5148517256a4fd405085628093007c5f34045ab661b3cc0989fd008a009c0249476815b005c51c803b002e29ac00b8a73026e4834430920710264c9c52e801714e604dc367920d10c2481cc0989fd09be29da04dd5bb0dbe562c51e40558da2026a028c01700aa2894bba80d50156034406783430d9e005c4f480510159034605580d119b233ac67388cf2eea2ba2068c0ab15ea005c53a8a7b13d2233c53c405580aa033e00b8a7480ab02ac06a80cf076a034407280172e1e29e44fe8a5d2f0e015206ac01714f5033e06780ab01a3007c09b40cf81560d0c072801714f25f7430589fd2f0e0f440018a6b0ade45dcb9591bc819b03040028e61146500de1d38013006d032e1dc80348193026453f403d94f200f44f440c7800a28ca056c9fd27d602b4ac240c594b228cc01e89e68137181404d40c1800a295a05ac37b2afe004a055c0171471029600b8a4081470004048406d8a0e5424240806c8143168c94340938df229ca048ca4d000a29e2045cf191db60c44780408597125c3c03cc59914b9005600a8594808727941db89e280675734068857b089e00cc9cd4027808604c4901825104aa0c1c4af4021990e16646534019802e283a000c08514fa4d9404c8a7f004e008453d801513d229e40458a6b0ade56e400c83311472283c36388cf2e8629d453b922300021a3caf38078811756e400c8a39280a102450788cf14e9021604c8a7f004229ec53c89e9011629ac28b809110f24e445078275010a29d2048d221141d022e53c802114f61b0c4f48a730116218c3a888b91471008653c89e90042024c53f402180424d944f48a39012200dc02f92d7075900864f48a7901422974010867f0e7a28e45398a7d01220b8427889f90d96283a050c0992e1e29fa04cca7913d2024e01e8a3881230dec1cc95b914f9022e95985e50bfa4e0453a401593d2022c53f859314fa22742c48a39108e0e6443c87b7141e0ec40048a250486005453c8a7501222332004c00900590216204922301420212045c093011629cc2c48a2513d256cc5358099132a29e204cc3991471024e2c98a9d0b2627cc01e8a448117164c53e808b0b121c8c4f48a5d071a0304a4f8871240e042426f8b89264e29da045c9e9018a28e203fc0392542657a03cc5fb2e3e17da03ac85f00bf0bd4006802993fa0264051802880870f2c021405b80f2016a027c1090231011e38b9430806f005c0238f97006e356c7ee4047a1120574704806a806f42240a2818f2032011c0cb8f27006e005c7cb8107234e0544045812902de1dea01bc037235e) (ReplayFast.packedGroup 5 0xc4b7f8255012a00ec2d4801f0d325c3402d842704525d5c45d403b800e0bd4027806f1e6e1bb40114035800e0bd438083031fe600b412994970e2a1c5c01a833306761bb46fa81a7123100d6160820701ee012a019c01d005f1cf401a401d80160ecc0178737000e00749b2932c803b001c17a853d0066002c017801d0766036c27086532e1a001c103812b082a00da00ecb89006600ec00382f50766133c023841d008200740d39497006d011e022800705ea137c2134045800e5bda00ec033000e0bd426f92530c424a0c38084ad06722f5417e98a9056e01ec02584270ce60e4400e8ff30e3234da020c0070c424a0c17a823505fa01ec21383f300822f5401683908083001c0d3832328fe00da01dc0070c424a0c86540339712001c2d48f3723ea4d94049402f800e0bd429e86970d261a64b7b82c70b523cdc2148cff14b9002e0038a39001600f453f400b9472001c4f4800b14e614f453c800305c200ac39e8a7b0ade44fc00386212506423a00ec007003900ae0038074804b00044f3401d818a2952005c00b000e0262005c3cf14fd001ebba8033000e010401d8019002e007405540078796002c1d280068017011c00582490092011433a87010e421c7401580690dd64b3cb9c9459053a27349a8809f0646015c017400b809201040198051004a16a40d6985b08ca002c0294025809201441e5802b00aa068c0228025049219d405580a905de5fcc27c813d053a047430d81ee80ab01441e586750e42009402080330e0206fcc178aad002e02ac054806d216a56e404940518542012402080330cea096c38083a50076006400b8051050e0a04029805503520b14047810f00b901561d2805100a60a04143801700320104019803b004a0a8412d8055058e06fc451805d977a15d40454055809219d4380809680a7012402080330cea1c042d48699012d01460248249008200cc33a870100a216a404481ad30d5014601980ab008200ec01283cb1c650096003804903265fca003c017003200940034049802e006402480258082009453c4049815600cc0208b89042e001c00ec9fd14fe00745124007806629ac05580411712019453f8a25149a0df41db8067101e001c08f8a7726fe2972023c0410066047c2d44041802e011439e936514f20114069873d07a6283c0558a730b12029ca86833d0b2e01043d089fc80835c2c0388a20806b29ec0088a0e8067005c00c801114f615ec0208593008e012403186bf25ce0104055801714e61c040198717017a00d437b844f248602740358ad11daa01f403b83cb05f500d601a95b3002e29cc02480630d7e4b9c01980bd0082))) (q (ReplayFast.packedGroup 4 0x340098a732e1e29e40018005000e000401282e1226a3cdc310928311ed00764fe802905ea510a009c013006d005601b8013076628941e6838313fa00a43089463141d00062c780010039001e00380148043001cc15401f800e00fa00ec0070cad004e00387448023001c53e400d800e0eba005c3b1000f005c0058a0f002200340038a6b0b4a004cb878026802715ec39e80bb0099001e50780110016001cadc9365074e1cf4ad98a6e801b001c064400b8156007400583b30a7a001c009801f0056017c0068021254e16a401690ca804300841708022805b001c02f82a114e61374c0a934f1d9e03f4c1b80ef23ea3d0c53280dc805700ac00fc02f0016001c00f80b300472a7c1db8a2c8043001c02189f4803f00bc005801f13fa0ee453f401f80261d0c017853d00264a9c2d4801f003a002c1d98007060600b4a4b93b90c6e492c011803d0041008e7d18d5b2156063c7f2401f805e1d1a00eca730a7a0212009c53d006600740058a7307661d1c0038621250600d402282f517121c04507806b074e004c0188bd50076007c0118103038e08bc037401f827e283c00386212506011417a83b30e0216a400f80e32e6603cc63693e706461eb201dc0072b724cb2018c0070e8e1884941803500260e9c380806b008a0bd41c898b900d2) (q (ReplayFast.packedGroup 3 0x204443c8833016e2972003c0170021000e00189f8800b005c53c4003872a0e6c5074001947200445398a79144a00040028db3076e00e40018882800b0004512865b00fe04da001c389141d00060028001144a5c3c003858914ba036433f84f113fa5e1c535800300f2003440587512d6a283a006c7030d2e0164231845907a2092425b84bb081a103c05f8a7705ae008400d82092fca048c076812f024d001e0008a2507061ed443c8007001e27f2003c833101e5c3c381824907a21a5cbc3805914d6116403c8a5d0cfe13c450184bf096e17f4a098a76800b5c3c0484001802600540068a2507060074bc38a250706) (ReplayFast.packedGroup 2 0x2e001451c80110002000c507806114fd000e004800b000e000c382801713fa1a5c02c8415116603b2003d70f002e0242001c003000a0b7c0554003800e0394b87800500321b2c00b8681001a007c00184f114b9003600c80170cb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40412 : (runProg 6 (evenMask 217) (s40412,get4 s40412 0) p40412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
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
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h45 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40412 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R Z7306 u16 16) u64 64),(R u1 Z5 1)⟩,⟨(R u91 Z945 91),(R Z4778 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u106 Z1743 106),(R Z5592 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,Z6558,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z173 68),Z3881,(R Z7448 u16 16),(R u68 Z173 68)⟩,⟨Z1113,(R (R Z4883 u78 78) u112 112),Z1113,Z1113⟩,⟨Z1952,Z5723,Z1952,Z1952⟩,⟨(R u53 Z2810 53),(R Z6790 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,(R (R (R Z4282 u45 45) u90 90) u109 109),(R Z7566 u64 64),Z384⟩,⟨(R u57 Z1242 57),(R (R Z5195 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z5855,Z2053,Z2053⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6956,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z662,Z4602,(R Z7722 u64 64),Z662⟩,⟨Z1503,(R (R (R Z5365 u45 45) u90 90) u109 109),Z1503,Z1503⟩,⟨Z2278,Z6246,Z2278,Z2278⟩,⟨Z3417,Z7115,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z7384,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4814 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R (R (R Z5630 u45 45) u96 96) u109 109),Z1808,Z1808⟩,⟨(R Z2714 u120 120),Z6630,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z228,(R (R Z4021 u78 78) u112 112),(R Z7466 u16 16),Z228⟩,⟨Z1129,(R Z4902 u78 78),Z1129,Z1129⟩,⟨Z1973,(R (R (R Z5789 u45 45) u109 109) u112 112),Z1973,Z1973⟩,⟨(R Z2881 u64 64),Z6827,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R Z4394 u112 112),(R Z7632 u64 64),Z440⟩,⟨(R u91 Z1369 91),(R (R Z5250 u45 45) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2163 106),Z5986,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3209 u122 122),Z6997,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4642 u45 45) u109 109),Z7757,(R u79 Z741 79)⟩,⟨Z1519,(R (R Z5397 u90 90) u112 112),Z1519,Z1519⟩,⟨Z2444,(R Z6342 u16 16),Z2444,Z2444⟩,⟨Z3493,Z7152,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R Z7409 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z4834 u78 78) u96 96) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1838 4),(R (R Z5648 u96 96) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6682,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z291,(R Z4162 u112 112),(R (R Z7482 u16 16) u64 64),Z291⟩,⟨Z1162,(R Z5108 u112 112),Z1162,Z1162⟩,⟨Z2007,Z5808,Z2007,Z2007⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6862 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4462 u96 96),Z7656,(R u79 Z532 79)⟩,⟨Z1406,(R (R Z5291 u45 45) u109 109),Z1406,Z1406⟩,⟨Z2191,Z6054,Z2191,Z2191⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7033 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4679 u120 120),(R Z7793 u64 64),(R u79 Z757 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5509 u96 96),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,(R Z7198 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R Z7430 u16 16),(R u4 Z154 4)⟩,⟨Z1084,(R Z4853 u78 78),Z1084,Z1084⟩,⟨(R u117 Z1903 117),(R (R Z5685 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z6733 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4222 u45 45) u109 109),Z7516,(R u4 Z335 4)⟩,⟨Z1197,(R (R (R Z5165 u45 45) u109 109) u112 112),Z1197,Z1197⟩,⟨Z2026,(R (R Z5831 u45 45) u109 109),Z2026,Z2026⟩,⟨(R Z3074 u64 64),Z6910,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4520,(R Z7681 u64 64),(R u68 Z587 68)⟩,⟨Z1472,(R Z5338 u90 90),Z1472,Z1472⟩,⟨(R Z2236 u123 123),Z6145,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3357,(R Z7077 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z888,(R (R Z4752 u78 78) u90 90),(R Z7822 u64 64),Z888⟩,⟨(R (R Z1631 u16 16) u64 64),Z5553,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2611 u122 122),Z6474,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3614,(R Z7264 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,Z7334,(R u1 Z11 1)⟩,⟨Z956,(R (R (R Z4786 u78 78) u90 90) u96 96),Z956,Z956⟩,⟨(R u106 Z1755 106),(R (R Z5601 u96 96) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,(R Z6568 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z180 1),Z3885,(R (R Z7452 u16 16) u64 64),(R u1 Z180 1)⟩,⟨Z1117,(R (R Z4888 u78 78) u112 112),Z1117,Z1117⟩,⟨Z1961,(R (R Z5729 u45 45) u109 109),Z1961,Z1961⟩,⟨(R u53 Z2820 53),Z6796,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4290 u90 90),(R Z7577 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5227 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),Z5861,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3179 u64 64),Z6967,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z672,(R (R (R Z4621 u45 45) u109 109) u112 112),Z7730,Z672⟩,⟨Z1507,(R Z5370 u90 90),Z1507,Z1507⟩,⟨Z2348,(R Z6294 u16 16),Z2348,Z2348⟩,⟨Z3425,Z7126,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7394 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4820 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,(R (R (R Z5634 u96 96) u112 112) u120 120),Z1816,Z1816⟩,⟨(R Z2718 u120 120),Z6646,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z251,(R Z4031 u78 78),(R Z7470 u16 16),Z251⟩,⟨Z1134,(R Z5069 u120 120),Z1134,Z1134⟩,⟨Z1977,(R (R Z5793 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u57 Z2917 57),Z6836,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4414,Z7641,(R Z462 u42 42)⟩,⟨(R u91 Z1375 91),(R Z5261 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2171 106),Z6002,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3234 u64 64),Z7005,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4648 u45 45) u109 109),Z7763,(R u79 Z745 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5402 u90 90) u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6354,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3500,(R Z7162 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R Z7413 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4838 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),(R Z5656 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z6698 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4178,(R Z7486 u16 16),(R Z306 u15 15)⟩,⟨Z1167,(R Z5116 u96 96),Z1167,Z1167⟩,⟨Z2011,(R (R (R Z5818 u45 45) u109 109) u112 112),Z2011,Z2011⟩,⟨(R u57 Z2951 57),(R Z6873 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4470,Z7661,(R u4 Z548 4)⟩,⟨(R Z1415 u27 27),(R Z5297 u112 112),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7052 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z840 65),Z4690,Z7797,(R u65 Z840 65)⟩,⟨(R u79 Z1595 79),(R (R Z5517 u96 96) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z7226 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R Z7434 u16 16),(R u68 Z161 68)⟩,⟨Z1093,(R Z4858 u78 78),Z1093,Z1093⟩,⟨(R Z1919 u109 109),Z5693,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),Z6742,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4228 u112 112),Z7528,(R u4 Z347 4)⟩,⟨Z1203,(R (R Z5171 u45 45) u109 109),Z1203,Z1203⟩,⟨Z2030,(R (R Z5835 u45 45) u109 109),Z2030,Z2030⟩,⟨Z3095,(R Z6932 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z599,(R Z4528 u112 112),Z7688,Z599⟩,⟨Z1479,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1479,Z1479⟩,⟨(R Z2241 u123 123),(R Z6174 u16 16),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3375,(R (R Z7081 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z903,(R (R (R Z4760 u45 45) u78 78) u109 109),Z7833,Z903⟩,⟨(R u1 Z1666 1),(R (R (R Z5562 u45 45) u109 109) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R Z6489 u64 64),Z2635,Z2635⟩,⟨Z3619,Z7281,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7352 u64 64),(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z4792 u78 78) u90 90) u112 112),Z970,Z970⟩,⟨Z1787,(R (R (R Z5617 u45 45) u96 96) u109 109),Z1787,Z1787⟩,⟨Z2690,(R Z6598 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3986 u78 78) u90 90),(R Z7457 u16 16),(R u65 Z207 65)⟩,⟨Z1121,(R Z4892 u78 78),Z1121,Z1121⟩,⟨Z1965,(R (R Z5734 u112 112) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2844 117),Z6809,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4302 u90 90),(R Z7596 u64 64),(R u65 Z421 65)⟩,⟨Z1302,(R Z5235 u96 96),Z1302,Z1302⟩,⟨(R (R Z2082 u112 112) u120 120),Z5954,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3183,Z6978,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4626 u45 45) u109 109),Z7736,(R u79 Z733 79)⟩,⟨Z1511,(R Z5387 u90 90),Z1511,Z1511⟩,⟨Z2368,(R Z6310 u16 16),Z2368,Z2368⟩,⟨Z3441,Z7133,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R Z7400 u16 16),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4825 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R (R Z5639 u96 96) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6658,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,Z4122,(R Z7474 u16 16),Z264⟩,⟨Z1146,(R (R Z5075 u90 90) u96 96),Z1146,Z1146⟩,⟨Z1990,(R Z5797 u112 112),Z1990,Z1990⟩,⟨(R u57 Z2927 57),Z6844,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4438 u45 45) u96 96) u109 109),Z7646,(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1384 91),Z5280,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2180 106),Z6018,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3246,Z7010,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4658 u112 112) u120 120),(R Z7768 u64 64),(R u79 Z749 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5407 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2465,Z6374,Z2465,Z2465⟩,⟨Z3527,(R Z7171 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R Z7421 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4843 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R (R Z5672 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R Z6708 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4192 u90 90),(R Z7500 u64 64),(R u79 Z315 79)⟩,⟨Z1178,(R Z5126 u96 96),Z1178,Z1178⟩,⟨Z2016,(R (R (R Z5822 u45 45) u109 109) u112 112),Z2016,Z2016⟩,⟨(R u57 Z3001 57),(R Z6883 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4486 u112 112),Z7667,(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),(R Z5308 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2215,(R Z6098 u64 64),Z2215,Z2215⟩,⟨Z3331,(R Z7069 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),Z4702,Z7806,(R u65 Z851 65)⟩,⟨(R u79 Z1599 79),(R (R Z5524 u45 45) u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2581,Z6450,Z2581,Z2581⟩,⟨Z3587,Z7238,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R Z7439 u16 16),(R u68 Z165 68)⟩,⟨Z1101,(R Z4875 u78 78),Z1101,Z1101⟩,⟨Z1931,Z5701,Z1931,Z1931⟩,⟨(R u117 Z2786 117),Z6776,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4243,Z7540,(R u68 Z366 68)⟩,⟨Z1211,(R Z5179 u120 120),Z1211,Z1211⟩,⟨Z2038,(R (R Z5839 u112 112) u120 120),Z2038,Z2038⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z6936 u16 16),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4589 u45 45) u109 109),Z7694,(R u79 Z637 79)⟩,⟨Z1495,(R (R Z5351 u90 90) u96 96),Z1495,Z1495⟩,⟨Z2249,Z6202,Z2249,Z2249⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩,⟨⟨(R Z915 u90 90),(R Z4765 u78 78),(R Z7839 u64 64),(R Z915 u90 90)⟩,⟨(R u65 Z1698 65),(R Z5567 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3635,(R Z7292 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R Z7361 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z4796 u78 78) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R (R (R Z5626 u45 45) u96 96) u109 109),Z1796,Z1796⟩,⟨Z2701,Z6614,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z214 65),(R Z4016 u78 78),(R Z7461 u16 16),(R u65 Z214 65)⟩,⟨Z1125,(R Z4897 u78 78),Z1125,Z1125⟩,⟨Z1969,(R Z5743 u120 120),Z1969,Z1969⟩,⟨(R u117 Z2848 117),Z6821,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4370 u96 96),(R Z7611 u64 64),(R u65 Z428 65)⟩,⟨Z1310,(R (R Z5243 u96 96) u120 120),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5970 u16 16),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3204,Z6989,Z3204,Z3204⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4634 u45 45) u109 109) u120 120),Z7748,(R u79 Z737 79)⟩,⟨Z1515,(R (R (R (R Z5393 u45 45) u90 90) u109 109) u120 120),Z1515,Z1515⟩,⟨Z2406,(R Z6326 u16 16),Z2406,Z2406⟩,⟨Z3452,Z7139,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R Z7405 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4830 u45 45) u78 78) u96 96) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R (R Z5643 u96 96) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6670 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z4142,(R (R Z7478 u16 16) u64 64),Z277⟩,⟨Z1157,(R Z5086 u90 90),Z1157,Z1157⟩,⟨Z2000,Z5802,Z2000,Z2000⟩,⟨(R u121 Z2941 121),Z6850,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4443 u96 96) u112 112),Z7650,(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5286 u45 45) u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6034,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3260 u123 123),Z7023,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4672 u112 112),(R Z7786 u64 64),(R u79 Z753 79)⟩,⟨Z1562,(R (R Z5412 u90 90) u120 120),Z1562,Z1562⟩,⟨(R (R Z2479 u16 16) u64 64),Z6386,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3534,(R Z7190 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3832,(R Z7425 u16 16),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R Z4848 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R (R Z5680 u45 45) u109 109) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6718,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z323,Z4210,Z7506,Z323⟩,⟨Z1182,(R (R Z5140 u45 45) u109 109),Z1182,Z1182⟩,⟨Z2022,(R (R Z5827 u45 45) u109 109),Z2022,Z2022⟩,⟨(R u57 Z3013 57),Z6895,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4498 u120 120),Z7675,(R u68 Z580 68)⟩,⟨Z1450,(R (R (R Z5332 u45 45) u90 90) u109 109),Z1450,Z1450⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨Z3351,(R Z7073 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z873,(R Z4714 u120 120),(R Z7816 u64 64),Z873⟩,⟨Z1617,(R Z5535 u112 112),Z1617,Z1617⟩,⟨(R Z2607 u122 122),Z6466,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3594,Z7253,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R (R Z7443 u16 16) u64 64),(R u68 Z169 68)⟩,⟨Z1105,(R (R (R (R Z4879 u45 45) u78 78) u109 109) u120 120),Z1105,Z1105⟩,⟨Z1942,(R Z5718 u112 112),Z1942,Z1942⟩,⟨Z2806,(R Z6784 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R Z4266 u90 90),(R Z7556 u64 64),(R u68 Z373 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5188 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2046,(R (R Z5848 u112 112) u120 120),Z2046,Z2046⟩,⟨(R Z3103 u123 123),(R Z6940 u16 16),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z658,(R Z4593 u112 112),Z7706,Z658⟩,⟨Z1499,(R Z5357 u90 90),Z1499,Z1499⟩,⟨(R u106 Z2270 106),Z6218,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3390,Z7107,Z3390,Z3390⟩⟩,⟨⟨Z940,(R (R Z4771 u78 78) u96 96),(R Z7845 u64 64),Z940⟩,⟨Z1712,(R Z5583 u120 120),Z1712,Z1712⟩,⟨(R Z2663 u123 123),Z6538,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3644,(R Z7301 u16 16),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,Z7310,(R u1 Z7 1)⟩,⟨(R u91 Z948 91),(R Z4781 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1744,(R Z5593 u96 96),Z1744,Z1744⟩,⟨Z2670,Z6562,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z174 68),Z3882,(R Z7449 u16 16),(R u68 Z174 68)⟩,⟨Z1114,(R (R Z4884 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1954,(R (R (R Z5725 u45 45) u109 109) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z6791 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R (R (R Z4283 u45 45) u90 90) u109 109),Z7567,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2056,Z5856,Z2056,Z2056⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z669,Z4604,Z7723,Z669⟩,⟨Z1504,(R (R Z5366 u90 90) u112 112),Z1504,Z1504⟩,⟨(R u106 Z2282 106),Z6262,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3418,(R Z7117 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,Z7385,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4815 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,(R (R (R Z5631 u45 45) u96 96) u109 109),Z1813,Z1813⟩,⟨(R Z2715 u120 120),Z6634,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z248,(R (R Z4023 u78 78) u112 112),(R (R Z7467 u16 16) u64 64),Z248⟩,⟨Z1130,(R Z5057 u90 90),Z1130,Z1130⟩,⟨Z1974,(R (R Z5790 u45 45) u109 109),Z1974,Z1974⟩,⟨(R Z2883 u64 64),(R Z6828 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z446,Z4398,Z7633,Z446⟩,⟨(R u91 Z1370 91),(R Z5251 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2164 106),Z5990,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3211,Z6998,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4644 u45 45) u109 109),(R Z7758 u64 64),(R u79 Z742 79)⟩,⟨Z1520,(R (R Z5398 u90 90) u112 112),Z1520,Z1520⟩,⟨(R u79 Z2445 79),(R (R Z6346 u16 16) u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3495,Z7155,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R (R Z7410 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4835 u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),(R (R Z5649 u96 96) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R Z6686 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4166,(R Z7483 u16 16),(R Z302 u15 15)⟩,⟨Z1163,Z5113,Z1163,Z1163⟩,⟨Z2008,(R Z5811 u120 120),Z2008,Z2008⟩,⟨(R u57 Z2947 57),Z6863,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4465 u96 96),Z7657,(R u91 Z535 91)⟩,⟨Z1407,(R Z5292 u112 112),Z1407,Z1407⟩,⟨Z2194,Z6070,Z2194,Z2194⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7035 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4682,Z7794,(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1592 91),(R Z5510 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,(R Z7200 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R Z7431 u16 16),(R u4 Z157 4)⟩,⟨Z1087,(R Z4854 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R (R Z5686 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6734,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4223 u45 45) u109 109),Z7520,(R u4 Z340 4)⟩,⟨Z1198,(R (R Z5166 u45 45) u109 109),Z1198,Z1198⟩,⟨Z2027,(R (R (R Z5832 u45 45) u109 109) u120 120),Z2027,Z2027⟩,⟨(R Z3075 u64 64),(R Z6916 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4522 u45 45) u109 109),Z7682,(R u68 Z589 68)⟩,⟨Z1474,(R Z5339 u90 90),Z1474,Z1474⟩,⟨(R Z2238 u123 123),Z6158,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3359,(R Z7078 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z890,(R Z4754 u78 78),(R Z7829 u64 64),Z890⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5559 u45 45) u109 109) u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2613,Z6478,Z2613,Z2613⟩,⟨Z3615,(R Z7271 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7337,(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R (R Z4787 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1761,(R (R Z5604 u96 96) u120 120),Z1761,Z1761⟩,⟨Z2677,Z6570,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R Z7453 u16 16),(R u1 Z186 1)⟩,⟨Z1118,(R Z4889 u78 78),Z1118,Z1118⟩,⟨Z1962,(R (R Z5730 u45 45) u109 109),Z1962,Z1962⟩,⟨(R u53 Z2821 53),Z6800,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4291 u90 90),Z7586,(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),(R Z5228 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),(R Z5864 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3180 u64 64),(R Z6970 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R Z4622 u45 45) u109 109) u112 112),(R Z7731 u64 64),(R Z675 u16 16)⟩,⟨Z1508,(R Z5372 u90 90),Z1508,Z1508⟩,⟨Z2362,(R Z6298 u16 16),Z2362,Z2362⟩,⟨Z3427,(R Z7127 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7396 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4821 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,(R (R Z5636 u96 96) u112 112),Z1817,Z1817⟩,⟨(R u53 Z2721 53),(R Z6650 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z253,(R Z4032 u78 78),(R Z7471 u16 16),Z253⟩,⟨Z1135,Z5071,Z1135,Z1135⟩,⟨Z1982,(R (R Z5794 u45 45) u109 109),Z1982,Z1982⟩,⟨(R u57 Z2918 57),(R Z6838 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4422 u96 96),(R Z7642 u64 64),(R Z464 u42 42)⟩,⟨(R u91 Z1378 91),(R Z5264 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2173 106),Z6006,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3235 u64 64),Z7006,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4650 u112 112),(R Z7765 u64 64),(R u79 Z746 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5403 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2455,Z6358,Z2455,Z2455⟩,⟨Z3501,Z7167,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R Z7414 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4840 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z5657,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z6700 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z307 u15 15),Z4182,(R (R Z7487 u16 16) u64 64),(R Z307 u15 15)⟩,⟨Z1174,(R (R (R Z5119 u45 45) u96 96) u109 109),Z1174,Z1174⟩,⟨Z2012,(R (R (R (R Z5819 u45 45) u109 109) u112 112) u120 120),Z2012,Z2012⟩,⟨(R u57 Z2953 57),Z6878,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4478,Z7662,(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),Z5302,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2207,Z6086,Z2207,Z2207⟩,⟨Z3317,(R Z7053 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),Z4692,Z7800,(R u65 Z843 65)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5519 u96 96),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2560,Z6434,Z2560,Z2560⟩,⟨Z3582,Z7228,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3863,(R Z7435 u16 16),(R u68 Z162 68)⟩,⟨Z1097,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1097,Z1097⟩,⟨Z1924,Z5695,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6745,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,Z7529,(R u4 Z353 4)⟩,⟨Z1205,(R (R Z5174 u112 112) u120 120),Z1205,Z1205⟩,⟨Z2032,(R (R Z5836 u45 45) u109 109),Z2032,Z2032⟩,⟨Z3096,(R Z6933 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z605,Z4530,Z7689,Z605⟩,⟨Z1481,(R (R Z5346 u90 90) u96 96),Z1481,Z1481⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4761 u78 78) u112 112),Z7834,(R Z911 u90 90)⟩,⟨(R u1 Z1668 1),(R (R Z5564 u45 45) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2639,(R Z6490 u64 64),Z2639,Z2639⟩,⟨Z3620,(R Z7282 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7353,(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R Z4793 u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R (R Z5618 u96 96) u112 112),Z1788,Z1788⟩,⟨Z2691,Z6602,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3987 u78 78) u90 90),(R Z7458 u16 16),(R u65 Z208 65)⟩,⟨Z1122,(R Z4893 u78 78),Z1122,Z1122⟩,⟨Z1966,(R Z5736 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2845 117),Z6812,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4303 u90 90),Z7601,(R u65 Z422 65)⟩,⟨Z1305,(R Z5236 u96 96),Z1305,Z1305⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z3198,Z6980,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4628 u45 45) u109 109),Z7739,(R u79 Z734 79)⟩,⟨Z1512,(R (R (R (R Z5390 u45 45) u90 90) u109 109) u112 112),Z1512,Z1512⟩,⟨(R u106 Z2391 106),(R Z6314 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3445,Z7134,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3778,(R Z7401 u16 16),Z35⟩,⟨(R u68 Z1012 68),(R (R Z4826 u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R Z5640 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6662,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z270,(R Z4126 u90 90),(R Z7475 u16 16),Z270⟩,⟨Z1151,(R Z5076 u90 90),Z1151,Z1151⟩,⟨Z1992,(R (R Z5798 u112 112) u120 120),Z1992,Z1992⟩,⟨(R u57 Z2928 57),Z6845,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z493,(R (R (R Z4440 u45 45) u96 96) u109 109),Z7647,Z493⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5281 u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6022,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3247,Z7013,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4660 u112 112) u120 120),Z7779,(R u79 Z750 79)⟩,⟨Z1553,(R (R Z5408 u90 90) u120 120),Z1553,Z1553⟩,⟨(R Z2475 u64 64),Z6377,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R Z7172 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R (R Z7422 u16 16) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4844 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R Z5673 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z6710 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4202 u96 96),Z7501,(R u79 Z316 79)⟩,⟨Z1179,(R (R Z5130 u45 45) u109 109),Z1179,Z1179⟩,⟨Z2018,(R (R (R Z5824 u45 45) u109 109) u120 120),Z2018,Z2018⟩,⟨(R u57 Z3002 57),(R Z6886 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4488 u112 112),(R Z7672 u64 64),(R u4 Z566 4)⟩,⟨(R u91 Z1430 91),(R Z5309 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2217,(R Z6100 u64 64),Z2217,Z2217⟩,⟨Z3337,(R Z7070 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),Z4704,(R Z7807 u64 64),(R u65 Z854 65)⟩,⟨Z1607,(R Z5525 u112 112),Z1607,Z1607⟩,⟨Z2582,Z6453,Z2582,Z2582⟩,⟨Z3589,(R Z7247 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R Z7440 u16 16),(R u68 Z166 68)⟩,⟨Z1102,(R (R (R (R Z4876 u45 45) u78 78) u109 109) u112 112),Z1102,Z1102⟩,⟨Z1935,(R Z5703 u120 120),Z1935,Z1935⟩,⟨(R u117 Z2787 117),(R Z6781 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4246,Z7543,(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),Z5182,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2040,(R Z5842 u112 112),Z2040,Z2040⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z6937 u16 16),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4590 u45 45) u109 109),Z7695,(R u79 Z639 79)⟩,⟨Z1496,(R Z5352 u90 90),Z1496,Z1496⟩,⟨(R Z2264 u42 42),Z6206,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3385,Z7092,Z3385,Z3385⟩⟩,⟨⟨(R Z916 u90 90),(R Z4766 u78 78),Z7840,(R Z916 u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5568 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6509,Z2658,Z2658⟩,⟨Z3637,(R Z7295 u16 16),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,Z7367,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z4797 u78 78) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,(R (R (R Z5627 u45 45) u96 96) u109 109),Z1802,Z1802⟩,⟨Z2706,Z6618,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7462 u16 16),(R u65 Z218 65)⟩,⟨Z1126,(R (R Z4898 u78 78) u120 120),Z1126,Z1126⟩,⟨Z1970,Z5746,Z1970,Z1970⟩,⟨(R Z2857 u120 120),Z6823,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4374,Z7619,(R u65 Z430 65)⟩,⟨Z1311,(R Z5245 u96 96),Z1311,Z1311⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5974,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3205 u122 122),(R Z6991 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4635 u45 45) u109 109) u120 120),Z7754,(R u79 Z738 79)⟩,⟨Z1516,(R (R (R Z5394 u45 45) u90 90) u109 109),Z1516,Z1516⟩,⟨Z2407,(R Z6330 u16 16),Z2407,Z2407⟩,⟨Z3456,Z7142,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R Z7406 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1018,Z1018⟩,⟨(R u4 Z1834 4),(R Z5644 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6671 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4146,(R Z7479 u16 16),(R Z279 u78 78)⟩,⟨Z1158,(R Z5087 u90 90),Z1158,Z1158⟩,⟨Z2001,(R Z5803 u120 120),Z2001,Z2001⟩,⟨(R u121 Z2942 121),Z6853,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4446 u96 96),(R Z7651 u64 64),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5287 u45 45) u109 109),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6038,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3263 u123 123),Z7024,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u79 Z754 79),Z4674,Z7788,(R u79 Z754 79)⟩,⟨Z1568,(R (R Z5414 u90 90) u120 120),Z1568,Z1568⟩,⟨(R (R Z2480 u16 16) u64 64),Z6390,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3536,(R Z7191 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3833,(R Z7427 u16 16),(R u4 Z147 4)⟩,⟨Z1076,(R Z4850 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1874 53),(R (R Z5682 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6722,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4218,Z7509,(R u79 Z327 79)⟩,⟨Z1184,(R Z5141 u112 112),Z1184,Z1184⟩,⟨Z2023,(R (R (R Z5828 u45 45) u109 109) u120 120),Z2023,Z2023⟩,⟨Z3052,Z6898,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4502,Z7676,(R u68 Z581 68)⟩,⟨Z1469,(R (R Z5333 u90 90) u112 112),Z1469,Z1469⟩,⟨Z2226,Z6130,Z2226,Z2226⟩,⟨Z3352,(R Z7074 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z882,Z4722,(R Z7817 u64 64),Z882⟩,⟨(R Z1628 u64 64),(R Z5538 u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2608 u122 122),Z6469,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3596,Z7254,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R Z7444 u16 16),(R u68 Z170 68)⟩,⟨Z1107,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1107,Z1107⟩,⟨Z1945,Z5719,Z1945,Z1945⟩,⟨(R u53 Z2807 53),(R Z6785 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4270 u90 90),Z7561,(R u68 Z377 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5189 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2047,(R (R Z5849 u112 112) u120 120),Z2047,Z2047⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6944 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z659,(R Z4595 u112 112),Z7718,Z659⟩,⟨Z1500,(R Z5358 u90 90),Z1500,Z1500⟩,⟨(R u106 Z2271 106),Z6222,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3412,Z7108,Z3412,Z3412⟩⟩,⟨⟨(R Z941 u27 27),(R Z4773 u78 78),(R Z7850 u64 64),(R Z941 u27 27)⟩,⟨(R Z1734 u42 42),(R Z5587 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2665 u123 123),Z6546,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3647,(R Z7303 u16 16),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7323,(R u1 Z8 1)⟩,⟨(R u91 Z952 91),(R Z4783 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1746 106),(R (R Z5594 u96 96) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2671,(R Z6565 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z175,Z3883,(R Z7450 u16 16),Z175⟩,⟨Z1115,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1115,Z1115⟩,⟨Z1957,(R (R Z5727 u45 45) u109 109),Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4284 u45 45) u90 90) u109 109),Z7574,(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5201 u90 90) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2060,(R Z5858 u120 120),Z2060,Z2060⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6964,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z670,(R Z4606 u120 120),Z7727,Z670⟩,⟨Z1505,(R Z5367 u90 90),Z1505,Z1505⟩,⟨(R u106 Z2284 106),Z6286,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3422,Z7118,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,(R (R Z5632 u96 96) u112 112),Z1814,Z1814⟩,⟨Z2716,Z6638,Z2716,Z2716⟩⟩,⟨⟨Z249,(R Z4026 u78 78),(R Z7468 u16 16),Z249⟩,⟨Z1131,(R (R Z5065 u45 45) u109 109),Z1131,Z1131⟩,⟨Z1975,(R (R Z5791 u45 45) u109 109),Z1975,Z1975⟩,⟨(R Z2885 u64 64),Z6829,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z452,(R Z4406 u120 120),Z7637,Z452⟩,⟨(R u91 Z1372 91),(R Z5254 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2166 106),Z5994,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3232 u64 64),Z6999,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4646 u45 45) u109 109),Z7759,(R u79 Z743 79)⟩,⟨Z1535,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1535,Z1535⟩,⟨(R u79 Z2446 79),(R (R Z6348 u16 16) u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3496,Z7159,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R Z7411 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4836 u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5654,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6690,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4174 u120 120),(R Z7484 u16 16),(R Z303 u15 15)⟩,⟨Z1164,Z5114,Z1164,Z1164⟩,⟨Z2009,(R Z5812 u120 120),Z2009,Z2009⟩,⟨(R u57 Z2948 57),Z6870,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4466 u96 96),Z7658,(R u91 (R u79 Z538 79) 91)⟩,⟨Z1409,(R (R Z5294 u112 112) u120 120),Z1409,Z1409⟩,⟨Z2195,Z6074,Z2195,Z2195⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7036 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z811,Z4683,(R Z7795 u64 64),Z811⟩,⟨(R u79 Z1593 79),(R (R (R Z5513 u45 45) u96 96) u109 109),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,(R (R Z7201 u16 16) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R Z7432 u16 16),(R u4 Z158 4)⟩,⟨Z1088,(R (R Z4855 u78 78) u120 120),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5687 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z6738,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4224 u45 45) u109 109),Z7522,(R u4 Z341 4)⟩,⟨Z1200,(R (R Z5167 u45 45) u109 109),Z1200,Z1200⟩,⟨Z2028,(R (R (R Z5833 u45 45) u109 109) u120 120),Z2028,Z2028⟩,⟨(R Z3077 u64 64),Z6919,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4524 u45 45) u109 109),(R Z7684 u64 64),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5341 u90 90) u96 96),Z1476,Z1476⟩,⟨(R Z2239 u123 123),Z6162,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3372,(R Z7079 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z894,(R (R Z4755 u78 78) u96 96),(R Z7831 u64 64),Z894⟩,⟨Z1659,(R (R Z5560 u45 45) u109 109),Z1659,Z1659⟩,⟨Z2623,Z6482,Z2623,Z2623⟩,⟨Z3616,Z7275,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3683,(R Z7342 u64 64),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R (R Z4788 u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,(R Z5606 u96 96),Z1765,Z1765⟩,⟨Z2679,Z6577,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3967,(R Z7455 u16 16),(R u65 Z202 65)⟩,⟨Z1119,(R (R Z4890 u78 78) u120 120),Z1119,Z1119⟩,⟨Z1963,(R (R Z5731 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z6803,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4294 u90 90),Z7592,(R u65 Z415 65)⟩,⟨Z1299,(R Z5231 u120 120),Z1299,Z1299⟩,⟨(R (R Z2080 u112 112) u120 120),Z5866,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3181 u64 64),Z6972,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z676 u16 16),(R (R (R Z4623 u45 45) u109 109) u112 112),Z7733,(R Z676 u16 16)⟩,⟨Z1509,(R (R (R Z5382 u45 45) u90 90) u109 109),Z1509,Z1509⟩,⟨Z2363,(R Z6302 u16 16),Z2363,Z2363⟩,⟨Z3428,Z7128,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7397 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z4822 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R (R Z5637 u96 96) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z6654,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,(R (R Z4034 u78 78) u120 120),(R Z7472 u16 16),Z254⟩,⟨Z1137,Z5072,Z1137,Z1137⟩,⟨Z1984,(R (R Z5795 u45 45) u109 109),Z1984,Z1984⟩,⟨(R u57 Z2920 57),Z6839,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4426 u96 96),Z7643,(R Z466 u42 42)⟩,⟨(R u91 Z1379 91),(R (R Z5277 u45 45) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2175 106),Z6010,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3237,(R Z7008 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z747 79),(R Z4654 u112 112),Z7766,(R u79 Z747 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5404 u90 90) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2456,Z6362,Z2456,Z2456⟩,⟨Z3503,(R Z7169 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R Z7417 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5660,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6702,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z309 79),Z4186,(R (R Z7488 u16 16) u64 64),(R u79 Z309 79)⟩,⟨Z1176,(R (R Z5120 u96 96) u112 112),Z1176,Z1176⟩,⟨Z2013,(R (R (R Z5820 u45 45) u109 109) u112 112),Z2013,Z2013⟩,⟨(R u57 Z2955 57),(R Z6880 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4482 u45 45) u109 109),Z7663,(R u4 Z555 4)⟩,⟨(R Z1419 u27 27),(R Z5303 u120 120),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨Z3319,Z7065,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z4694 u120 120),Z7801,(R u65 Z845 65)⟩,⟨(R u91 Z1597 91),(R Z5520 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2575,Z6442,Z2575,Z2575⟩,⟨Z3585,Z7232,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R Z7436 u16 16),(R u68 Z163 68)⟩,⟨Z1098,(R Z4871 u78 78),Z1098,Z1098⟩,⟨Z1925,Z5697,Z1925,Z1925⟩,⟨(R u117 Z2784 117),(R Z6749 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R Z7530 u64 64),(R u68 Z361 68)⟩,⟨Z1208,(R Z5176 u112 112),Z1208,Z1208⟩,⟨Z2033,(R (R Z5837 u45 45) u109 109),Z2033,Z2033⟩,⟨Z3097,(R Z6934 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z607,(R Z4538 u120 120),Z7691,Z607⟩,⟨Z1485,(R (R (R Z5348 u90 90) u96 96) u120 120),Z1485,Z1485⟩,⟨Z2247,Z6182,Z2247,Z2247⟩,⟨Z3380,Z7085,Z3380,Z3380⟩⟩,⟨⟨Z913,(R Z4763 u78 78),(R Z7836 u64 64),Z913⟩,⟨(R u65 Z1689 65),(R (R Z5565 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6492 u64 64),Z2645,Z2645⟩,⟨Z3632,(R Z7289 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7356,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z4794 u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z5624 u96 96),Z1789,Z1789⟩,⟨Z2694,Z6606,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3988 u78 78) u90 90),(R Z7459 u16 16),(R u65 Z212 65)⟩,⟨Z1123,(R (R Z4894 u78 78) u120 120),Z1123,Z1123⟩,⟨Z1967,(R Z5737 u112 112),Z1967,Z1967⟩,⟨(R u117 Z2846 117),Z6819,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4306 u90 90),(R Z7604 u64 64),(R u65 Z424 65)⟩,⟨Z1308,(R (R (R Z5239 u45 45) u96 96) u109 109),Z1308,Z1308⟩,⟨(R u57 Z2097 57),Z5962,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3199,(R Z6981 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4630 u45 45) u109 109),(R Z7740 u64 64),(R u79 Z735 79)⟩,⟨Z1513,(R (R (R Z5391 u45 45) u90 90) u109 109),Z1513,Z1513⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6318 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3446,Z7135,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R Z7402 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4827 u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R Z5641 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6666,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4134,(R Z7476 u16 16),(R Z275 u78 78)⟩,⟨Z1153,(R (R (R Z5080 u45 45) u90 90) u109 109),Z1153,Z1153⟩,⟨Z1995,(R Z5800 u112 112),Z1995,Z1995⟩,⟨(R u57 Z2929 57),Z6846,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4441 u96 96) u112 112),Z7648,(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5283,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6026 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R Z3258 u123 123),(R Z7015 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4666 u112 112),Z7783,(R u79 Z751 79)⟩,⟨Z1555,(R Z5409 u90 90),Z1555,Z1555⟩,⟨(R (R Z2477 u16 16) u64 64),Z6379,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3530,(R Z7188 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R Z7423 u16 16),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5676 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6712 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4206,Z7502,(R u79 Z321 79)⟩,⟨Z1180,(R Z5131 u112 112),Z1180,Z1180⟩,⟨Z2020,(R (R Z5825 u45 45) u109 109),Z2020,Z2020⟩,⟨(R u57 Z3010 57),Z6888,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4490,Z7673,(R u68 Z574 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5327 u90 90) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2220,(R Z6110 u16 16),Z2220,Z2220⟩,⟨Z3339,(R Z7071 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z859,Z4706,Z7812,Z859⟩,⟨Z1608,(R Z5528 u120 120),Z1608,Z1608⟩,⟨Z2585,Z6454,Z2585,Z2585⟩,⟨Z3591,Z7248,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R Z7441 u16 16),(R u68 Z167 68)⟩,⟨Z1103,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1103,Z1103⟩,⟨Z1937,(R Z5704 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z6782 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4258 u90 90),Z7546,(R u68 Z371 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5183 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2042,(R (R Z5843 u112 112) u120 120),Z2042,Z2042⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z6938 u16 16),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4591 u45 45) u109 109),(R Z7696 u64 64),(R (R Z650 u78 78) u109 109)⟩,⟨Z1497,(R (R (R Z5355 u45 45) u90 90) u109 109),Z1497,Z1497⟩,⟨(R Z2266 u42 42),Z6210,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3386,Z7098,Z3386,Z3386⟩⟩,⟨⟨Z917,(R Z4767 u78 78),(R Z7841 u64 64),Z917⟩,⟨(R u65 Z1703 65),(R Z5570 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u123 123),(R Z6530 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3639,(R Z7296 u16 16),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7369 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z4798 u78 78) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R (R (R (R Z5628 u45 45) u96 96) u109 109) u120 120),Z1803,Z1803⟩,⟨Z2707,Z6622,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4019 u45 45) u78 78) u109 109),(R Z7463 u16 16),(R u65 Z219 65)⟩,⟨Z1127,(R (R Z4899 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1971,(R Z5748 u120 120),Z1971,Z1971⟩,⟨Z2878,Z6825,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4390 u45 45) u109 109),Z7620,(R u65 Z431 65)⟩,⟨Z1313,(R Z5246 u96 96),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3206 u122 122),Z6995,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4636 u45 45) u109 109) u120 120),Z7755,(R u79 Z739 79)⟩,⟨Z1517,(R (R (R Z5395 u45 45) u90 90) u109 109),Z1517,Z1517⟩,⟨Z2409,(R Z6334 u16 16),Z2409,Z2409⟩,⟨Z3489,(R Z7144 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R Z7407 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4832 u78 78) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z5646 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6674,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4154,(R Z7480 u16 16),(R Z280 u78 78)⟩,⟨Z1160,(R Z5102 u96 96),Z1160,Z1160⟩,⟨Z2002,Z5804,Z2002,Z2002⟩,⟨(R u121 Z2943 121),(R Z6855 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4454 u96 96) u120 120),Z7654,(R u91 (R u79 Z525 79) 91)⟩,⟨Z1394,(R (R (R Z5288 u45 45) u109 109) u120 120),Z1394,Z1394⟩,⟨Z2189,(R Z6042 u16 16),Z2189,Z2189⟩,⟨Z3291,(R Z7026 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u79 Z755 79),Z4676,Z7789,(R u79 Z755 79)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5416 u90 90),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2507,Z6394,Z2507,Z2507⟩,⟨Z3540,(R Z7192 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R Z7428 u16 16),(R u4 Z152 4)⟩,⟨Z1079,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1079,Z1079⟩,⟨(R u53 Z1887 53),(R (R (R Z5683 u45 45) u109 109) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2756 53),Z6725,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z330,Z4220,Z7510,Z330⟩,⟨Z1186,Z5147,Z1186,Z1186⟩,⟨Z2024,(R (R Z5829 u45 45) u109 109),Z2024,Z2024⟩,⟨Z3072,(R Z6900 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),Z4506,(R Z7677 u64 64),(R u68 Z583 68)⟩,⟨Z1470,(R Z5334 u90 90),Z1470,Z1470⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨Z3353,(R Z7075 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z885,Z4727,Z7819,Z885⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5551 u45 45) u109 109),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2609,Z6470,Z2609,Z2609⟩,⟨Z3611,(R Z7256 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R Z7445 u16 16),(R u68 Z171 68)⟩,⟨Z1108,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1108,Z1108⟩,⟨Z1948,Z5720,Z1948,Z1948⟩,⟨(R u53 Z2808 53),(R Z6787 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4278 u90 90),(R Z7563 u64 64),(R u68 Z378 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5192,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2050,(R Z5852 u112 112),Z2050,Z2050⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6945 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z660,(R Z4596 u112 112),Z7719,Z660⟩,⟨Z1501,(R (R Z5359 u90 90) u120 120),Z1501,Z1501⟩,⟨(R u106 Z2272 106),Z6226,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3413,Z7109,Z3413,Z3413⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z7851 u64 64),(R Z942 u27 27)⟩,⟨Z1735,(R (R (R Z5590 u45 45) u96 96) u109 109),Z1735,Z1735⟩,⟨Z2666,Z6554,Z2666,Z2666⟩,⟨Z3649,(R Z7304 u16 16),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,Z7333,(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R (R Z4785 u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1749 106),(R (R (R Z5600 u45 45) u96 96) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2673,(R Z6566 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z176 1),Z3884,(R Z7451 u16 16),(R u1 Z176 1)⟩,⟨Z1116,(R (R Z4887 u78 78) u112 112),Z1116,Z1116⟩,⟨Z1959,(R (R (R Z5728 u45 45) u109 109) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2819 53),Z6794,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4286 u90 90) u112 112),Z7576,(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5207 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5860,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3158,Z6965,Z3158,Z3158⟩⟩,⟨⟨Z671,Z4614,(R Z7729 u64 64),Z671⟩,⟨Z1506,(R (R Z5369 u90 90) u120 120),Z1506,Z1506⟩,⟨(R Z2293 u112 112),(R Z6290 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3424,Z7122,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z7392,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z4819 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5633 u96 96) u112 112),Z1815,Z1815⟩,⟨(R Z2717 u120 120),Z6642,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z250,(R Z4028 u78 78),(R Z7469 u16 16),Z250⟩,⟨Z1132,(R Z5066 u112 112),Z1132,Z1132⟩,⟨Z1976,(R (R (R Z5792 u45 45) u109 109) u120 120),Z1976,Z1976⟩,⟨(R u57 Z2914 57),Z6833,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z461,Z4410,Z7640,Z461⟩,⟨(R u91 Z1373 91),(R (R Z5260 u45 45) u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2167 106),Z5998,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3233 u64 64),(R Z7000 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4647 u45 45) u109 109),(R Z7762 u64 64),(R u79 Z744 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5401 u90 90) u112 112),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u79 Z2447 79),Z6350,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3498,Z7160,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3805,(R Z7412 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4837 u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R (R Z5655 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6694,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,(R Z4175 u120 120),(R (R Z7485 u16 16) u64 64),Z304⟩,⟨Z1165,(R Z5115 u96 96),Z1165,Z1165⟩,⟨Z2010,(R (R (R Z5817 u45 45) u109 109) u112 112),Z2010,Z2010⟩,⟨(R u57 Z2950 57),Z6871,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R Z4467 u96 96),(R Z7659 u64 64),Z546⟩,⟨Z1410,(R Z5296 u112 112),Z1410,Z1410⟩,⟨Z2196,Z6077,Z2196,Z2196⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7038 u16 16),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z814 1),Z4686,(R Z7796 u64 64),(R u1 Z814 1)⟩,⟨Z1594,(R (R Z5514 u96 96) u112 112),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6425,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R Z7214 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R (R Z7433 u16 16) u64 64),(R u68 Z160 68)⟩,⟨Z1090,(R Z4856 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1913 117),(R Z5692 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z6740,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4226 u112 112),Z7525,(R u4 Z346 4)⟩,⟨Z1202,(R (R (R Z5168 u45 45) u109 109) u120 120),Z1202,Z1202⟩,⟨Z2029,(R (R (R Z5834 u45 45) u109 109) u120 120),Z2029,Z2029⟩,⟨(R Z3078 u64 64),Z6923,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4526 u112 112),(R Z7686 u64 64),(R u68 Z592 68)⟩,⟨Z1478,(R (R (R (R Z5344 u45 45) u90 90) u96 96) u109 109),Z1478,Z1478⟩,⟨(R Z2240 u123 123),(R Z6166 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3373,(R Z7080 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z897,(R Z4756 u78 78),(R Z7832 u64 64),Z897⟩,⟨(R u1 Z1663 1),(R (R Z5561 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6486,Z2634,Z2634⟩,⟨Z3617,Z7279,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,Z7343,(R u1 Z14 1)⟩,⟨Z966,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),Z966,Z966⟩,⟨Z1782,(R Z5607 u96 96),Z1782,Z1782⟩,⟨Z2684,Z6590,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),(R Z3978 u78 78),(R Z7456 u16 16),(R u65 Z206 65)⟩,⟨Z1120,(R Z4891 u78 78),Z1120,Z1120⟩,⟨Z1964,(R Z5732 u112 112),Z1964,Z1964⟩,⟨(R u117 Z2843 117),(R Z6805 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4298 u90 90) u120 120),Z7594,(R u65 Z418 65)⟩,⟨Z1300,Z5233,Z1300,Z1300⟩,⟨(R (R Z2081 u112 112) u120 120),Z5867,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3182 u64 64),Z6976,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4624 u45 45) u109 109) u112 112),Z7735,(R u79 Z732 79)⟩,⟨Z1510,(R (R Z5383 u90 90) u112 112),Z1510,Z1510⟩,⟨Z2364,(R Z6306 u16 16),Z2364,Z2364⟩,⟨Z3430,Z7131,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R Z7399 u16 16),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4823 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z5638 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6657,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z257,(R Z4040 u78 78),(R (R Z7473 u16 16) u64 64),Z257⟩,⟨Z1143,(R Z5074 u90 90),Z1143,Z1143⟩,⟨Z1986,(R Z5796 u112 112),Z1986,Z1986⟩,⟨(R u57 Z2922 57),Z6842,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4434 u96 96),Z7644,(R u106 Z470 106)⟩,⟨(R u91 Z1381 91),(R Z5278 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2177 106),Z6014,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3245,Z7009,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u112 112),(R Z7767 u64 64),(R u79 Z748 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5405 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2459,Z6370,Z2459,Z2459⟩,⟨Z3505,Z7170,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R Z7420 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z5662,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z6706 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z310,(R Z4190 u90 90),Z7495,Z310⟩,⟨Z1177,(R Z5125 u96 96),Z1177,Z1177⟩,⟨Z2014,(R (R (R Z5821 u45 45) u109 109) u112 112),Z2014,Z2014⟩,⟨(R u57 Z3000 57),(R Z6882 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4484 u45 45) u109 109),(R Z7666 u64 64),(R u4 Z560 4)⟩,⟨Z1420,Z5306,Z1420,Z1420⟩,⟨Z2214,Z6094,Z2214,Z2214⟩,⟨Z3327,(R Z7068 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z849 65),(R Z4695 u120 120),Z7805,(R u65 Z849 65)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5521,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2576,(R Z6446 u64 64),Z2576,Z2576⟩,⟨Z3586,(R Z7237 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R Z7438 u16 16),(R u68 Z164 68)⟩,⟨Z1100,(R Z4873 u78 78),Z1100,Z1100⟩,⟨Z1928,Z5699,Z1928,Z1928⟩,⟨(R u117 Z2785 117),(R Z6764 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4238 u120 120),Z7533,(R u68 Z365 68)⟩,⟨Z1209,(R Z5177 u112 112),Z1209,Z1209⟩,⟨Z2036,(R Z5838 u112 112),Z2036,Z2036⟩,⟨Z3098,(R Z6935 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4546,Z7692,(R (R Z621 u15 15) u45 45)⟩,⟨Z1490,(R (R Z5350 u90 90) u96 96),Z1490,Z1490⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4764 u78 78) u120 120),Z7837,(R Z914 u90 90)⟩,⟨(R u65 Z1692 65),(R Z5566 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6494,Z2646,Z2646⟩,⟨Z3633,(R Z7291 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7358,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4795 u78 78) u90 90) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1793,(R (R (R (R Z5625 u45 45) u96 96) u109 109) u112 112),Z1793,Z1793⟩,⟨Z2700,Z6610,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z213 65),(R Z4008 u78 78),(R (R Z7460 u16 16) u64 64),(R u65 Z213 65)⟩,⟨Z1124,(R Z4895 u78 78),Z1124,Z1124⟩,⟨Z1968,(R Z5739 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2847 117),Z6820,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4310 u90 90),Z7606,(R u65 Z427 65)⟩,⟨Z1309,(R (R Z5240 u96 96) u112 112),Z1309,Z1309⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5966,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3200,Z6982,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4633 u45 45) u109 109) u120 120),Z7742,(R u79 Z736 79)⟩,⟨Z1514,(R (R (R Z5392 u45 45) u90 90) u109 109),Z1514,Z1514⟩,⟨Z2401,(R Z6322 u16 16),Z2401,Z2401⟩,⟨Z3451,(R Z7136 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,(R Z7403 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4829 u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R Z5642 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z6669 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4138 u96 96),(R Z7477 u16 16),(R Z276 u78 78)⟩,⟨Z1156,(R (R Z5081 u90 90) u112 112),Z1156,Z1156⟩,⟨Z1998,(R Z5801 u112 112),Z1998,Z1998⟩,⟨(R u121 Z2939 121),(R Z6847 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4442 u96 96) u112 112),Z7649,(R Z515 u15 15)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5285 u45 45) u109 109) u112 112),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6030,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3259 u123 123),(R Z7021 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4668 u112 112),Z7784,(R u79 Z752 79)⟩,⟨Z1557,(R Z5411 u90 90),Z1557,Z1557⟩,⟨(R (R Z2478 u16 16) u64 64),Z6382,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3531,(R Z7189 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3831,(R Z7424 u16 16),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z4846 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1865,Z5678,Z1865,Z1865⟩,⟨Z2753,(R Z6716 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z322 79),Z4208,Z7504,(R u79 Z322 79)⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z2021,(R (R Z5826 u45 45) u109 109),Z2021,Z2021⟩,⟨(R u57 Z3011 57),Z6892,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4494,Z7674,(R u68 Z577 68)⟩,⟨Z1447,(R Z5329 u90 90),Z1447,Z1447⟩,⟨Z2222,Z6114,Z2222,Z2222⟩,⟨Z3341,(R Z7072 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z864,Z4708,(R Z7814 u64 64),Z864⟩,⟨Z1611,(R (R Z5534 u45 45) u109 109),Z1611,Z1611⟩,⟨Z2602,Z6462,Z2602,Z2602⟩,⟨Z3593,Z7251,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R Z7442 u16 16),(R u68 Z168 68)⟩,⟨Z1104,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1104,Z1104⟩,⟨Z1939,(R (R Z5717 u45 45) u109 109),Z1939,Z1939⟩,⟨(R u117 Z2789 117),(R Z6783 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4262 u90 90) u96 96),Z7554,(R u68 Z372 68)⟩,⟨(R Z1231 u120 120),Z5186,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2044,(R Z5846 u112 112),Z2044,Z2044⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z6939 u16 16),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z657,(R (R Z4592 u45 45) u109 109),Z7700,Z657⟩,⟨Z1498,(R (R Z5356 u90 90) u112 112),Z1498,Z1498⟩,⟨(R Z2268 u42 42),Z6214,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3388,(R Z7106 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4768 u78 78) u90 90),(R Z7842 u64 64),(R Z938 u27 27)⟩,⟨Z1706,(R Z5571 u112 112),Z1706,Z1706⟩,⟨(R Z2661 u123 123),Z6534,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3641,(R Z7297 u16 16),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7376 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z4813 u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R (R (R Z5629 u45 45) u96 96) u109 109),Z1805,Z1805⟩,⟨(R Z2713 u120 120),(R Z6626 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z225,(R (R (R Z4020 u45 45) u78 78) u109 109),(R Z7464 u16 16),Z225⟩,⟨Z1128,(R (R Z4900 u78 78) u120 120),Z1128,Z1128⟩,⟨Z1972,(R Z5749 u120 120),Z1972,Z1972⟩,⟨(R Z2880 u64 64),Z6826,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4392 u45 45) u109 109),(R Z7622 u64 64),Z436⟩,⟨(R u91 Z1368 91),Z5247,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2125 121),Z5982,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3207 u122 122),Z6996,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4638 u45 45) u109 109),Z7756,(R u79 Z740 79)⟩,⟨Z1518,(R (R (R Z5396 u45 45) u90 90) u109 109),Z1518,Z1518⟩,⟨Z2418,(R Z6338 u16 16),Z2418,Z2418⟩,⟨Z3491,Z7146,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R Z7408 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4833 u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R (R Z5647 u96 96) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6678,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,(R (R Z4158 u45 45) u109 109),(R Z7481 u16 16),Z281⟩,⟨Z1161,Z5103,Z1161,Z1161⟩,⟨Z2003,(R Z5807 u120 120),Z2003,Z2003⟩,⟨(R u121 Z2944 121),Z6860,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4458 u96 96),Z7655,(R u91 (R u79 Z531 79) 91)⟩,⟨Z1405,(R (R Z5290 u45 45) u109 109),Z1405,Z1405⟩,⟨Z2190,Z6050,Z2190,Z2190⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7030 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4678 u120 120),Z7791,(R u79 Z756 79)⟩,⟨(R u91 Z1590 91),(R Z5417 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3546,(R Z7195 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R Z7429 u16 16),(R u4 Z153 4)⟩,⟨Z1082,(R (R Z4852 u78 78) u112 112),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R (R Z5684 u45 45) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z6730 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,(R (R Z4221 u45 45) u109 109),(R Z7511 u64 64),Z334⟩,⟨Z1191,(R (R Z5157 u45 45) u109 109),Z1191,Z1191⟩,⟨Z2025,(R (R Z5830 u45 45) u109 109),Z2025,Z2025⟩,⟨(R Z3073 u64 64),(R Z6902 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4518,Z7678,(R u68 Z586 68)⟩,⟨Z1471,(R (R Z5336 u90 90) u120 120),Z1471,Z1471⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨Z3355,(R Z7076 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z887,(R Z4751 u78 78),Z7820,Z887⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5552 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2610 u122 122),Z6471,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3613,Z7259,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R Z7447 u16 16),(R u68 Z172 68)⟩,⟨Z1110,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1110,Z1110⟩,⟨Z1951,(R Z5721 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2809 53),(R Z6789 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4281 u45 45) u90 90) u109 109),(R Z7565 u64 64),(R u68 Z379 68)⟩,⟨Z1235,(R Z5194 u90 90),Z1235,Z1235⟩,⟨Z2052,Z5854,Z2052,Z2052⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6953,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z661,Z4598,Z7720,Z661⟩,⟨Z1502,(R Z5362 u90 90),Z1502,Z1502⟩,⟨Z2276,(R Z6234 u16 16),Z2276,Z2276⟩,⟨Z3415,Z7112,Z3415,Z3415⟩⟩,⟨⟨Z944,(R (R Z4777 u78 78) u112 112),(R Z7852 u64 64),Z944⟩,⟨(R Z1738 u42 42),(R (R Z5591 u96 96) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2667,Z6556,Z2667,Z2667⟩,⟨Z3651,(R Z7305 u16 16),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40412 ok40412)
