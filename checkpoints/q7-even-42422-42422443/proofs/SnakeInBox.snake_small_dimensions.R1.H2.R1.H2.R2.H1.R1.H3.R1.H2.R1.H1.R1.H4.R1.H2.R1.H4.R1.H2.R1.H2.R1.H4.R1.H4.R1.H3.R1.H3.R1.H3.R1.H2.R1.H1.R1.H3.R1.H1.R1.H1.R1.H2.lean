import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 125354929586206) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 138001327259704) (lf 1630279) (lf 1630279)) (node (lf 65428391796839) (lf 891816090379272214) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 14362001460) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7969669056758351577100) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 103365099634724) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 981871589245796382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 126457662455886) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 7010429358823966933006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 972878680488017976) (lf 7852564565) (lf 7852564565))) (node (node (lf 837756402512576650) (lf 1135033558995271782) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 1022401787740766228) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605853) (lf 7010456383720266088468) (lf 68725718605853) (lf 68725718605853)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 11543412780) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 124809335242844) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 738675007592628250) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835723) (lf 3506535) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 117659958689846) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 747674510265991180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 855775194034716710) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 5637570565) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 15435874388) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 7010456380421731205134) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 108864268271686) (lf 16712130743) (lf 16712130743))) (node (node (lf 52228882915351) (lf 426012) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341815) (lf 124807187447830) (lf 4228341815) (lf 4228341815)) (node (lf 138553499295962) (lf 7231952420594004721684) (lf 138553499295962) (lf 138553499295962)) (lf 3293453))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 9150404811357684154414) (lf 3825606697) (lf 3825606697)) (node (lf 1044953874296258756) (lf 124809065988176) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241449) (lf 828747000140202010) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510375) (lf 125356808634426) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632368042000) (lf 8560117989505461846028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958547) (lf 972880885416919088) (lf 958547) (lf 958547))) (node (node (lf 7896026205551489900678) (lf 112159246417996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 125359358771296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 792711606051405838) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 972881979425620030) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87421577519247) (lf 119852807913500) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015844126878) (lf 124804905287706) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338141) (lf 891794096388620308) (lf 6510338141) (lf 6510338141)) (lf 3326231))) (node (node (node (lf 1384581) (lf 3539285) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 981884780365135924) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 6051198665889813790732) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 8117540254620284813338) (lf 2056429) (lf 2056429))) (node (node (lf 1187981) (lf 3383707) (lf 1187981) (lf 1187981)) (node (lf 8781505959233624260750) (lf 123158993305676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 8117459182130410602508) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 972880885953790008) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 1106004) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 1022424876948422668) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 8117423154432903200782) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056379) (lf 118753564754000) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 15435874332) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 124807187578918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 846767999477399574) (lf 1876069) (lf 1876069)) (lf 3326245)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 9297942734051098345516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393167559) (lf 1130512370469748792) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 103364160110614) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 11068532857727317475340) (lf 1117018059967332404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 6789095450437302304780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2072813) (lf 8117360117232259432486) (lf 2072813) (lf 2072813))) (node (node (lf 29139004497941) (lf 10604306462) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 1117010363385823316) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 5682272792713718054926) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 990893079400251448) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983751221386) (lf 16644087928) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 124807187431444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057741) (lf 7231862348601457147924) (lf 68725987057741) (lf 68725987057741)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 119858310889516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 124807321206846) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757367775272) (lf 6789194537325686030362) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918828891447050372) (lf 3359083) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 125356540198966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 792710505600253964) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 846777896827027504) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279848181766) (lf 425991) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 123159664394326) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 693632414249074702) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 120958896275536) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 112155823800348) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 1022425977131155478) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034775) (lf 828743701605318676) (lf 53332690034775) (lf 53332690034775)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3490127) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 112161863598126) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1044959922616074328) (lf 6107553867) (lf 6107553867)) (node (lf 16712016041) (lf 990895282450038810) (lf 16712016041) (lf 16712016041))) (node (node (lf 7600842271574581174406) (lf 3473785) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524477583) (lf 927853679062138956) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 103363488907276) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 8117423173124600873008) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 13691297868) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 126459138850916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570648) (lf 828740402130911246) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933528) (lf 891820484667686980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100797073) (lf 138546787287068) (lf 15100797073) (lf 15100797073)) (node (lf 516145) (lf 828752499644497956) (lf 516145) (lf 516145)) (node (lf 6510321753) (lf 972858889681436692) (lf 6510321753) (lf 6510321753)) (lf 3440925))) (node (node (node (lf 1646737) (lf 3473751) (lf 1646737) (lf 1646737)) (node (lf 3959775243) (lf 12482723892) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140421) (lf 7969660049559096819724) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 8560280126788628873242) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 102258473926661) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 138552156323916) (lf 3288703017) (lf 3288703017)) (node (lf 102762089264516544363790356) (lf 76972122832908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1859795) (lf 7231979461982978293816) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424628641944) (lf 1130524462145044492) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9224362949183415074970) (lf 882783598598979598) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 139104664395965)) (node (node (lf 8338730055520019054755) (lf 8412499010814847860766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1130512369261789222) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 6789194535126662774806) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375405)))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 11543150636) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 990893079735795768) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 855766398881218582) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143932939) (lf 3424613) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059301) (lf 16643981364) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 8117261023746805940236) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 828753596270444582) (lf 15906676941) (lf 15906676941))) (node (node (lf 83417800140907063963435012) (lf 1135001672419213319) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837769598262853778) (lf 1117012562409111636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108004270019068102) (lf 7010438366023221690382) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 972881985733853246) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237020685) (lf 774706000279355420) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 124804502519828) (lf 139100906021037) (lf 139100906021037)) (node (lf 51132995575837) (lf 7010510426915794632724) (lf 51132995575837) (lf 51132995575837)) (lf 3211529))) (node (node (node (lf 565253) (lf 3260741) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 9298276000423524368428) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022435875822960708) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 8117360110635189665818) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 846777894411108364) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709681) (lf 828759093828583472) (lf 15906709681) (lf 15906709681))) (node (node (lf 118209782161559) (lf 12214919222) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 136353804124246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584173080) (lf 7010510423617259749390) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 66528440164409) (lf 118759873036376) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10551960982613777399830) (lf 1135019264605519900) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576082975) (lf 137998776385558) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001951) (lf 972880883537870868) (lf 53332690001951) (lf 53332690001951)) (lf 3195157))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 6789041407241773760524) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 8117423161029972967450) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 981896874993287244) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1044938477039058956) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 891809488611885104) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253527) (lf 13825515598) (lf 1253527) (lf 1253527)) (node (lf 66524279136309) (lf 138553901154406) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189267) (lf 891816089842401294) (lf 52233044189267) (lf 52233044189267)) (node (lf 1121531562716496056) (lf 972885277960503364) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123155906756752) (lf 1008926169741606940) (lf 123155906756752) (lf 123155906756752)) (node (lf 4765294659) (lf 1022424878559035428) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 7010456384819777716246) (lf 827491) (lf 827491)) (lf 3408159))) (node (node (node (lf 7379454317793767374980) (lf 3227993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1117005965339246644) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 6051207673089068548108) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859755) (lf 7010555471708161441828) (lf 1859755) (lf 1859755))) (node (node (lf 10403094675) (lf 119852807454725) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 1135020364117213262) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 8560262104693537964044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 855785090578890808) (lf 2007157) (lf 2007157))) (node (node (lf 85231410240267290920763402) (lf 14630821978) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 1130494775464869902) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555817037) (lf 972855591146553358) (lf 53332555817037) (lf 53332555817037)) (lf 1139548161054572732)) (node (node (lf 55528357437477) (lf 102265185058846) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342723) (lf 1022418282294476848) (lf 112713432342723) (lf 112713432342723)) (node (lf 134705812644037) (lf 7010591492808599076886) (lf 134705812644037) (lf 134705812644037)) (lf 3506477)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 8412634126500250615852) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486430125394151096454) (lf 1044959920468590648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 972859989193064470) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 112162400469046) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 6789149493632830849036) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906480301) (lf 103365233737766) (lf 15906480301) (lf 15906480301))) (node (node (lf 83572884127876) (lf 11543830572) (lf 83572884127876) (lf 83572884127876)) (node (lf 11363716797751741530132) (lf 15033172052) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270018969750) (lf 6125012664882062114830) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798647) (lf 972885284268736580) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279072873654419468) (lf 981879282806915100) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 138551150198956) (lf 1044959918052671508) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218715) (lf 8117360107336654782484) (lf 139103322218715) (lf 139103322218715)) (lf 3326217))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 11677368366) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1022435875957178438) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 7231952423892539605018) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 3424627) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841409253391) (lf 12482936890) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553310987325458780586000) (lf 828739302619283468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973843120) (lf 855787295105073200) (lf 15973843120) (lf 15973843120))) (node (node (lf 118209782210711) (lf 1026922976333217797) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 7010555459613533536270) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 891817185193279550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819095707) (lf 981897974504865820) (lf 12819095707) (lf 12819095707)) (node (lf 105015911243935) (lf 1022418280818081818) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232641437727) (lf 855765299369590804) (lf 52232641437727) (lf 52232641437727)) (lf 3211543))) (node (node (node (lf 1384583) (lf 3391829) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 126455514972206) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 8117206980551277395980) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 8117459189826991996954) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 9150548943038434689100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 8117450174931155845132) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 990888681353740336) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 119855827861588) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 1022407284762116108) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 103363623239694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007707) (lf 108857960038470) (lf 1007707) (lf 1007707))) (node (node (lf 2885984291) (lf 14630469660) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 124805576376356) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 693636812295585814) (lf 1876195) (lf 1876195)) (lf 3195173))) (node (node (node (lf 1812062219) (lf 3359067) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 125351037141044) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 7010438364923710062604) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 8117396144929766834212) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 229383) (lf 12013723795) (lf 12013723795)) (node (lf 797232803100295312) (lf 9298140911126400680014) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317923927) (lf 6124985643284297842702) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121131061) (lf 8117450199120411656248) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194820747) (lf 15033491552) (lf 120407194820747) (lf 120407194820747)) (node (lf 105016045559987) (lf 1022421578547707918) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605909) (lf 8117243013746342936596) (lf 68725718605909) (lf 68725718605909)) (lf 1024097)) (node (node (lf 88255274378863047984037892) (lf 10603888670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1022435874480783408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 8117396137233185439766) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309873))))) (node (node (node (node (node (lf 286731) (lf 3506485) (lf 286731) (lf 286731)) (node (lf 774711505958748292) (lf 126454441230366) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 1022421581366280248) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127207) (lf 103364159995926) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 11068262641749675245580) (lf 1117012562409111604) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306960629901) (lf 8117243009348296425484) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 855774095462613028) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 1035914784774340638) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 136353267253326) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038389123694614) (lf 7305577264003856629774) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 990893079265935416) (lf 7852564533) (lf 7852564533))) (node (node (lf 981871590588432522) (lf 15436128358) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911211163) (lf 1022408384810631188) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555767885) (lf 8117261028144852451348) (lf 53332555767885) (lf 53332555767885)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 8412679162496524402732) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 15235252318) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 846767999745835034) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 3539303) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 9150566945342316298294) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 6789194529629104635916) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958119) (lf 8117423167627042734118) (lf 1958119) (lf 1958119))) (node (node (lf 84022336846697872777953286) (lf 119852807651333) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 16643981396) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 693632413309550606) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 972886383780364358) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696870927) (lf 12214255644) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 138001326981142) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 828743700665794580) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3326221))) (node (node (node (lf 1171591) (lf 3539277) (lf 1171591) (lf 1171591)) (node (lf 7046832169) (lf 9297978763947629002798) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 15234482256) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 855787293628678170) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 126456320278586) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 855787292689154060) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 990895283926433840) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 1026932871938015237) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 126458870415456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930329) (lf 846777894545326094) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 8560262132181328658494) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 123151745450012) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015575691422) (lf 1022408385884373028) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018385) (lf 990873288056635412) (lf 53332690018385) (lf 53332690018385)) (lf 3162395))) (node (node (node (lf 1646725) (lf 3359063) (lf 1646725) (lf 1646725)) (node (lf 3020251147) (lf 1008906378532012084) (lf 3020251147) (lf 3020251147)) (node (lf 51132458688581) (lf 6789068428839538032652) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941707) (lf 972862188216320026) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3244417) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 125358016593996) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 891789698342109196) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 990895284463304760) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1135024762902249558) (lf 1269787) (lf 1269787)) (node (lf 101717040758936) (lf 1022425976460066828) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020867820241098) (lf 855762000834707470) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 1044953867785797712) (lf 2072701) (lf 2072701))) (node (node (lf 11476983971) (lf 16643981340) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022421580158320678) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 747680006884605974) (lf 59930430971973) (lf 59930430971973)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284316102788) (lf 95669054717996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127007486189767) (lf 124806918438968) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 1044938477710147606) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3342687) (lf 13624369291) (lf 13624369291)) (node (lf 11068532859376786243596) (lf 15301640244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097464460) (lf 846761401736445964) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941709) (lf 846777896155938854) (lf 1941709) (lf 1941709))) (node (node (lf 46731190542357) (lf 918828887084204039) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1135024762163740756) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 6124994650483552600078) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 8560280143281303289912) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 16912449541) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 1022421578950361108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555702301) (lf 8117306064141126238228) (lf 53332555702301) (lf 53332555702301)) (lf 3514795))) (node (node (node (lf 106501) (lf 3547567) (lf 106501) (lf 106501)) (node (lf 8486322021408760414342) (lf 123156845821996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 1044959920871243838) (lf 5973286981) (lf 5973286981)) (node (lf 13282196222757233557544) (lf 846773497304055834) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 126456051843126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855776895118) (lf 7969786150348663422988) (lf 130855776895118) (lf 130855776895118)) (node (lf 16040911023) (lf 7010591507102250238000) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 1105972) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 9150611998930776129622) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 846766899428884494) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147481) (lf 12617236560) (lf 8121147481) (lf 8121147481))) (node (node (lf 52228882882575) (lf 981896874993221660) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 1130512368188047382) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034767) (lf 8560117993903508357140) (lf 53332690034767) (lf 53332690034767)) (lf 3260687))) (node (node (node (lf 598033) (lf 3178833) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 927837186387722286) (lf 12416524455) (lf 12416524455)) (node (lf 6107521035) (lf 5534662810227242549260) (lf 6107521035) (lf 6107521035)) (node (lf 9150634525732254580904) (lf 103364428546074) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574514024582) (lf 3506553) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 7896134317226884448332) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 972880883000999948) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 855780692532379696) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 13690830855) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 136354743648356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117012018962432152) (lf 8117396132835138928654) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933496) (lf 972885277557784644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10604445840) (lf 688156) (lf 10604445840) (lf 10604445840)) (node (lf 466993) (lf 124807187562532) (lf 466993) (lf 466993)) (node (lf 6510288977) (lf 990873288190951444) (lf 6510288977) (lf 6510288977)) (lf 3473693))) (node (node (node (lf 1384601) (lf 3490135) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 13690830900) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 8117234002149041668108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 6789149506826970382372) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 113258757996572) (lf 1812111379) (lf 1812111379)) (node (lf 3288702993) (lf 963883575726997582) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 1044912086343876620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 855785089639366712) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1026940568519524357) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858360472) (lf 124803965763596) (lf 136351858360472) (lf 136351858360472)) (node (lf 1126020317460381850) (lf 8117459183229922230286) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 139104127525053)) (node (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 137999850012710) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 846773497035620374) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 9297978762848117375020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 990893081346408504) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 882787996645490710) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143965709) (lf 3457381) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059277) (lf 16912449588) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 693631314737446924) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 8117396146029278461990) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980732527781374738436) (lf 11543085061) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 1135026961187029076) (lf 29140480991253) (lf 29140480991253)) (node (lf 972895731106496662) (lf 7305586271203111387150) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 990896384243367998) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279072873654468628) (lf 10603446300) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12685099180) (lf 1022435872601735188) (lf 12685099180) (lf 12685099180)) (node (lf 68725718556701) (lf 6789194534027151147028) (lf 68725718556701) (lf 68725718556701)) (lf 3227913))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 136350985551916) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 124807723860036) (lf 7047159881) (lf 7047159881)) (node (lf 16712016103) (lf 792718203121172506) (lf 16712016103) (lf 16712016103))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 7010591487311040937996) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973843176) (lf 7969822198936891752496) (lf 15973843176) (lf 15973843176))) (node (node (lf 100615985488019) (lf 918836583665713157) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 8117315068041846112270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121032793) (lf 1044953873423073368) (lf 8121032793) (lf 8121032793))) (node (node (lf 10551960982613777399822) (lf 13690830876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638307647519) (lf 1022407285701640218) (lf 34638307647519) (lf 34638307647519)) (node (lf 52232909938767) (lf 990895282047385620) (lf 52232909938767) (lf 52232909938767)) (lf 3277077))) (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 15637749925) (lf 119858445107246) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 846754804666581004) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 855768597904474138) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3375485) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 1117004865827668044) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 8117423153333391573004) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 891809489551409200) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 13825531982) (lf 12416393367) (lf 12416393367)) (node (lf 8120639543) (lf 138555109113976) (lf 8120639543) (lf 8120639543)) (node (lf 52233044189211) (lf 103363623125006) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121530463204868280) (lf 8560262135479863541828) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15033630864) (lf 1026940568519524380) (lf 15033630864) (lf 15033630864)) (node (lf 97322144410151951708749891) (lf 1022425978070679588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 843875) (lf 7231817313704694988822) (lf 843875) (lf 843875)) (lf 3522847))) (node (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 13825065012) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 6493929530858903093260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056395) (lf 846777896021721124) (lf 2056395) (lf 2056395))) (node (node (lf 12013707411) (lf 125351036682245) (lf 12013707411) (lf 12013707411)) (node (lf 11879702673) (lf 13825114190) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 990868890144440332) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8560145035292481929272) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776339) (lf 14630838362) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957843482) (lf 1022418280012775438) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725987057755) (lf 990869989656068110) (lf 68725987057755) (lf 68725987057755)) (lf 1139548160517701820)) (node (node (lf 55528894308389) (lf 112160789856286) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 124807187660848) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 7231952421693516349462) (lf 134705812644005) (lf 134705812644005)) (lf 3522861)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 112161729380396) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 124807321976894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 990874387702579222) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812916909) (lf 9150512902146787754038) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028331806735) (lf 846767998806310924) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 972880884745830438) (lf 1957999) (lf 1957999))) (node (node (lf 10000416900) (lf 11677319173) (lf 10000416900) (lf 10000416900)) (node (lf 93091568007182266614972436) (lf 1117018059967332436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 6493947546356924235790) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 990899682778251332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 1035922479140667420) (lf 1302559) (lf 1302559)) (node (lf 138551150198956) (lf 1022401787874983958) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766861) (lf 792714904586289172) (lf 139103053766861) (lf 139103053766861)) (lf 3195149))) (node (node (node (lf 122887) (lf 3375437) (lf 122887) (lf 122887)) (node (lf 3288670245) (lf 7600878309163263246382) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1130522267014070342) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915945) (lf 828746999200677914) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198713999) (lf 3473779) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 117660227125306) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 7969822179145682452492) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973810352) (lf 882808892869345328) (lf 15973810352) (lf 15973810352))) (node (node (lf 6715326495144419672198) (lf 12483338298) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 7305703364793423233038) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643491687329514818043960) (lf 7969885257028256448574) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546511) (lf 1135020364117164060) (lf 10671546511) (lf 10671546511)) (node (lf 105015642808479) (lf 138001327013914) (lf 105015642808479) (lf 105015642808479)) (node (lf 12913153249393756520478) (lf 8117450179329202356244) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3227927))) (node (node (node (lf 1646727) (lf 3424597) (lf 1646727) (lf 1646727)) (node (lf 1400875) (lf 136351119769646) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 639588119208902668) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 891797394923503642) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 117661435084876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 882782499087351820) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 855787295641944120) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 688133) (lf 14563877013) (lf 14563877013)) (node (lf 8120639541) (lf 1022408384273760268) (lf 8120639541) (lf 8120639541)) (node (lf 104576584816600607743361050) (lf 7305766415188206534670) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 972886377472131142) (lf 1007675) (lf 1007675))) (node (node (lf 87650737709102135901454371) (lf 1135030259721961500) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624729795) (lf 1044959919126413348) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 6789140491931134230550) (lf 1892579) (lf 1892579)) (lf 3227941))) (node (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 136347495596084) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 7231799293808627335180) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 8560118002699601379364) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 1105948) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 119860592590926) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 6493920524759159963662) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 891813886658396216) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073901723) (lf 15301640197) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 1022425976594284558) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398294557) (lf 675621314274443284) (lf 51133398294557) (lf 51133398294557)) (lf 991329)) (node (node (lf 88255274414891845003001860) (lf 117658348077086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 103366441852984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 828744801116946454) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413))))) (node (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 136350046027806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1022424879901212728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 972880883672088598) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3162463) (lf 11476787339) (lf 11476787339)) (node (lf 11068532859376786292772) (lf 14630469684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062970472097464516) (lf 675616916227932172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315497005) (lf 882795693226885156) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465171) (lf 1134993976576671774) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405331) (lf 138552290541646) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 8117234003248553295886) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 101161378644024) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952621714) (lf 15436144742) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 102816351084699) (lf 828743701940862996) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 693635712783958036) (lf 68725987057749) (lf 68725987057749)) (lf 3326211))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 9298122878036193493036) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 127558584074344) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498665) (lf 7010510430214329516058) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 774698310208405636) (lf 3309929) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 119858981978166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 846773496364531724) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958095) (lf 855775194974240806) (lf 1958095) (lf 1958095))) (node (node (lf 84023517438318590189256710) (lf 425989) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 16912449620) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603545) (lf 7969687072256372719630) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 990900782289879110) (lf 16577781943) (lf 16577781943))) (node (node (lf 52228882915343) (lf 12482723868) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 1022421579084578838) (lf 4228341791) (lf 4228341791)) (node (lf 138553297944780) (lf 7969822183543728963604) (lf 138553297944780) (lf 138553297944780)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3440975) (lf 1237127) (lf 1237127)) (node (lf 7046897705) (lf 100067235512366) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 990910671921840216) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 103364428431386) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 136351925076026) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 882808890453426188) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 103365904941104) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 1026932871938015239) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 136354475212896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 7010591488410552565774) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 990896377935134782) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 855771350710796430) (lf 126450682986524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228325425) (lf 1022413883442593828) (lf 4228325425) (lf 4228325425)) (node (lf 6510338137) (lf 81370169344020) (lf 6510338137) (lf 6510338137)) (lf 3277083))) (node (node (node (lf 1253521) (lf 3408215) (lf 1253521) (lf 1253521)) (node (lf 3959808043) (lf 1135007169977434164) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 846758103201513484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 8560262112390119358490) (lf 1941675) (lf 1941675))) (node (node (lf 1450129) (lf 3277185) (lf 1450129) (lf 1450129)) (node (lf 3288719405) (lf 126457528238156) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 972854491232206860) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 103366441812024) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 14362386518) (lf 32437673631771) (lf 32437673631771)) (node (lf 136351858475176) (lf 1022435872064864268) (lf 136351858475176) (lf 136351858475176)) (node (lf 1126020867820241050) (lf 7305793436785970806798) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389566557) (lf 120952588042320) (lf 8389566557) (lf 8389566557))) (node (node (lf 12013854883) (lf 16912449564) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1130507971215212582) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930430971941) (lf 8117315072439892623382) (lf 59930430971941) (lf 59930430971941)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 963864884029063212) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 138001057972280) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 855766397941694486) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 15435874356) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 7010456379322219577356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 7010591501604692099110) (lf 1941677) (lf 1941677))) (node (node (lf 46732801155093) (lf 94563637493765) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 14362001492) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 6789077437138304417806) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555110105316) (lf 882809993186279486) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 51129237069845) (lf 16912523388) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224218816401005428890) (lf 1022424877485293588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057693) (lf 6789149498030877360148) (lf 68725987057693) (lf 68725987057693)) (lf 3383707))) (node (node (node (lf 172037) (lf 3490115) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 125355869110316) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028805) (lf 1022425980218163268) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 7231916395095520575514) (lf 15638257893) (lf 15638257893))) (node (node (lf 1171471) (lf 3506539) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 9298276005921082507318) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855776862350) (lf 8117360102938608271372) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040714415) (lf 7231952435987167510576) (lf 16040714415) (lf 16040714415))) (node (node (lf 100615985504407) (lf 981884780365135877) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584173128) (lf 6789149494732342476814) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440295513) (lf 127555966140496) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 52231030431767) (lf 1026932871938015260) (lf 52231030431767) (lf 52231030431767)) (node (lf 34638576148527) (lf 137998776270870) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 855787293226024980) (lf 53332690034719) (lf 53332690034719)) (lf 3293455))) (node (node (node (lf 598041) (lf 3211601) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 113261375242286) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 6124958620587021942796) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 7231979445490303877146) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 113263388508236) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586579) (lf 990895281510514700) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 882802289357127728) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 13691314252) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (node (lf 1117015867454455960) (lf 828740403070435342) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521802424) (lf 107758448410692) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15033680024) (lf 1117010363385823260) (lf 15033680024) (lf 15033680024)) (node (lf 175926021652528) (lf 138001327095844) (lf 175926021652528) (lf 175926021652528)) (node (lf 15101305049) (lf 6789095455934860443670) (lf 15101305049) (lf 15101305049)) (lf 3490077))) (node (node (node (lf 1646745) (lf 3178841) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 113255335444532) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 666609716973174796) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 846768000416923684) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 5637373957) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 981897974504915022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974708232082422267924) (lf 8117540246923703418892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 7969849224932702535736) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 137998105296908) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 891790797853736974) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 55528357404707) (lf 10603626526) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042086981) (lf 1022435873809694758) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 792716004097916950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440941)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 124806918553656) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 891795195900248086) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217707533) (lf 3506533) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511141) (lf 102266795671606) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 846766899294666764) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 8560118003799113007142) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980840614172431630340) (lf 11543814188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 14630469716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 8117243010447808053262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147447) (lf 104466221875262) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279072873654468620) (lf 927836086473162780) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138551150198956) (lf 1130524462681915412) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718491165) (lf 846773496901402644) (lf 68725718491165) (lf 68725718491165)) (lf 3260681))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 124807857963078) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 846777895350632474) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370651179753903570950) (lf 3359091) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 7231952416195958210572) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857723297968) (lf 8117396151526836600880) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 118208171532435) (lf 102260219002885) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 9298167939321234718810) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048137830297449857048) (lf 6789194530728616263694) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121032761) (lf 120958896291932) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671579287) (lf 113255335444508) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 1022408385213284378) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938719) (lf 103364025892884) (lf 52232909938719) (lf 52232909938719)) (lf 3326229))) (node (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 123156980039726) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 7010402336126691033100) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 8117450182627737239578) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 1135019264605585484) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 855760901323079692) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 990888681219424304) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 117653516222471) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136297) (lf 666609717308719116) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961290) (lf 972880883135217678) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 990899676470018116) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 1117012562409111580) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 124805576261668) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 693636811356061718) (lf 811075) (lf 811075)) (lf 3359011))) (node (node (node (lf 1812045835) (lf 3293529) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 117653516222516) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 6789077436038792790028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 7010591500505180471332) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 229381) (lf 14161191059) (lf 14161191059)) (node (lf 11879686313) (lf 8412679181188222074958) (lf 11879686313) (lf 11879686313)) (node (lf 52232775721043) (lf 5534689832924518449166) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121131109) (lf 882806687403638840) (lf 8121131109) (lf 8121131109))) (node (node (lf 120407194820755) (lf 15033475168) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104749883086422042) (lf 1130504671069667342) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555816989) (lf 6789077440436839301140) (lf 53332555816989) (lf 53332555816989)) (lf 9335178535360133824700)) (node (node (lf 55528894341157) (lf 113260301500446) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 138001327194160) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 828744800177422358) (lf 128108474179749) (lf 128108474179749)) (lf 3408175)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 113261241024556) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093574) (lf 124807724630084) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 1044917583902130198) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 113261912113206) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 7010510422517748121612) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 990895283255345190) (lf 7449927759) (lf 7449927759))) (node (node (lf 10201768068) (lf 11678031918) (lf 10201768068) (lf 10201768068)) (node (lf 11363716796102272647188) (lf 15301640276) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 6789095451536813932558) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 107764756758596) (lf 16712130791) (lf 16712130791))) (node (node (lf 17044242358287) (lf 11543085084) (lf 17044242358287) (lf 17044242358287)) (node (lf 16912982188) (lf 1022413882503069718) (lf 16912982188) (lf 16912982188)) (node (lf 139103322218701) (lf 846777894947979284) (lf 139103322218701) (lf 139103322218701)) (lf 3244301))) (node (node (node (lf 188423) (lf 3440973) (lf 188423) (lf 188423)) (node (lf 3825541157) (lf 819750795330633774) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 124807858077766) (lf 15638012101) (lf 15638012101)) (node (lf 16712016101) (lf 7969822186842263846938) (lf 16712016101) (lf 16712016101))) (node (node (lf 96217938911371) (lf 3506547) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 119859250413626) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292496) (lf 8117396131735627300876) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15839592624) (lf 891816092124102704) (lf 15839592624) (lf 15839592624))) (node (node (lf 7895918115861830975622) (lf 12483354682) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 792711605111881742) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 891817186132803646) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 13825064988) (lf 12819095703) (lf 12819095703)) (node (lf 105015844192430) (lf 1022421579353014298) (lf 105015844192430) (lf 105015844192430)) (node (lf 12913153249393488019486) (lf 882786897133862932) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277079))) (node (node (node (lf 1187973) (lf 3473749) (lf 1187973) (lf 1187973)) (node (lf 3154485291) (lf 138550143057966) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 5534689831825006821388) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 990876586591518746) (lf 1958125) (lf 1958125))) (node (node (lf 1187983) (lf 3506557) (lf 1187983) (lf 1187983)) (node (lf 8781505959783715651726) (lf 9298140910026889052236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995625029) (lf 891789697402585100) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 882808893406216248) (lf 2056439) (lf 2056439))) (node (node (lf 1515673) (lf 1089620) (lf 1515673) (lf 1515673)) (node (lf 94300641405253634983526424) (lf 1022418279878557708) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 855761999895183374) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 990900775981645894) (lf 2072827) (lf 2072827))) (node (node (lf 11208532131) (lf 15033171996) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1022413883576811558) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 846766899965755414) (lf 1859779) (lf 1859779)) (lf 3260709))) (node (node (node (lf 10403029131) (lf 3440987) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 688180) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 7305586270103599759372) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 855787294299766820) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 86870478979102) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 123159127523406) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 6789068429939049660430) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 8117459206319666413624) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 124804099981326) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 6789095454835348815892) (lf 68725718605901) (lf 68725718605901)) (lf 211114555015264)) (node (node (lf 125905424130211) (lf 119857371365406) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 124807187726392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 855787293360242710) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391797))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 1026913085091496068) (lf 138549069316126) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118210990497987) (lf 1022425979412856888) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 990895282181603350) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3277151) (lf 13624270987) (lf 13624270987)) (node (lf 11068532859376786292748) (lf 15033172020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990904631520952460) (lf 6493947545257412608012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941733) (lf 846773498109362214) (lf 1941733) (lf 1941733))) (node (node (lf 46732801122323) (lf 10604290078) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 1026938369496236116) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 666610816484802574) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 972878680890736696) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983952621706) (lf 16643981317) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150620029098) (lf 828743703551475732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 846766899831537684) (lf 53332555767837) (lf 53332555767837)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3473729) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 117659287601196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286983) (lf 1022424880303865918) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 8117315074638915878938) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918813498284261508) (lf 3342697) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855776895174) (lf 7231916387398939181068) (lf 130855776895174) (lf 130855776895174)) (node (lf 1958063) (lf 990883183795601446) (lf 1958063) (lf 1958063))) (node (node (lf 84023517546404981246148614) (lf 1089588) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65425170178103) (lf 119861129461846) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769431) (lf 8117261024846317568014) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 108864268386374) (lf 16577650871) (lf 16577650871))) (node (node (lf 52231030431771) (lf 927853678659469340) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 1022424877619511318) (lf 4228309039) (lf 4228309039)) (node (lf 138553499295948) (lf 8117396136133673811988) (lf 138553499295948) (lf 138553499295948)) (lf 3211535))) (node (node (node (lf 1368199) (lf 3457359) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 102266258800686) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 124809066037336) (lf 6107537483) (lf 6107537483)) (node (lf 16712016073) (lf 972880883940524058) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 138550948364346) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 891816089708183564) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 7969849220534656024624) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 13690830853) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 138553498501216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 7305739393590442262542) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 891820483728162884) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100797081) (lf 136347495596060) (lf 15100797081) (lf 15100797081)) (node (lf 516153) (lf 1022418281489170468) (lf 516153) (lf 516153)) (node (lf 6510338129) (lf 8117540251321749930004) (lf 6510338129) (lf 6510338129)) (lf 3375389))) (node (node (node (lf 1384593) (lf 3424599) (lf 1384593) (lf 1384593)) (node (lf 3959775267) (lf 12214255668) (lf 3959775267) (lf 3959775267)) (node (lf 51132458688525) (lf 666609716033650700) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958115) (lf 990876586725834778) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 3489890309) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 136353133035596) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632900) (lf 990868890010124300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 1044938479991849016) (lf 2056371) (lf 2056371))) (node (node (lf 50029859676187) (lf 14362001415) (lf 50029859676187) (lf 50029859676187)) (node (lf 136351858475160) (lf 1130522263121756172) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126020867820175514) (lf 882783597659455502) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 14020088513050675347548)) (node (node (lf 12013887651) (lf 94568603549726) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 1022424878693253158) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 747680007824130070) (lf 57731139018789) (lf 57731139018789)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1135001672419278892) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 1022435875017654328) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 8117423158830949711894) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1135043453861691444) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097415308) (lf 7969687071156861091852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980484325) (lf 7231952430489609371686) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 94566926155820) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1008926169741606996) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 846759202847375374) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 104466221760574) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 16912539772) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 1022425976996937748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 846767999343181844) (lf 68725718556749) (lf 68725718556749)) (lf 3178761))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352521) (lf 124807723745348) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 792718202181648410) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 43433863553039) (lf 3539307) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 136351656640566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 792710506539778060) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040927409) (lf 7305739412282139934768) (lf 16040927409) (lf 16040927409))) (node (node (lf 118208171548823) (lf 12214902838) (lf 118208171548823) (lf 118208171548823)) (node (lf 65425170161703) (lf 126458199326806) (lf 65425170161703) (lf 65425170161703)) (node (lf 103971162662587912732344344) (lf 846767998940528654) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440295481) (lf 990910677894529112) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52231030431759) (lf 1117004865827602460) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148511) (lf 124804636852246) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 882808890990297108) (lf 53332690001999) (lf 53332690001999)) (lf 3326223))) (node (node (node (lf 598057) (lf 3244369) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 11677630510) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 6493893502061884063756) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 855768596964950042) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 963882476215369804) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 103363489021964) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 8117450194722365145136) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 1135020364855738446) (lf 5973155865) (lf 5973155865)) (node (lf 3825655861) (lf 136354877866086) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 855787292823371790) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 1044942872669454404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15033680016) (lf 14362001436) (lf 15033680016) (lf 15033680016)) (node (lf 1597507) (lf 1022421580024102948) (lf 1597507) (lf 1597507)) (node (lf 15101296856) (lf 846761402407534614) (lf 15101296856) (lf 15101296856)) (lf 3522845))) (node (node (node (lf 1646761) (lf 3211609) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 963883575726948404) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162573) (lf 5682272791614206427148) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859787) (lf 846773497975144484) (lf 1859787) (lf 1859787))) (node (node (lf 10134659219) (lf 9060384796) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1035941170838667342) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 972854491634925580) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056518695862450) (lf 8117423177522647384120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707979) (lf 14630469637) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751532957909034) (lf 1130485979371716622) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332555817045) (lf 990869989521752078) (lf 53332555817045) (lf 53332555817045)) (lf 1139548161054703804)) (node (node (lf 55528894275619) (lf 100066161770526) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1044959919260631078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 846777895082197014) (lf 130307766132933) (lf 130307766132933)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 102266124582956) (lf 127004935774371) (lf 127004935774371)) (node (lf 7896134315035445444742) (lf 1044936275599843384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 82469680971798) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 9298077847537477845046) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271347279) (lf 738667311011233804) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484269) (lf 855787294433984550) (lf 16980484269) (lf 16980484269))) (node (node (lf 83572884127876) (lf 11543085063) (lf 83572884127876) (lf 83572884127876)) (node (lf 11363716797751741530148) (lf 1135030259721961556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076770979996205891734) (lf 675618015739559950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 107764756643908) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164980977407000588) (lf 963864884028997660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16912982202) (lf 124804502634516) (lf 16912982202) (lf 16912982202)) (node (lf 123709890977997) (lf 7010555462912068419604) (lf 123709890977997) (lf 123709890977997)) (lf 3293449))) (node (node (node (lf 1351813) (lf 3260743) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 819750793317351470) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 138001997496390) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 7010591495007622332442) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938927759) (lf 3391859) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 1116994970223018042) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632502292552) (lf 7305739392490930634764) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 130857723297968) (lf 828759094768107568) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 118209782145171) (lf 981886979388424197) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 846773496498749454) (lf 123709622509769) (lf 123709622509769)) (node (lf 8120901689) (lf 882809986878046270) (lf 8120901689) (lf 8120901689))) (node (node (lf 10671579279) (lf 963883575726948380) (lf 10671579279) (lf 10671579279)) (node (lf 105015911309471) (lf 1022413882771505178) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909873183) (lf 8117423157731438084116) (lf 52232909873183) (lf 52232909873183)) (lf 3162391))) (node (node (node (lf 1253511) (lf 3375445) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 125356003328046) (lf 15637815465) (lf 15637815465)) (node (lf 14698537163) (lf 7969633027961332547596) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 882790195668746266) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 13690896460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 882782498147827724) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 96763332132912) (lf 2007267) (lf 2007267))) (node (node (lf 1253525) (lf 119852807913477) (lf 1253525) (lf 1253525)) (node (lf 66524279136281) (lf 1022398488668962828) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 990895281644732430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024123) (lf 990900775847329862) (lf 1024123) (lf 1024123))) (node (node (lf 2617548835) (lf 1135026961187029020) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1022435873675477028) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 8117261029244364079126) (lf 811043) (lf 811043)) (lf 3424547))) (node (node (node (lf 2885787659) (lf 3342681) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 123151745450036) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 846759202713157644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023323630321834) (lf 7969822192339821985828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 1089564) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 117661569302606) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 5682263785514463297550) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131093) (lf 7969876246530466807864) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008776331) (lf 15033171975) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 124807187382286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 846759203250028564) (lf 51133398294605) (lf 51133398294605)) (lf 1024121)) (node (node (lf 88253503491431971867082756) (lf 1134993975838146590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 1022421580829409328) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307497435301) (lf 7969822184643240591382) (lf 130307497435301) (lf 130307497435301)) (lf 3457327)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 963864884029325356) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466157489704943750) (lf 124809066807384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 8117306067439661121562) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098436) (lf 3457383) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 12214501430) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 7969741114352389636108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 103365233852454) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 11678048302) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741415444) (lf 1135033558256894036) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332287348821) (lf 846761401870663694) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 1044942878306795588) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696870935) (lf 11677319196) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564735) (lf 1022418280549646358) (lf 1564735) (lf 1564735)) (node (lf 123160135155916) (lf 7010591491709087449108) (lf 123160135155916) (lf 123160135155916)) (lf 3260685))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 8412535048407959912494) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 108859906310214) (lf 15638143177) (lf 15638143177)) (node (lf 15638241481) (lf 8117396139432208695322) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 3539315) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 123157785346106) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 828739303558807564) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958563) (lf 103365904826416) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 112155823800325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 138553095848026) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 8117360104038119899150) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 104459913527358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095695) (lf 117653516222492) (lf 12819095695) (lf 12819095695)) (node (lf 105015844192414) (lf 1130524463084568602) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843297) (lf 8117459186528457113620) (lf 1843297) (lf 1843297)) (lf 3293463))) (node (node (node (lf 1253509) (lf 3490133) (lf 1253509) (lf 1253509)) (node (lf 3020251171) (lf 927841584031383604) (lf 3020251171) (lf 3020251171)) (node (lf 8043708269824413548682) (lf 5682263784414951669772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941731) (lf 84668704227354) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 3539325) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 119860458373196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133264076869) (lf 7969885229540465754124) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 103366441697336) (lf 2023651) (lf 2023651))) (node (node (lf 1777817) (lf 688135) (lf 1777817) (lf 1777817)) (node (lf 136901614297257) (lf 1130504670935449612) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 7969849201842958352398) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056411) (lf 1044943972181196870) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 15301640220) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1022418281623388198) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 738672808569372694) (lf 1859747) (lf 1859747)) (lf 3309861))) (node (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 1117010363385823284) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 675616915288408076) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 972880884611612708) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 963857190736281630) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 125358150811726) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 846758103335731214) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 891813887597920312) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868939) (lf 15301927012) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 1022399588717477908) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 846761402273316884) (lf 51133398229021) (lf 51133398229021)) (lf 3162371)) (node (node (lf 125905692565667) (lf 123155906297886) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 103366442049592) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 882808891124514838) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p33519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42fe57e85b3165142f659385af15f52f363348bcd0d7142ee0aa813aa173106c25750a387462972404c8c710112f9638188b9918e22e436847fd91ae1ff2438c8c110e11e9646787a4979b42bc319864917ea42b436e86d521721d342f08761131e42ec5f2807105ee2f325f2ca5d16a21d84563806506c2428c55883bd07462f9285dc7610bc20bbc5e6ca35072a082c54981f5179942e68578649215a263c85950b7875a2ac2426c84d0f3723443cd50b582720d1a859c15f2163039403850af8cd21aca5f2c21117c92fd63348bf5180318f43594bf5a15a19a45fa8c0104aa192435a50ad8cd242ae32386b2980319a435c90ab21592fd685590a50dba1b543a586490c8e30041e58bf5215b03944bf50aba15a18f485550ad8dba1b543a481610e9542ae5a6815d0dba1b543a6854321531de45a050a787c6139a852c761072d428e0238fc904520d840088fe0a14314d43cac0510f2a21ca84dd09b0f25427e260909d90e2426e460884ea133010c17047db91821f6a4bfc97d12fe01c20c3c16100e106160c3801d0309425e1308372a12b0bbc849c6a705b942461b9881d0ab9423e26783dd082d4236187830d206d207640e882b1105219e4638866909322344244fc38eb605a42bf8fc2a11720ac40e50899016227e459889ea02b196c80a8818a10f105430a50119f4a234a7e0c75b074240427b7c75b074a05ac7b783710cb23f02842c4c90b521552841c75b02d616b42ac4f6f874a3dba83dc76120f542068188676a037174c80d507f81be031283ec4030c0941ee1c386db0edd41e6344876e88eb162c342809708e941de12a836aa0eb025c1f68476a0e711342424f998ec21dc43b986db1f311f0e46787c2a0e31e540284f6b8ec219d413c827b1ed520464448810a0df37b41e58dfaa0db183c325478d8f1a1fa2835c68b0d6541a635386b8915722ac32d5067876e072a832c68d08ae412a831c5990ee21b642b150398ec21bb4186830f207215aa46ac4d500511e1e3c388d4a0c30c1c810505f84ea19da82ed0370ced416e06084aa90f3238443c4f9f8ec205fc22e8f9f20b31d8413d817f0719415e20a81cea0ab1a9435950538d4a3f92809c761060e404a2a4c761060e0edc1c445458a8a01b42a4505181720be2827c25705f1407e3b0901ea09b1c9c09c834a8a331a341ce45138a321b84289504b8d4a19da824c45908aa00a2304c5d30c11411e2ed86a9082a1c8c30e5045889a40b2821c24d048e17ea820c5db0bbe08a2454c78d1152196a81fc7670cb6234c47088a8a07b210444687f09103092416382f88f171e2c440487b91ae21ea81dc08b02fa40e622d8028a06f114c2278028a06b00940c1503381160f7c07f8028a06317742ef8028907f22cc41f4f8b8b3a3e2a817c17302ee00a2816c6991fc940ae26385770aa940a62ec870b0d1e17ea813c0c104ea0ee416e502584ea0b72811c5d90d263f92810c72702720d1280fc17b06cd4076376851a913b231c44e501b8806182280cc89f116621a280bc65b10fe405645988aaa0270edc1c3501186020dba807c4c50a01402e333865d2015403626787270272146a805c70b0bf54026267851aa00f21e447088d28fef22cc3fb5005808e089c3558fca8f2b22c43ca500387aa1062800c037048e07741034fff86760d8a7fec0e503a53fee0238249058e089a052c033053202927fcc4cf0ac903d607a80f30ddd3fde09d872702793fd635380ab014a1a2c04082770ced3fce01a811c839f1c940e74ff18dc61bb42884fef8c1e10e47ed46118bb6184433b4fed83ba08127f5c04907b6113420b4fe9808e09ac13682289fcf10d42424fe58ec209bc33b4fe3889a19da7edc0471fb53f86023824b00e1045e0788159022d3f7e13586991fbb114433b4fdb8456009c20d4fd982ba072a7ebc049087201c27eac29f1f993f4e07881169fa33f340538699054d3f3e07081ca9f9b00cc05247d991a21f627e5c247008e07741154fc9808e09241164fc78eae204c40d878d0f16234c44085570ab21b0432887669f8b0ec405881b29f870dd47e0c6cf0ab53efe13782ad054e0e3403e80e3014d3ef60fa87889f771d74347870b0edd3ede7db876711a63ee63c68813116a0dbc32b86d09f6f193c32986d106de3ed645c88c7102d3ece077811a9f0b1d7c7c247898b220fb438080970ba217b444887891f631fb441e8f810cb211da7d7c0650a8d3eb6420865b0f1622b27d5c4c50a3e14027d4c6ad095d3e9e0ba817900513de6267875f1ef215ac22d84189f4b23844094fa3827207127d0c0c1038911d6259844508e93e7e376856a9ed33da42b54f9d881e00a27cdcf0d198611ac7874f818d0a3e027bec5d10e0619fc7be4f998cca0e1a7cbc1390a293e562ec85f89f271eec46087a89f231c9c3774f8f8ebe11442b44f8d8eba1a5422887750db215a27c5c6950ee53e2621d8748836304840d84f878ebe133c7c2c4570ac53e0e3af8f78902b235c40a4f81812e0a227bfc2ff06dd3df60fa85ec9ef71e94467884a9ef3115c1b3c4cf0ad50d961b3806b06c93dde18083749eeb0c1c186822a9ee71d6426385790aa93dc61ea84350e120fea7b7c75902d60dca7b6c09703293dae2b48f6989aa135c01441cf8bb61aac112861c839b073403281ce9ecf16bc2228403093d) (ReplayFast.packedGroup 6 0x1140a040c980860322061c0430185031602180c4815700cc0554119806a046209dc045027517ee2ec85fa8bfb17642fe461b8bb6186a30cc5db0c31185e2ed86168c2b176c30a4203806e080a105c0370415081e01b8206841300dc10443f980720fe21fbc03907ed0ff601c83fc87f700e41fd43ff80720ffa1c3c761070d0e263b0838887171d841c5438d8ec20e322ffc5d90bfd1dd63ae87748ee71d743b9476f8eba1dba3b6c75d0ed9441e3ab91068eab1a1c3aa50d18d1a4342820c04720813dc601c8f708eff1dfc005512581b2448e2128bcca243030c04280870ced0f7620d85dd07ba1bba88fc67104f609e4377911d89a2134c014511b8ce219bc0469030a2333a1c75483291bd5445e1ed8418a22b021c062511384ea0ed416e51118086011c16d50cf8bb60894867510f8e1217642fd874b04a243fa886c7090c7a1d22885c67f03ea0a12884c307076e4132883c759167d421e38f86a50bb618cc84347538ea644160248512a1bf177c3388207055142e617b90f09f130d8486f45f98e123e242fc4ddb8e3e145436c874c96e3008422c90b88ea71c7c289851507ba10623a8c7510da61d4a56ec15f03a52b562a08b709363376c4d88ad50af62b72881c15502a61d32880c53f0a2d43fe3a4874b02c20d8a87ec6a521f7113425550f98a7e144a875d067004603dc114834aa1bf0d7c03850d78e4219241af874aa1ab371468384951b8142ae6b18f3f092a3cf2833c045008e0d2a736cd291a0e062c62d4e55802a005c0c14ddb9bb616442bf8b129bb727242bb89d699b336ec72a818b19b130ee3908361025a0d1260ec6a521552fce2c9895c9027174c34f87190422181a3c6c78d10252f1636c85070e992e2637d867b0ba21d5c44787fb11a617b418e84e50ecd20362ed90ce80a7014c493448d9ce637741948e6c80a72634246805321a200e43aa897d0dfe1d5c33d893b122a203417f81f504c20f1c1e48317050a243e40087ef91661fba406c93b122a0bfc0fa826106de204c47087e90ff60a141e5831680a7263424690d100be01843348275101a0d8c029890f0dc64352487c0390eaa25f4246827521a219a402f806106c624bc48a90db21aa187c36d874a80a7434401c87550772243c38f897d001e017c029813b006e24bc48a890712ca0d3c0fa81211bb5243e86880390eaa25f4007805f00a604ec01b892f122a241c1a781f521b6376c30f81210ef21d444b2853912e92036246827521a219a486b448d924e2474246880d072e199c338805d006a00cc01b803900c230745c482ad178a0be435a8bf30e8e0b9460f84e3121d228e2248f72901b249c24688a30bb620325e2c035006e2e245e5831517f9228e24680390eaa19a4029806120821b7c02e897d1146419c86f48a3923a017401b806105f224540fa82e5178912362468926895b1a94256448d80a60184008848d044e433c406c0390eaa017c030836300a60044113892f123a25f44c183a705fa0d3c2e8869f0e32084461d83310c3e2034303882b11453f061328fc09eff09947bf50cf8c661c7461b448d80721d544be898d00ba00dc0308669219e123417c8395122a07d473781f5079243aa87bc28d0ced12364c68669219e19ec37f8757123a24ec13282ff07460dbc40988e111a61d9c2b68033006e00e41cb88f7055a165433a848ca19f0174030891d21ee0be448a81f5219e187c35e50f78e420174029801100c2419c86f822921eb18cc74750f3a1de083417182bca1e31a9435c50ef8c6643b635186b4a1d719ec2e886ff0eae247449d826505fe0dbc40988e1111e1fec46985ed063a1d9c272895c908f22cc423448d891a2522874c5050ddd436e0fa90daa1cf07d486750e585fe0c5a871c3110ddd43862e68ffca1bf0c1c137834b071e0d0c0da8fd8a1bb4224864506780be017483350db8cfe174438182fd069e17ac86cc3171127224c4598800a1af0c1c1da90d5873a0e1a869c2611f814346019803705de09ac15450cf8e06174433f82e504ba17ac866c2852197224446387eca1930bf41a78330a18f19b435c50c58fee2062858c39705593ed67da86d0a15f0b14165838ea15b0bbc1ce509b8d4e09d41da82e09d2b12943594e8f8d461aca61dc037007239ac74a85e71d1d30de3518616981b1c7c29c874897eb1c843a547558bb21c2431e85f88cd319a44c68669006600e4857861f17ea1d7c3aa867309121bec33d85d112e225244ae857d07da1d9c4a085e8981322cc4494beb8ec20b2c1e0479391821e4c0284bcd897e426c02849419122231c46c46d582a601c2334c6d50dba42b485786490cd21ae45fa8bcd12822eaa5f4c2c704512eb60978514975742cc5b7874c96eb21b43dbc8cf0f6d2dc62a1807096df057485849418cd21bec33d86330c3e17443aa86e50dba19cc0228043009212a45b787470a2e254c4c2869d12d2100c61b8c3b0e2e41f444c88e1111e234c2f4876707c615b423484df090a250245bc8d7116e1b425b7c673008619a402484a9008e011437386dd068e24c45b88bad16de2eac24a895296e319cc0218669009212a44a98be9008e010c5ba832917d612545b84b75981a12545ba4be98092011c604832917d11ec646887b0a187014404c879b0f211eb63fc88890f5943060748124a17f42fc2d485ab15ed)) (q (ReplayFast.packedGroup 6 0x475e22486a109410df61be86eea107111c84151d5a09219da8e9c7f910a5474688f838ca39f11348c5c6a9231546063849180a39b19542aa51cb8dfe452a432c85910c9472637f8766a38f1a043b351c58a46139a8e1c681200d470609084030a0546fe10882bca113422419851bd8ba61c6445c4fff8d423ffa8ddc7d511a546e632b915ca36f19d415551b586020dc28d9c1b323631f4c44151af900a1b428d6c24b045946ae30f85faa10305fc0be8383210146a60ae8368a34f05941b851a586f60612150c2a10ced468e0a8813a8a03131428051a185fe0dd28cfc6ad0ced467626284e6a3370dec1df519984de0e1a8cbc38d04ea0f0a065c0850195465603f8fcca3270574038512188a244828c8c57f0ab1460638e9180a31f23748c6c7cd0329462e20a84a6a3130f641fb51878e0a22e28c2c82b109d460e60485e8a30318bc30d5175821e064a30dc6150c361974355904322ea089a8bfc6ab0c2945f60f08202a2f7043c27791798ece45de42f88dca2eb07742fd517387aa105a8b8c3ed09ce11cc41f885ca2df1bd42648523215d450e2ce9142a2db10fc30a516b8a8218e43a45169849a089a7fbc06d099e3e0c20485370a22144c07b8ff6a2cf11ac67745018a4614028b2c68f0e161db28b1c43708721d222fcc6430bf1458634883f51f29457e13a82e0a2bb1e2c41651458d1e4512857c3ed215d456e04180c2a2b31c1c875843f0e9940fe222903ea2af009420c48a184aa0d8a435c4490992226c450887b109221ac2ae84a1033a140a8aac50110ce21f28a9c2390f25454613a8386a29f020c065514d81ea0462842c67d210942be2bb90af1155401e8038766a2971a0c3b35149824e451e3db8784a28b1c2c7ca51438d2a1db28a0c083018944fe331876ca27b17343a8513b889a129a457c571088e22ba89cc5e9226f139c89ac85f112944ce2cf876ca2631a542cd876c919f12cc467512d84ca44b2897c4570b32158a896c76720220dca895c84710fd449634a876ea24713242be84470aa944862cb8562a07f1d5c132903ea203093c10550eb8e0e1d2a86fc4c7218311242aa50af89ce425e42d887ca123133c2b1508587da17a283ec67b0ecd418e1328376908b21144338500a057037c0644fff84ba229a7fac3d508353f463bf87849157111c4554fc3808244927dfc04122453ede3ad90909f2f1d847df4f7f8eae3eda7bcc04322413dde2ec90de96e300545b84f69861643aa7b3c4471f852fa60198ff4978b1d7c7b44b6f80663f422fcc5d90bf1238638b907c91af1d7c83148d180923de23c4c6850f11233e34e8f66918f1c9c7cb48c58dc22f12460c761215d22fe3ad8f7e917b00f486048bb808e2fa245ac25516dd22ce38f910091631d6c84b48af8eb24212456c1531ffd22ae3ac902a823b00cc08e489984a20d8a1b9c75b06e517a62e885e8822300b408846058ba618120fcc02f03f107ee01781fa83ef00bc0fb43ef80620fba04ec02b013902660158098813700ac04d409f8056027a093c03d024d049601e8124825300f40944123807a048a08ac02d022902ce01d80b2816b00ec05a4213807e084a10ac03f0429044e0168112911b1d6c7bb440580821012303c5d30c0d1fae46b87ea90b3235c42c47d591c21f523cbc8e10f2d218e470889890a32384431478391621e0a418c8b110611f9e45887e68fbb22c43ee479f91621e7a3d5c8b10f5520de4588850906b22c441b478191821e023f2c8c10fc91eee46087ba9057230441a4805905620123f9c82b0fe51f4e41587d28f9f20ac3e743d3911a0f4a435c88d10d5217e446885e9083223442047cd911a1f32453c8b31155076e46381da9123231c46247ff918e1ffa42dc8c710b5222e4638890903f207c4454833903e20ca452c81f114d21de40f887690ab207c42a4839903e20e2444c88911491fe644487f88fbf22243ef482f91a220ba3bfc8cf0efd221646788848fc7233c3f146d1917e1b42416c8bd0da11f5e45d86d08fab22d4368465b915e196a3ccc8ad0cb50f4e41683d283b71f5c0ed47978faa076a028c79900a11e463cb80508f1f1e4402847858f1e0142005c78500151e0e3c1800a8f031e04005512987da19f43808477011e0ab40f585ec86df1d6c1b743778eb60dda1b8c75b06e10dd63ad83748ecf1d5c3b345598eb215622aec7590ab915563ac85548aaf1d642ab455b8eb2156a2f5c5d10bd517b62e885ec9f7b1a147de51178092445a88ac043222942e634690b8a177011485d507f808641fa61bc5db186d449e34590f08cd31d74334508f8092423a84ac26b212941e63ae90789fef01147fb5005848e4012052c0e30149410e2ec9042a007012480150278d5a409a7c5c75d1f150d9e3af83669ff31d7c7fc4fed848e3fb208bc035022d3fbe1268fee9fa700d47e94227808e089a114c047045108ae023822a845f011c117441b8092106a20fc049083d10660248418882f012420b441d80921072116c0470459081601b82049eeb011c7ba45678ebe159a2b2c75f0ac90e3e3b0838e8ad71d7c2b545638ebe158a2b4c75f0ad13e362cd8f8c8ee31d743b840a9806602a2053c033014d07a62ef81e887c317741f0411b806a046a063c043018d032e02180ca8c3b176c30e4fb3806a3eca09ec045027904fe022813e8283) (ReplayFast.packedGroup 6 0x81c3258bdb17323064531c35314c54d4e99593310d2e187c99a932115ba3122995c69726554d462ec85db04b2192c036836aa69f17642ef932ca69b3e943fd4bb3981630142358b5c97032ee45d983151701312662487330e6a303a624cc190e6e31229a5c77b26614d2621f864aa68f02e4255534586ea4d0e32c855aa68317642ef8253040d4cfe84b84eaa27319f41f69138971b043c1f68b8ca66f16a42648556a6634cdc34b9330a67b17642ee83faa663199c998933985ee1ae2998d3352661437638c83a71026084486e533793c64cdc2b68391158a4ce45488a0505fe0e940b2837110361f348ba8b22a6731a5c1c8933915894cee0878b22a673199c2ec85db26564cd499081d300da01ac0a8864b17b61ad417783bd15222abc1a783a118054cde36b86970ed92f6e36f86eb0bb6177c1a28347077608a25cccbdb17320c5460c533580ba017c0e9415982b23fca995d32b2667057402e81d2a6631b7c36b932b15ba1d328b1c6df0dae458a997c17902ea40c2996c251040d4cae9909284a6530bbc35a532785de1ae2992c4951f854c8e12c8362a643019c07280e11eed4c7e0878b18a63b1b5c3b6531b9106422c1b8531988921562836c43920d91e563ca852ea30b10bc2e18493080a461425c53178cba199416e53158d263e52989c4370a9541b6126906ca6230f541fd4831906221ca987c4570955143e286850f0ddd184e30786130e914c360ee8202a617038c7e6530985763a1a983c3070e4a0d12982c30d04f20e1a8b4c61d22d21852981c5ff04a63e52980cccf1d020a0476252ff81c6122297ec68b01c2122a97dc0dd22b54be6022804303894bde0bd903925e14bd6977838ca5e711442cb8566a5e305ec977838ea0731bb481c52ef8cea09e413d8bc4a5db039456e52eb89921572974c3ed2581481e3839206a5cf1c841a251c3a24615f48e146bd83ea4b1a35dc6bd0cba1aea470c5d311c141e63839078a5cb054409e52e3a37a21f2431c86311a540e62b5845d20714b862678510a5bf10543918510a5bb088c1a352db8e4247d296cd01f02f619d41c751f58ec247d296bc17b24d54b5622b84a6a5a7093c17c52d18272144a967c35b21c94b361838386a59718b474752c991521fa2963d26905fa46ba962c71f0a721d243a682590a2a231c8818362a587302443f52c18bd211cc95fc84111294af6344876ca577094c10552b9887a0ffa95bc2fd0fa94ad6317874ea567211c24f52b1869a14743a652af84c20dba956c7250ddd4aae0ee8226a5531b8c1c652a78c92014c03852a58e821cf4377412b80460074095924e81eb03d408d527d862a07da07dc41b082e3fac91440f981f603e4377483980f6036c7e680a724de030c22686ad24f91ebe41c87aea5471aac16c52a18046007c06e81bb02a2030c10f813aa53f03740db81caa53b138c0748114a53719743358488891f123c3318486a533120c23d8676a52f0c3413c838c9fc70fec1fb86911fc54a5601580d70f094a4e306850908354a46332867509154a3e343864aa51b138c1e883eea517010401e8e148ff31e443fc82eca5130e8c1d38a9490670fbc41987a2a50f01bc0368362800f048c0038212a50b05740e9528384ae1d42940c439083949fe32e866b091549f634c91e08f6b20cc3da489982ba226293dc0e115b940763938139203a41321a4c7250d56089430b434186921b8c1a05279913e1f5a3d0c0fd0ddd07e60f08206813f012c027842107f60fdc2f0846103f2027c3ef87a0a4ef17d41fd48878f56221a93ac07d014d49ce1ea8ff50c5e0fea3d3c79b0f4d17be2f783faa4e317c41fd526f80f6036c062526d8dd61b7c1a3526b88ae15aa7ced11d249e144409a8f9ca4d30bf41a78316a4cf1c841a15265877a03041df5263899e1452930cd951b0e0a04632525f89b21bba53dc7010e061bd453d525d9f6a22fa92dc759167949660ac836a911301e405a44bd805a00c40178d88896f12dc02584bc90a7222442952578f22222431552558992131458a5253a4a22a443828b22a4a31bdc37c8a7ca49f447428a517b8dfe45ea926c6ed0a290afe13282be9feb10d47fa524b8596037c17c4a238cf61a0c5115249807200cc24451ad86720b1c8d652478802140a922c4eb248706643e78860a48309bc91d92069f231d841838f90a47f056c7f9523d84de0e2a91dc6db071948e604b8198a42f0c1c90b52378a3e043c26284eaa46b0384055523382a20502918c0dd019148be35482230c3948b6088922b8f621ee2914c6a90ced489e0418182a44b1ffc18c52238ffe4886382921f869e0bf490ec10f063147f61d491fca37b0bf48de51c78dfa471a90dc6fd2295476633e91d8a4330bfc1b85217876a09d41c75215888e11da909c53301d22dd40935211821e13ba907c8790f8d483607f84d90042060a8fec1210e3647f2905c7070e91482688f8386a40f1a5c1c8876ea40b08941a5520381ae1304900c84d013947fe07b813c9ed33da4114801f030547f61a782fd066547ee0478488a3f307ac18f51f78d2e1dba8fac3070ddd47ce2e58472a3e31aa439184150c2947be0fa87030bd547b617e88b8a3d71c1c3a651e98e2222e28f3c309045147963298766a3c709ac16e51e184d619da8efc1f5062d47760b391db898e155a8ecc3ed0bd9))) (q (q (ReplayFast.packedGroup 6 0x4c442f0809f090211841ea8e03085e38142188e0b24e24ea46ee8049009e057c157904316fe19143188de11bde153420c81d7062a16fc24881fb27561f8204fc4211c06027c988842f1c0a10842188e0b0c7a4d9204fc3d50842380c2178e050862382c9389293275237745d18ba124fe121c9888fe3222e2e9c3188de103ae027c0adc15b2299027e703842f1c0a108463b93a91bba0f5402480391aee064404f8281216637aa9d5c855096d4ea61ea8e03086230cc70553a78d4a11343458676a74b0bfc568934d06314e8e5e293a182fa00a2418c681088e15f423943ef90620fba9cfc68b089a43f49cec2c52737037c7bc519d8b1e46729ccc44508e54e5e3839142a72b472417e91baa7271b64370874c918b144c38f88c50a214e469c889fb13ea16cc4fe5391a7222bdc2db8b26a72316e42da8afaa6c7055c0e54fe39fc60fda16fcbf901da4d8a16bc2df0cda0b5a7f1d2911fc54e3e2dc80b11a2e35c427e8d6ca70b4e142424487890e122c3489310a71b30242f6538b860e45428a0c0dd22814e26010802509aa06042b453878db60d1259ac0e1139301f47e649c3938615bc2ba857313912c3e4e88b0f0b262cd2978c6ed25e10236138808c9eb735c47b084951eb54e1634c8fcd091d4e0e3708b178db21d22564c0e91591276e0dc856693872c5c4ed857913852c5e2c0857b162d4e060a9833b02754dfe83888730a654df62568ff526423fac35484aaa6f70fdc99083d7094d4de634385faa6ef105c61e841a8f4303fc3d0537180e64dc29bac0cf19494dce035806703a54dc6067809aa6df1a442fd536d80d6019c0e5536b885a41c29b4c43700e130be03c8c2ea6cf05848c253658b9a057c2a642af887e4d82152c2a50cca0aba9b1cf9302454d860af8bc0a55b008c113822906164ab2305c60b0d4e08a29afc5f50c954d760db8838a6b71a1c7ca4831906214ba9acc60f04554d5e21e83faa6ab10e420d535384064c54103534b82c21d1c21f854aa6730384053533181c23f32990c3d5086a0fda5bec0d708d6026a564c14516fa2b22986c24b06c547fe0da91fea58b01cc06780b4a4ef18f434386b4827b03e409e522b886e105a901c07b01b6029a900c2531fad2426484890700e1461612c836aa2c701f45b74fbf801e005c0384faf83c20c42419c00d002a01c2004c009000211c4419809a988f01a42a64c43916e226c3044c418e3e1c7420d4c3d8d52185a61cc07f010219da619c43d24ed30c6123930c985f125405a4c29867e3fea613c19d056a02ca5fcc19d11112ade0168ab697db070c8ad4bd98d1a4ce25ebc15523fd2f4e06d8fcc978300cc0708070897710a4069846b00e6480425d4ad1874622fa4d8c3d907f926a63439054894b26c425289a90b26163c4d549a9894a27042ca8ad0894b16042bc857d13510b3e25184a50ced0b1616282cf0ced2ece27e812497530a0404e428b804e104411442838506194c1454ba78872183c88b45f38be640025ccc02700460fec0368118972f01a403383fb004e081a5c9c0f721752e460348fae971f08a45c6c01f01852dfe12c82510bf52df6915811296130b24114801f018d2c1e385820682171a5c36b810b0edd2bd615382ad01c6029a575c08320612b66022804724d92b3e0a28ac981d2048a55bd0710f66044a53fc0db00f6030a53ac075013129be00a8055014d273603d80c6936f1ef409249a7914e20641ba495580ce01941b5423380da01bc1b5410b8d2e1b5c5cc8a7f15b227340ae81cb269e16fc2ec85dd22860ff40ac810b12aa269c1198c43185e2e4461a84e309ee2c324d3c5db0bba106c037916306d5255637486d7258a231c1b242338bb217741fe84bd0cce1b7c33786e9094e144411989b714de2e3c5e9814d12aa13ec5d481bb16f61264579495592aa269a537c49309ee2baa4dbc5d90bba0ff425e8b97187a2f640a68041134e13f45d781bb16fa125457949a7885e2b3c53a8b0715d607cc25a87948467269c1198c3309c62e5a119c49309ee08ca4d3cb8f09c630b2119c5d914de2b2c4db8b8d15e9042e9a781590bb217741fe84bd0cce1b7c2df866f0dd2176c2ef86d718822f5c6238c3117262adc3a492c504b21ae41778647053208a420d8b6517da129c61c80d708d608cc2498fbf1592042c4d34ab78cce4d4435949cd97321b5c34b89cd14ff17343b649cd94fe1a5c36b8b9918822ecc1c8876d228616644e64a7f97662e641c885d90bba1b5c34b876d228616641fe8c15139a2e4c61883cb17f20a6414a8b6517ae11ac18a8a6a939b305453f8185037206d455b89cd078e2e9255bc3c7185129fe36f8c150bb217741fe86d70e9a2b6455b89cd0e6e0f1c5918a7f16122cae0a881bd03952c265bf84e3174d2b6602e932094ff2e2c2718c26939b1b5c36f874d0dd2047c28a84fb0e6e17642ee83fd139a2c245958a7f171a2b6255bcc33172e2f0439b84e3138e2c440b48ab6982b055c7f9437186e2064c3e6881a981f052427d8c05824a2dd42974bb3973216fc36f86670bb2177436b86970eda450c2e683fd182a1d3460786b3180a10ac60586670bb2176c13e86b90532095c5ae8bb30c96035c9018439000a301c27b9184a65703c408d4b998d2e4cc49a5932b26a61ca42ec85db0bbe073499a932103a601b4035815102ae) (ReplayFast.packedGroup 6 0xdcaa5ac89f11c152ce3888604a9630d6ca4754af874246d2a56c3ed169952ae95f949aa9470e8c13294a2a953139c42f882ca94f1a1437b81f507da4b3c44985eca94b174c34e88a6a94705a4a4594a1903a0dcaa4fc4cf0ddd527634e88a8a93715dc90a549990f250e2a4bc30b005152561308285121e4b3a8e2c4c523894fde37b93f69fa30fac1f38fd0a9274d143fd54918d5a115c33b548f85fe4872a46c3fb091d522e0b49438a9131c941128346a68b21e47d29344a90f1f3c0c954858372072aa41c6ad094d52063d08188a8ff50e49078196a8fb3b0ca148ccca8f73b8c0ac8db2a8f34ed4a1c47f18f9a1fc2a3bc24b05ad51d643c855aa8e7518ca38c81728df156c32a88b8a8db05a44fe546b831613baa34c71711714fde2e9871127ed2356979912102f205d446a54678a4613aaa32d32b1b39518e3ad887d110622e4845865706ed518621d83f6a87315dca1c486b880621ac470545f829a4dfaa2ec4c70af6516e224855aa8b300840128180a8af113424554558ba21af27eec68b1fb9514e2bb942ca3db1c548f654518e4630daa27c9551fb10a1e04b8685050d5136035806505f106ce05885b70365512e34288a6a893095417c4fc389263f0aa23c3d708bd511626385b7288711242ae4aad8b6e22aa547c06700ca0da2532ca65151e0d3c5564a6586a62992a20d2ef20720e32a1fc675071950f66cc8e31031632b2a1dc5d30e320844298542d8e020fb4a169439898e50d2a1bc30f060e046c1b28d9ca253302441f9128a86b111c2ad54339872029aa18cd9d1dc2138c76e542fa4d2268a57acaf500fa0ab2a16d2c30bd950ae226905aa853038c05554278cba50963358484a8470f5c1fe542188760feaa0fc1eb258d507634a9072a83738dc0c68d9e8c2f1c7430b538b876a4e2a9fcd30327f20fda81ac0212069465e8cb8388a833014442a84b8a82f1c2431791810bfb17ec2fe843507aa1a441fb541580d201b40e55413940a0d6c4f64ec79d92365c2708ec6823b38a40c7818d194604746c954119b4e38fc0c58cbca807500c548834f155d503e55883a714b95036024841300514c4e1258228a2db152c989916ca81703940e552a3844a4a8a902c725240950266098c110fa9501e045807d091550162c8857b15bd500e1ad835314cd5006263855aa7ff0aac90191e287bf0f7c26c53fd94b60e9c557507f96762cbc2d98b00a0170b6483f82e096ff0c349dd838e82631a3c38593030072176437787a120660f6433b84d902620d0c618860b201504c6385868f16fe080c1b5900b0262182c1a553fb8a9605540b08340a7f34c0c037843d040617ea9fbc759098e22da532c35b14c94fd69779039071d4c0e2ff930304054fce44f8608a7e30c1c1db838ea7df0bbc81353ed8d161a9422690fd094e01ec8b98488a0b71ab482d53eb84ea0ee41c753e9889a1a2c87e807b09154f9e03e80a8a7cb1a3435c480b86620af43fb880aa7c71ddc59153e195720e8454f53df817212b297ac17b25e94f76139821f03d14f6e17186baa7b315942b384d708ba00a29ebc22303d14f5626a845b0ac54f4e345845122421ba433b53d18d4a12aa153c68d04de0a9a9e7d3bb252d4f36132869f134f1d6c4d353cb83ea4abc9a692cea7930b9412e910a9f0319f42e881f504ba22a43f48f80a78f0d3c1d08edaa78b1a9c13582ef0d1a0b6480082a6a787133c46353c184de4b32879d0f310194efe135868d0ced414e346845720a54ef62679120a777007c011818291af1dcc33188d6a75f025c64a507b8d2e09bc83d53ad85fe469a957c2ff255d3da67b4822c9887174c62152a78c8e4a9a8e8c76123a148263b09208a1031d8484043ef88560fba435c5b710d5447e3b0911e87bb01241ee52cb8d224b2a7bdc42f1ef5382e2198e0aa33b1bf48ce42df833a0b7a956d0412559309e03c8c268257017c09550af8e0242ba7bbc65f1eed4eae0a493aea713109c9d54c2f81a630ba5d4c0d51751182e126860a976705245d9529d88b64e22584c0df16114a36213928ca4fb052494e5273847a49f28b5c43d24e51e5e38e916a83b7175c0ed45d58bae1e5a1e9c5d507a54d7e129935ea4e310e49385359849a4d62470c69d11c14c4634392caa4830e44920522f8e4a48ba90dc593243522f60a288bc9177092445d411d82ae04725e9c0db275901ee03d8bd2a557091c9555173886a4c424e6c0db139919a621a91728cc31984334500583ba4012801c43520053fb601b8feca7731ab406082e0a59f1be496753b78c7e45829dac81d06e94ece392861c8a9b10fc2a6418784aa061a9b7c24f040514c645b8807066114b61fb936f07f50136296804d0a614ec621780d90f094d7e21e935ea75f13f40768126a75b01ec93786ad0185456e356915aa75713dc2498404a75301bc03486a705f14a4e38485faa4e3183c20c514d8d4a1adc821c66309553f8e29c85129ef7170c24c84b89c1709140a787929747038c4e449d781be456a4e8cf7b0971270603e92751f9a40b40c4409f813e37fc2148e028fc3006c1fd463180360fda243c65d0cda0a9a240c3d707ed027e04f8e01084a380a0fdc9c313a227042c289d683af1c7c28d415b8116022433b409fa6420f542108e03085e38142188e0b24e24a4c5d18ba1013e056c6bb409f8842)) (q (ReplayFast.packedGroup 6 0x1bdc17f8169287e156c32c86551f6a0dd2ab3c66d0555558e34682a8aaa30fcc1f054a78d1a0aaaa4bd38b260a08a2a1fc2ff0dee21f4441878b10b61ffc84584eb06320dd43988657105950de1fe84409613092458453cd8ba64f324bac0dd018904c64ba8131286e50fcaaf86970722490483d817b243e0f0aa1fc131286e09bc4ba94f1039950de55f81310dee557c543835b284629549d2810f13b9508e34b921f8d4e4c9a531c309292d26c6a1189b10ad504c65158a6302621bdc4ee8a8715c22a9c90f810f012e1644922c80320671f340cc4a639456277453186f72aa22ca404b8591098a148c543810f2489298e515897514c60e741c98727099e40cc0989492a37f50a435c505982f63fe27c9cf9301693e7e12e82e5237d298e39490591f3e15141b28a631dc2148c5944f9f839a4164531872906ca25d4a53813102f650fc71a8f9f286e27740c580a9196150fe0bd943f203d41665158131294e25d418390590152558c394854515c2277459480970a46332aab1c13112ea529caaf84cf0e4e40cca49cae1168227747de8a86983f307ca4954a782622b8455f955f14563eec5a094a7150d524ea8f8ccaa2d33e949574f97882a1c8c354916892eb524c098955112ea2cdcaaf85770d12559c5158391248241ec7dd816307022d04ab18f96aacf2a1c2cf89dd22ca3ef45a0556383d619f4a16555182622b827d1c3bb1f4553161dd93c4a8cb0e94a624f8da5721aca098d5512abe558c2cd84510d2a1d740988a630e520d9437b8a87154e2774087921f10021fbc7c68391145644c48b286d70db22d042b493c906fe295435386769f1b51947c6555182621bdc5438aa7166e1d6426389dd243e1fec95b85d10ba62d049658b429ed71bdc26381692aa104c6ab181cd026225e44ba8b29150e0d6caaf869513ba043cab38b3729e205ec2cd8f6aaacf1c4c29184c50dee15ec275885710be21e446594e70e762bf4ab2c61f20a9558eaaf94932aaf1144aab550b8eb62054a855527aa4e515a819c5d90e1647d2098c13108a2557c7efc59b212120a63af86a71fbd04c6a4983072abe1c9c37b8729166e2a1c1ad89dd021e15ec414839f026244248108955849605741b54131873e551c5158a8713ba2cdc4bc83070eba27fcab194d3242e09d43e493bb0ffe04c418f81f5168120a659b89dd0af62a1c087897512f20c1c34a903314aa25542bd816729a61f1c3e68879105251141e68afd05c6449a819c75d0e4e0ed490b938b0d4e4cac5c58db72ac2056c3b48f910f4240cc0c1821f221125564ff83b72042551c4aa8159145651241728d96a9272afc59b8a872926277282ec0470ec21a2c353921704ea087c0b9952920b9558e1d58a54aac31a9c82f555f8eee2d1a04ec073019e02729dfc6a7277d557621c8512aab7145428984d10831530612482f8a93b174c224949ca73f4e7c89346e58a2a144c37286e909a6134402494c0aab3148c6d255578b3644c4aaac6d90ac5554e38585feaaa315eca39554fa69a4eb2aa6c35b27495446a88838eaa970dfc33b550baa1622daaa4c62d0d6d5306a608676a8af1a2ca2b54b182d650e28d5c1eb0e1646aaa49c57b02d2131c37b82ff292652c2aa3c391278148b607481452459451e8a38124a8e71d6c38a83a1060251cca57548182b65202a06d40d22d1311e56e815f188d551617e91af243d550e3f9888283a3057c0e852b78e2a4adaa9dc56f2a75478634b810b23c1550621d83fe9f5b3eb49cc553f8e161a3c2ff553d807200dc2ff4a6386b6298aa9dc5ab21bd42be26390aeaa7306ac6e65467898a519aa9bc3a313d505f613a86a705de4444868875f076a485c16c817f02fa087c818903b277d54d60ee82a8aa67163c2c989b2aa63174c34e8449114d54be09b84d3020154b63168348a3d3174c8f4552b8d4e0f0aa94c6df060e0edc9f8817720ce05cc8185525889a1a9434584a721fa45cca928488a23f1c9c88f552780f612a2a92c0a10146030aa91c35b14b5548612e82e5050d547e61c80a8a8d7234c43c9439098e236442d88db107e51aca4d551da6423e52a8dca1b05ca2922a8cc58f0af22b7aa6fc3010dfa537aa8bc3b725ed5456219937eaa2705ec979551184de0e72a87c1690ab5543637e8757098a51a2a85c6570d9a0dbaa6fc4c529bd54260b5816513b1498e29c871f24c5541e08f820d0695541627c88b8aa070e741c555018af2476aa00c579280153fe3849302a9fb15e42c989d8a9f710c43c954f98db215a2a7bc3ed273153d60878926a9e71ab425554f182f64fc2a77c27507720e2aa76c1eb24d153ae38e8614a9d31b6c371874ea9cf16cc86f54e5888a229aa71c19d1ae540fe34086a1207d538635088a6a9bf1c6c7bf54dd82d2516a90cc1632431187602380490c39536e33a82a88fcf084c3f387bca9b301bc11454d78b6e437aa2dc4c728b553560b19216909b213425c54d382ce064aa68c307071d533e0ee8228a45b48b40914885805a00c4277484b8b7a221442554cd832e0c743ff87c8a8d3174ca3454cb82d22cf40b192f2a993500c1b28c151b4d4f7618493dca98f115c2b354c582d650e440e9218a1c7009401390e2a987217c40154c184ee09cc01454bf8f420602a5ec45720b544d689a85eca97705a4a5b54b987764812a5bc3a304ca) (q (ReplayFast.packedGroup 6 0x7ac1068569077a293c9e38e370c6a1da459086a30e4652022a8d1ab13965584592810b0d1229f4394925306420d943ae835307420db43b98551162a487c1de8a4f1dde4e9431a818d03222c8471b8cb30d46056c07082931fba029a2a8d1ab139655845929165163a174453e872924a60c841b2835307420c043ad836d0e2a46d440b87ff101247b418b90c903d608342b483bd1dde154477845698d121a9c13582ef0ad2565c16d5561a3561ca49f1554f8b66470aa94c68b0d71547622388a6aa171decaaf549d8eb25272a57c7612ac12dfe13c8b7ea9231d7ca484fdd8ebe3f727bdc0d31ef5309e0688c268257015c09551d98e024762a38c6712a5142163809084a7af0c249eb51ef8cfe47ba83dc39120f5511e0f0932ca72b3f5c0389219808612b28e6c6ff2729436633f91ef03ea43628dcd3cb163946ae3bb8330a34f273c4ef84c51ed53be633e9398911b1ffc448831723561cea403d4c328cd18d638a8fc106a2206439a863486a30c04a8e8fc08663562c403833106a21ca41b68321111a3be4549839706ca460e60a95a89df3164439483210b3245949ea83fd0c320fb4545810f29912236403833106a22ba42cc8a6b28e21fec7d294af02c644fa403c33106a21ca41b68321136627941a983a10ef604c42cc916527aa277c1fe83ed06ca3ba41df81b9227d1866394832106a60d9477c43318eee0cc21bbc265202a3f02198c331167e27641bb8a2921a6205c3ff947115090dde4ec8689150a51c43fd8fa51f82487c52943318dee1c54180875b098e0ddc4468577234e3dac4f289df133a1c2c1a886f70e2a0c043ad83530742434ca858817100e47a419889e1041a18621bbc4c706a21bdc38a83010eb61a348c18577234e3dac1bb899313ca277c4d0875d02160e84385950b100e4324106861913c2174c10892c7133e07ac353826b05de4efc16d85ff2b7a021ca2351a7898e1d6c0b4948b237251e2446c4c706a21bdc38a83010eb6286c4d98261280a05a444651838eb626cc7da8a6a9ee7163ca6f48499092206a7b5c6f70ba2175c1f6867d230519462638579239a1d9c3278651117221f47b945698d163e2c2ce86b90726459414c88cc875f043c9d243518eee3dac1a88569140e0ebcaa789e48ad3562caee83511ed616748a186d92bae51c43fd8fa5234e27f4228856907424862aebd5dd2aae2762466c48b091e49fc227935720d50d46ac595dd2bae3dac1a886f70e2a0db47c5859d0726555c4ec9471100a2334aed55ddab161d6c7b587151f6a131c1a886f706020db44f28f8b0b3a0e841c9950b1186576e2e7851d0e76187c83586bb053249faaecd06b0d761a9ca264f6b8eee3dac549955715093dae7b589a08caf21f444188b92116195c1ba558b8ef604c2446c88d102e562c40d55d793ca1ca47b58b3f0d1611449de8597090a173c21d81c70a9557564d0859114d5574e4f2857b167d476e2d4816923b5574626384c5164d54f6347953cab9f025c50e539987da4e627d6c4451f594e662599398aa9f553ca3851a786020ebc8d34377875e0dda1b7c26506dd56d639195b4ab9b09b411343f987aa0fe2ae5c61f26531a343539328ab931a9c35a55c78b4e531a4d6c6810cf626b28eac6a523a930160a48c04a9cb1a04a7255c5ab42205a8f0c75d23c1570e34684570d4a43c482a84a705ea3f5aae0c54b0d1610fc21d9425a84a41aa30cc6a30c314ffe13593fe91af166446b55bd8d5a56f2adfc26b0d4e0bbc16c51b582d246d2adec0c105b556ee34490f0ab7305a4a1ac57f2869460e3eb8733230551be0b4946eab6f0994a3c55b5882a146aad9c6a520d553762bd94dca27f15942b386d9227d51c637b830128e152a6331866b0d6946368c6881a8c6b227c40946158c6a1c8c351840d0c29175e2e883ed29510c0e2eb83030fa956be34890372b5e00a2ad8c7230a2956be1f98484ab5b09bc17c55ab82ce50e2ad4c351021e3672a93c44d2a4d569e1329010a3c31ab48f055a59f4a22fa30dc7230c355556aaa876cab3f1a8c391862d0c2955262e8867d114d51c61a8921ca73f1a949cf4ffb8d46552431687231ff630daa31c0172b3d0dde180875902d6518ca388376a0230dbc8088766ab471a8caa455a18ffe0c5aa33c6f728cd567e02b8118ab3b07d4a16559b881e0f8230cc6870c5a1862912d22511b1186e7ca93210c355476108881710120cc27dac57b1f69524ea498a2a8c33547430c55998046060218cc10f0faa0c625c9c4cf17263e0a8e6c8d911a622e443c91cca7e74fcc4345593899e15acac98ff8ab2f480c1545595902a1e1c8f2836eab2711442d3556b8b26537aaa4c6872a914d0e132956a86ef4d0c1bb43198ff60c62a25c75b04c2512a7efc4511fbd512e222944a97271c8c20a92df1726146aac8c24d0459518e1d7830102d6518aac7c85f09d5563633f8798ab1722e43c586550ab556262b69164ab0f432c885558580fa4ce2ac1c1f523de224c18e55278d4a549cac0d17309094d3617f826103ea0dd49a6831caaff30243f79085050e187c9ed557d83ea361aabdc4cf1f2155e627590970aa955de06086ad2aeb416c33a82dcaae71a243b955719f4a223aab7c27705c155b680b945aaad71a8422288a8aad3187c30354e188925382a1fc7670ca250027dac4c7021e) (ReplayFast.packedGroup 6 0x3e22b4d50b16891376344849b8e0e1db21abc2991745098e187838e83db29f4079c5fb0c3e137407985690aa229a44d0839114221bdc190872906ca0d4c38a877b02621a240f68a6b0d0a025c13187690b322a142638305151618b4546835729360f8c2ff930303d630c400f80230152046c64c8c630422138c51c873b0d4e232435c87ef05c60a0a1abc5d30eb220f441d889d117221e440982fb286a28e40b1816727d627b2182d08507da52aa131c4dd01e607b4aea8a6b0bf6459454592b907da18620f6c0f309ba1a243bd81310bf6187c2b4855114d226841c88a111252249437b83210e520d941a987150b3a459454592bb119a549c2e8867f011e01ec5399557150a1d64263857b089239e47818d4b03e207b4069849b0932125486f8efd10fe21f44419173114e224445c87cf0c32098c1ab83051fa117ee26e80f30ad2154453489a107220c84394836506a61a242fd856d2baa15ecac4876d119a2a1436c86bb17463e3a2fdc77b0262268450885fb1e1616745358097198250a435d45fb8d121dec09889a114221bdc39987d70e1617ec7ca9165228607ac1f1859914d6186c542885b098e139a3ebca8b0c423a3c546461b812e1a147d844eda052277a26ec2fd01e615a437b83210e520d941a985510e2a1dec09884ed09ba186c8b287d7134a277c1c890d913391f5e90e87fb0fae1ff4263857b28111ff640390d90ffa0e445fd8aba900f2ce49de8b2c8ffb289c9de8a288faf043ca64859115662b8c1c890d91435186e17e856d0ed21dac2ce85990c36043c90e88030f9a1f5c55e8adf072248e451447d7982a2e1230dc2fd134a26cc4ec8759098e1f5c4ef861b182e507c814461b8bb22694316863f13c2174c86e92c7133e07aca5784810bfd13762a8856901e613b43bd813105fa1bdc1a987150642187c39984dd0ada1da43b5859d0b321ff440389cf136627643ac84c70fae277c814861b03d627842e992c6900f043c90e880310be13ac27884c707c62b7c8a283ed16711ff64d28abd021e487426386d1ab1e200a26ec61f0aa215a407987290642459426e8391134a2b04087862115861a8c83587fd1565137607991650c3e1ca419084dd145a2674310810f145e1a8c83587fd1435137607991650c3e13b43bd813105fa1bdc190872906ca0d4c38a84dd13be2cb408786d115c61ff62c894c88da3277c9de95d916723fcc5c244dd8c3e0bf407985690dee0c84394836506a6154438a862103ea19fc9348801100a30243f791d90bda4f2426e8ae514b21a9c83544dd8d121db436991650c3e1bdc3518c3720d63fb436884dd1cf113b6262852305fa03cc2b486f706a6154438a84ed0e76230c42c87fd243a49a44d281eb07221a244ce90db13be1c2c8b285ff0ada429a276c2fd01e615a437b83210e520d941a985510c3e13b4446810f100e4872446c4c50a4613cc3bd813105fa1bdc1a98715134a0e443449055133a26f45c3859d0b3226cc4ec875929ce469c446887c970f45946088c130d7a277a276c61f098a0bf407985690dee0c84394836506a6154438a856d22ca13b44d289df07221a242e88621133a1db44f081f50da630dc9638fed179113b62b6861f098a148c37b810f243a1644401880510be13b41f186d10d2a5092368d1650c3e2acc57183910d12174431085e70eda1b445728bc90da630c461b40f38ad21bdc1a9839d01e6148c26284db05fa1ddc4f2810f243a200c42f946709da15b4ae9859107c62ba43468451090903ce07984db8eee2a4a079c0f309b6542a079c2fd0ad20e5c1ce826f0e521bdc190836506a61c543ac84c70eee279490e8b850ff6046c99580f3256e008c1c785d10ba62d345a88ffb16652e162638759021e48745c291ae89b70bf439486f706420d941a98bff0eee2794087921d10021fec4018c090f9a136c60a8b87170a4ada26dc9e50e522ccc9de832115d21644a6484cf06a6173460a81931b4a058c39984db0ad642146d58da108b62d3431f83f697ff1ddc59f4bfba77a2af22b4c5690dee0c84394836506a615443bb8ac715260bf44f2810f243a2ffc5fd8d9d0ff6046c99580f3256e0e348cb84c7098a19d459f901f166515a62a8958b14d2460c23083210e520d941a989a11ed60bec3bd8131285a2844ad085689ed7562c8c183210e520d941a987151ed550b6137869708c257547dd92410ee62a2c0b18af50b3219f40f5942d15093dae23095d51dc62ffcad481310b323eec5428a8b098e3daaad4c7290b7e14a47708add00d24d92ac5d58b23060c84394836506a656a417e85510e2a235c4ec8fbb0dee26944ef87d78ba2131c3ac87d7105a30243c5943902c649048ec81f51339460e8c1877b02623e2c4d9518386421ca41b2918314d63e2cac555a9821e30546ce55a181524f9c13d838cab2f1a2c9f586eb211a52baab0d1cb03ea568446c519f84ea467a1abc71506ae1cec0a68198a8e713242d990c0a78f01b40e9531990361f342c58169032948560b491ed8aea16ac98c51b98afe485231ac77b13b915a604b8cb08aa346ac2a8877b163115468d583a106da55845928a7d0aa20e4c5108fbb237115468d589cb2ac22c943448a7d0e52494c19083650eba0d4c1d0830106da1c5408585510ada166458a91b502d2205ca3987ff1012495418b90c9161a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8482e93dd02c65714a4b856d0b42167c3839511223e2ce45a089df274e043c57f8193241e54ea82ed5d70bc207d41db90612212092c82e94972b8b1994344956d873a404aa4bd0f5292e126c1ce53dd871e4f7433290f4a0bb15b4aeb870522120edc830824b00220c1c61d933328e20d34393906725b21d842d0859f0e0e417488f93f1274e058cae2810f063e55b440155d7a2120edc6189061049600441838c3b2666045ca38872720ce4b643b08a93150a2a1c50887070ade268488f8f9127e2134426986892a22058c0bb80290eda2a2c10f859f2bae4e9c53955d78eb21124a9d887f11063ffcaeac7cf22ea28e2ae2c9d9133a27744de899f13be1d6422495d52a75544631e9028a7bb4faca558228a41354441c45043804e088c20c47458cba410a08bc3b720c21d8c09c87270ef21d1418383b725b24424830824b002230ec9998b37150e1c9c833911f24124fc408b8b19073a16844e189dd021e36dc1e48d9905ee4a12999c1390e4e3f8c29c88c70db21d240e48fd6802300449c593330ec65762999d109076e418412595c511ee0edc83081392bae0044183920527ba058c009806325b24ccc7f184192856249c4c6895d280a2524aa3810f28fe025c48a55d9a1a20e72aebc3b7060e4b644b848598b0e2162aeacfff10fd00461db90612212092c00895c580be0daaadec9890eee26323a2c6d90e8a145258bc68d00a500461db801122124184125822900ba1c9c31992850a722c5c46353dd802244241db906104960c1c09c93eb071e08a433a93dcaad31bf464c53dd80ba00340e2918b018d487621e937a8d9328ac364877b14651b26364877914691b2688483b71862284448a9471060e4b645149061069a083439390670e0e3e4488f899d09864fc42ba8a2102c605dc382810f223a064c9eb93dd0f961f245178a0b113e216c3ff869f09d6487428e86c92ad21d22912d2250ecd56a6323864900e1568636986d92b013d762cc84dc9ae73d946b984951eb9563e3528049008611342545051a0b64142ac6c437094d4f669ea8fa727b1562e31994eaa64f1a349935201806e4802ac0c0450092146aabac10f20c62374ab6c7cd0325549e05380ab0d1a30e29b4c04926d14636108901b113620547e04ef9812e46344584b938b063be20e0c4cf08ae07045c955259e3636cc2718f2e8f1b2b443c693c8a9a715ec08794d2a323111c8c8523b85fa1c141a78530857b1a7c15e43198eb2131c3828318a2571c1490e47758d2e0e44137923b0ee936ee0878dba89431124a39912b0941517e46988792869510e2649442a18b2104862501b8e2e406a1a8c71906a1461e2639186a343116405f84ae8d9b05a48d046cb8b6e1562362c0d728bd1afe36586bf0d8a1b347bf55078bb6176432554f991b630248f75131a26211442cd94f8a75b0e949d654e78d06098440d88dd0b0205a43b386c306e9538633e86fb0afa1d9a862c5d10eb60984ac647998ba219f42228798857b0eb47e08211218a0af2a64c2ff117e1bfcae254ab861a09e41c7549f98720292977c44725dd50b6374866f0ad5463e8c791caa84b113c5fd43d78d0e4c14a57915107ae1b6c98152ef8afe15649078f6ca0371a7480d50bd8e0a043c18e50638b2a1a048e44fc58ebe527a7b5c529168a147c5984f19a17e42f2464cdb109ca3c6243dc5d11ed51f462c388c88d9f16340fd455d82d611247e287d110f620542ae86cf20c50e0e1c192ee980302c4a6b85b71801507e34f86049fff17447ff51af8cfa42142c191aea6871d6c9a154098d164fce228859709094e6e3bf80930f094e66224956c975b1b64369853b175914063898500a67f16bc4de4331958e0cc45585141836e45020e0c6a9082a56d40e084aea5a3024c0ca52bf82a2145295dc097060948be345844d018256047d451f38512035414245298a5204c28f2c8ab215e21fc3998c0921093ffe33f8ffea3bb1b643698510a35f4afc9cc51a7a43655fc46d51838b6e4072891c6a705de54a2155c18524ea09bc1554ba38b4a173a569c65917450afe17182be935f26bc4e3859515a504deada8415231648bc09b9048a1b7138c6d650a78cea128c170504daa0e140a7d6c3ed1f5940fe13294e0a03b228c2bc90069ed70fb433e85831ed53feea9293ec9fbb1a949874fd1898e0fb42bb84ee9f631b64369851a9f47115c93581c127a13dae2598fac901f0fb4a5591d88fbb1f744074f0ba7e6140a435c71710d53a3e2ca903e9cf316d489149af8b1e164c4d74c998b1e42144a08766982f52d443f4787902a1e1c8f2837298271a9c7ee4c118d6219da600c87f108e475a5ffc40f0a352fee34594ae94331a2c3468a1883670eac0d94bc98c7a1aea5d1c27f08ed2e1e455887f107e111c1f6867d23e642ba5c2c8ab25864762464c5ad23b9230e21b841a9173020c0c048b78e3e1d3a448c687180122362c0947290b354ec08784c7267d204e17e8705116d086609c87270d5a03041dd8fa31026216410f8219111a493c96885150112102437682dd116a0d12446c15f00e210dc25648598776407482693b9081e09dc531481381821ab40729574900f187c84247fd8a2606ec25642c18492078c1608226800f1eec3f280068faf01cc059462d8dde1e842af81888c33037c9cd86a5019117ee0a0813b0e3e) (ReplayFast.packedGroup 6 0x2dac108898316c60f0c6018329174a2e760a8940a96f30ac401985db17aa2dac1088983173a2d8c1e18bf725f60ad45bc4b9d80660ac43f586710dd60e3c1e18bdb17e20ca40de8b9c97b71bac338838f0bb608443f582b5151a0d3c0df8b7297ab176c2ef8033056208bc5ee85db0bbe00cc158822f0fd60f2c5ef4bd197420ca45f0433186622c921b4c06d00de0da22c2cbd1139627942c289dc97a32f4458c8593168d2f462c6858716492d965b193ea8fd71fac01986670cbe1ad412a8b6497972ae45bdca9f0aa22c8a5b5c931130a084448f4b658dbe1b5c87f836496c705cc0bb903096c31c049a74b59891216925abc0e525092b6652283a913d5275e01986710dd6177c2ee891d148a247c1d08a47205e0e3a3f5c0330a5709641abc15d06c50cee3f9828881df47bcab892ae8067177c2ec833b021603bc36b90d7040a1b7c5f3852b15b2456499e8bab0cde176432f803312fa2454493924903ea0d5c4a4452b8cbe199c3598be7067603bc323933d0cde197c08586d721ae0d843f584890ede0e4c295876d0ada17640728ffd0d9e3f644bf8599242e51c433f8163124e25744a4959d12e11fae071863590663f32295c6d70676435c08586df122a246493683958c8e2eaa0f8c915123256a2077cbe70676042c28b80ef2bae07c41a1c63513c509fe3bd89e283e3197c19d86d70eda15b408585d90bb617742df91430b320ff44e588f513c626744ec89e11366277c47c8701088e131c34283ed210a44e41828bd12582223c217852b012a09fc0f8949d179903be19d839517ce197c36b876d0b3215b42ee85d922860ff41a1810b01561b7c333866f0dd21734359825712120be4031806d0872072c28884a728e22d5c3f589d724b203ba5abc5db145e286c5138a1d08062d8a3f5c5d90bb6025c5718ad715662b945668adf0cfe1d6c13081690fd5275e5b08b6b16ca2d5c271911a9213095ca83439586860e52431c5d90bb6577451645178bb2177ca7a4395a50a074c0a881cd00d62f6a1abcbd516b211ac5e8434380d2176c2ec80670c9649b219dc33b0a2e0e541a195df01c60a641ab9449242e0e6228bd5d718490cee1ca80330686199c33886eb0cbe218ca388bcb27164b341c6935106761ae43a3864706c2096401986df0cce19bc37485db01c6275c7c48fd7121212a44c2891f0a2e254c5bd89689797218c1a183950cce197c35c80e305320d5c90b944890c70d0c12c839500660d342ec935106c2191c5f382e301c652d47c4897f05de24ac48c939912790e564318bcb0729579e3bb8ae6a69f19ec64c50b18eee2b121cac3432bae19c432f934f26a242c41ca8c249797218c1a195d70bb2197c9a7835f06c257b4af7827d072a30945e586472bce25fc0fa892aabdf0d0c431934f2bda19c432f95ef05520bbc93694b58686575c36f86670cde1ba432f85db0e8e579c0228043009224ac4c2891f127a12a428b8ad112a625a4a5a8818abdf0d0caeb865f12320e54af38c24abdb199c32f80e50d7155a633f9568abd729748a5c77714b5434686889149847308c4f24bf3940e2dde3bb8a0490c70d0caeb866f0bb2176c5bb90411fb251c408b905b131a25f44c190d111ee2fcc4b289510df624548a5886311c157a62358ad6abcf0d8495350418cce197c17986b896ef0d0c5bb827d0cce197c36786b898471ddc4f14b778686308c9a78b769847057436f86710dd60954a059041076e4fc40da834a96ef0d0c33886eb0cbe0aa448a839d28e24b341c689e706764bec5d08b770356308a61aca93134216045424c29849a08a21a1c5db0bbe2f9c61a80e502a20d0c124822905de30a41cc9217036a072a614cbe70686177c61a8c2917fa0f1c60d434397ce30d40a886df0dd60d0c0de940a979f2fc45e3828116b92e2e5e78c03062a2e2aaf2d06314912f9e333865f0d711b2e22486ca97872f0c2f38be6abc705440e555e18c3e577e333865f0d6957765198621145d576e59086211645575e30f926d8cce197c3594c358dbe1bac2ed85df068a22ec9364c2d8e2e181a5b1cc35185a11ac5b155c585fe1f5288dcb0d15e616cc58a40ef8dbe1bac1dd8bdb036a06ec83380ef223554462ec85df052a53d61278204a92f17340e653dda8d2205a9ccc2ff0e0609840fa910b121e0c5a575c0f715d52dee2ed85dd092202c4201841f16f54cee3548415276504c60988b44a6671a9c99352d9a9ea23da907c9e326762a4288fd11f0eee2d4288fc6210eee2d32889ca9115161884546510993c6277c31089e0a0c314e4905505d952627940878b249f23199433686b492ab1a9c8894117876e045c884895520c136663bd813182622c622b4c5692a161de45a9427b84f605dc9f847eb8ba61a749cc46cf81ca51220fdc6cf138607ec2c38b128d931fac3fa4117802251c41db9061060e30ec884824b0e4e419c96c8761022e4ccc6cc8b15164a29f4aa3870718621b2488f8f9127ba1a24a8884d109a605dca4b8b1d0052167c33f821f04464e9c5278b2115e609749e4949d0fd1366688483b720c2092c008830718764ccc08b92d920ba551c7f98a93167e16844e189e5021e36dc1e4928501ca366282ed05d0d9344241db9061049600441838c3b26661b2282ed5d722120edc6189061049600441838c3b266651c4393906725b2)) (q (ReplayFast.packedGroup 6 0xe9c1e489f1148e2fc406282e117be06ec1968b9e85db07b400783a717390b7633886eb001e0e7c1c781ed0fd60ea416e8b6b1232279c48a8b6285bb17644be8037140107b616e803303da291417882ec872b23041cc42ed80660bb455882dd001e0e7c3338671018a07b452282e101be24bc49887eb0dbe1b5c3bc8777154e2d6c55742ed80660b742ec8aa90fd6042c50a851705da2f1c0fa8a6685db0f1c00742dd801e0e7c01986670ce2197c0f68a4505b22e8435a41ed806624bc498800f073e19c4375928907560e3c5b189ee801f2f9c00780330cbe1b5c0f68ab10eda0b741768395121201b47fe43958066003c32f86d70eda0b7412b892f12621fac36f874d0c8e42ca176c65f0dae1db416e861f006617640078aa90216285433f859922862a9454c8a9f2576268a16ec033001e1fac36f86d70e962abc624877b0b9a2a9a0f6c033001e1fac36f86d703da1d2c0f8c777155d07b601985d9001e2aa437d867b125e24c43f586df0cde197c2ee86d70c3e095c3bc8777154e2abc3a68ad5153e4d5c97f8c991531003e0078b79072a260c0f690ad14ba1de452a41ed872a003c5bc89830fd61b7c2ec85dd0dae07b43a5874d04ae191c2a1935705ba07c452b904112fd0b76337865f25fe122441980a483e31b7c36b87eb0e96187c0f88a5d14922d8452741f18fd61b7c36b874d0a861d2c12b861f0cbe014c82082ef15aa07c44c789612ad225320f6c395001e2de4a8889830fd617640f682dd05da296c1778a3316d603c2176c7eb0bb2176c88f835318310b765a6820f8eee2d2a0f6c395130657ac0199403001e242421c83950fd619bc6018c0b180e0b2c5b98fa9092a2c0c3bb8b04818b176c2ef8249045500de06280470cce19c41dc90990189003e01986670ce21eb4af08bb5001e0efc01b8862801f2de401987ad2bc22ed41bd800f0fd650b433886672222249c06289a113da2a140b38bb907962eda078c1ed152103163758b64817703749b1403780662e84aef400f8bb600cc2ef86710cce1eb400782db045601ac0338b79072a00dc05d81ca801f2de41ca87ad006e02ec00780f12bc20312078c1630cde1ba42ed89e11406059c2b58b3a818b0e545bc89830f5a00dc1ce82d3017607343f5834f0b7e09f4338865f17e230645ef9341041e0aa4901926f08c2124460580d9096e474c1764037801e058c1ca8b790ce21bac1c78396801f19c433387ad22220e545bc87eb0066176c00780bb05b20b745de8fcb006e2e2a05dc3b9072d003e33886670f5a44443f580330bb6177c0078fb301760b6c115806b1fa60d3c5dc40bb806e2ef41698b5c806f00d42ef85dd010603c4014400f8f5a0e545bc85d90bbe00dc007806b040e2f5201bc7eb0066199c33885db05ba0b6c7e58bd0801f19c433387ad22220e545bc87eb006600dc05d800e806f176c09d80c5006e3f2c818808316b903165c58b8106f622e2007d26f0cce19c42ec85db0bbe003c00e80c500ce08ac1038f7705b22e045edc37b073502ee3d680bb03952f561ca8b790fd62e2c5e8cb81179f0dec1cb4bc3aa1251b44c94bb58cce19c416c8ba118552e9613090108f5b260c3d68b9d9416176452b87eb0bbe08245b58a388f5b2e744c185db0bbe00cc1178b790fd609f451c834f18062fc45ef83c306f608d45dc81bd173e06fc5b980d1184e1eb41764b9d80661fac1de8c0307962fda5cdc5511605218e0df82da872b042c4c187eb0bb2177c1048b9b178e2e945da8b9d17ce042c1788863072a28cc0798a20872b245448c86df0dae0e52431c10b0fd61b7c60c90eb10c52e762ec810b0fd6177c1048b9b178e260c5d28bb518062de436f8b6b1786577c1658b73173a0ee4560855121d62d2a5e1c5d90bbe042c10487eb0066199c3388ba117862f3c03d82da9787042c3f582cb16e62e741dc8392973b1fac01985d9077e28041bd8bb9033a2e745cf4bb594ae07d45054ba5930628e4493892b0fd61b7c36b81ed15224564875874d0c9241040af807097371fac5cd834f06a62a4436f865f0dae1db43a683cb17ee057c8704b9b8cbe1b5c3b68983174a0d3c1a987eb0dbe1b5c51c8a9107722e6a5d2cb7902160e4a5d0c5db0bbe2e0e126822a96f31b5c32f898318361dbc3f58bfd17060d3c3f586eb0ce20e345fe8b790dbe199c337865f0dae28e449383b921020d4c61a8a9118422e6e0e685cd0e992e0e5c18ba1006606f41df4b8397061fac5fe80330dbe17642ed85df0dae0ca45f0822b049a30943a5911297071fac1a78bfc96f301140238bd096bb2ed45cd832917712d6e56a874c9307176c2ef8033056208bc4c183bd17c608443f58c03069e2a324c1c7eb0ce21bac2ec85db16f2260c1c68b5b04222d244f08b8302160a645a88a8d0df619ec17e834f17722d740c7818b24492e0e4c18b790dd619c41c6951116b608442ed85d916921fac5178a8d16d70d3c0fa8bc696b7176c2ef8033056208bc3f58bdf069e26842ed85df00660ac41178983176a1fac5ef86eb0ce20e345bc86df0dae2dac14c8b5b2806062c5c1923f0e992dae5bc86eb0ce2260c1c695110bb6177c01982b1045e1fac5ef834f0bb22a2c01985db0bbe08bc07282f900de095c5f7933d1785260e2ed85df00660ac4117898317c60dec5f0498396f20ac43f580330bb6) (q (ReplayFast.packedGroup 6 0x11449de8669211e3f9c247869916692f4e89d84ad17a649fa5eec8ab2586421213cc00d04f24e825eac2ef00f52ece162861896e72dcc672842719b92dce212842f19bd2dc634590f4880b18dc87640058f5620d405a800508092dae0748bb28f2300ac06b8790962f0d7c9334ab7801a1b843a4939304b2464a4e2c34123ce0d124c6c0c10d5a0ee48af49898d3e30b24c1c08316e125c615b82b51d45162669f8d3305663582089c113168e162c4f241138b1216544ee4009963a07d4381867f05fe098400491ef2b06223c44b8fa50fe60dd4144818b139500261308b1d03ea19fc30f80090f1a293c08988010fde0a1417186892b91044e17f8b1d0e064b3c18b926916460d3454f870717e9002613082ff163a07d4381867f12be2c944b891cb1306439418e8113048a052c1ba881918121fbc7be91f3051210b40c88008930719fc30f826103ea20043f793db0509044e33f8b2512be25c48e5826105fe07d4381895b21ca0c74122814b01d6063408987b31306206460487ef1efa47cc9b54983878e4aba4b8c26105fe07d4381867f11b623644698c090fde1ffc7d28f7d050a47cc14490e5063a0dd421682410316052c4c140ef8e0609845b590d9078a03ba4aec00d0dce423482f4951801a1c8429c9061043204e4aae8b7292930084012818892771a6413880a10551221e0a98362824b052409244f1835e02d444385bc89d313c436084e8925f1a9c13a82d8924f21e47d28f6e922b0034038818704ae1d2a45dc6870c7a4a4a37ad1b5103a50d236ac3db26a90d461a288bb068d018e00680450da9018637e8579200e500202fc6ff2b4d017624e8ed080a719d424440399a8a0ad4746400d924e0034ade800d131a00344ae805300c2017c02e806300721d544bf800d176e2c5c48a405380a62522004c009156d0af61d08350806b1db434b83928027099415e40118e06477a006d33500224e5c37a868917aa004c82a90f50019004e37a8011272e2524344849b0b3225c44ae87010c3e421444a885f25b23f42006c03500ba0034009803900c6031c4a8841912152476108901a921727146b38d690926359237ac90b00c2017c02e806312fd0046485805f00ba0184031897f002200d448e401193121bd44ae892f002224ea37ac6f512ba249c96c954c875f0d6c1d74bd592920fb44ae4b818cfe2e025e8c6a525a92f1e1f68dba8cb711b47664467862a32c2232c7070edd118e2b0818886771a042e881f508ce3df419d91cb11b61fbc23288a68677118c238833b0cb5119e340888f112e222c45487f311b20a2423391ca88cb11941444bbd8d46562a5dcc5790dfa1a0480388aa976f0fb42c7894080a71a2c0294bb58cf61bf41f6858f28d525068e589411ef92ec63429074975f1c74319874889df0c4c2774ba7858e0d1a5d2c03d22912e2e2e88be492fb07d49d748f7a636155a01ac035171643444ae88f7121625f4493805f00ba3ef44a4939703a52e860b4934c971700d44ae898d0dfa2e2c4be90d100a619ec34589490b1e0fb43b388db181220fc8ec8ad32afe23da01ac03512762624493835b2b7a242c4be90d127960f249cc49658806403a01acba1002326244ae805f006a0184031892706d64b641ad8ba5002225942a59558974b017c02e81ca97432574497c92f01e626225cfc68317492e7603980cf0f4e1f5a5c5c0390ea92e062e888a90fd2442a5bcc70122712dce39381390a2a556c37694b896d7561c8f74b65a14e416a4a2c3ed1ef9242e385953c909b1a1c2ff434b808e011437686e10695184602380430cea19ac17043f98092486216ad271058e183c013822885a34dc424a884c810f021c345808725161a1c1688e17007e379c1fc80870d0e3fb46ef82d5190a11ac48589450502179c6f686b11c390fe6346808685ab021c346803b00f6345a168ce13059310d41fc40878076345c06e803f1bce4a2c5d8803b1a2e0b2404382d10c1e3a52168d28b007e379c1648bb10076345c0438baf059e078c1148249049641ba043c0c70042007c04280870c22536420c42c98076345c01f8de725162ec45d782d105920b541678677174e1ad25aec173061e4faa5adc72106952c3e1d28a4695d71d748524ac9851e46524ebc67d25d127164e28f4d092a3d224e2c49d09323d1a0fdc1fb1387270c58749bf85320e724b0c4e315910f461e884048fcf1f9c09145df81be177a3d1c9610f45260e0758ab692c3215426042138006084a498c9bf138a100c4da44b9885e12e484e852e923303b4602490980ae074a483c4c509dd2306070936290c703840af81ca8fd7199c32f89090d711f760a891fe8f5b15b42e747a78f4e026236fc65f26391b5e3cd8a748ce314bc29485328bbf0b2c5f6451781c20d5e0ae948485db03747ec42dd84aa0d5a0f6c0d70f1d03160ae940a80670d743ee81f6801f00cc062800f073e199c33880330a2e0b7456c82e105da07b43f586eb075212dc48389ed071e0d3c5758b9f065a2f7a176c6670ce2010c02382e085bb003c0f682ed0a2e003c1cf89d705ba19c437583872bb200da28bc1ed074e003a062cba1018a577a25bc3a9074227c216ec1ed001e0b74176c3a1096d0b7608581ed001e17642ef820907520bb416e8927006e27b225bc00f078e07b4007839f0fd600cc33386710752) (ReplayFast.packedGroup 6 0x1f9e331866b08f630e499c40078bb21c2437740038d264a4a000c235000e1ea4059800100061f9a13bc6a92766104406083bb05c209dc1398a63005204cca5c4933888e15fc2aa492d8e3a18bc384874a92470e44ad9912704ae0be406f90fc9243282451890cf1425243642b87fb0e0a043c61a92b109d523b68b98bd2817b02f42a784910b6e41fc5a18a03022e2b0c4868b5111da045c5618b21130a248452c8951169e2784a6e887d0ffe2a3417f835b2255248613283a313c215ec489d4a128b524365908117158623b441082ff151923b60b489e0904315e4224806128b6194c9da43738d121aca05ec8ed017a1de45a840bd817a23b42d48b2f0b5a280c08b8ac3074609942d58b010b7e244c486868909ba3074352811715861c9c4c2854f13c205a41b98fa51042246c17183cd069a1d342cf853f1932245248dd1270b3d2436476890c848f091ca6749138e0e24363bd8b4e91db23b42d588f111d21dec58148f38eba1a8c344867691e31de458248ed8b5211643bc877b16662cc4474c68921e9239e12b8249186d116639286a90c3a4cec11181371ede11648c541378e4a1aa430e8136817b16ac2d685a911ce1c9405e86a90c3a23a452889eb2676105409c822323423dbc28d48e98d52073c112905713f60eec5b240bd8b5616b42df90bf13ea254c52683bb0272073c11286ab240a104c53180bd2add239e52c8b2f130a280c10c8b00910b025c0b4931906e912a622692ff01be3fd425448438ef62cc230dc77916650c6e3ac951c806300ac0178031005a362c630847f1b1106660cc861b06351e2638f85392219186e47a895b0b0200ac01686fd248641ba24dc07d03010c6e0cc831b11ea164c4ad431b91ea06644ad802b005a0c6c24d903311b9126e37e87670d02251a18dc02b005a0c6c0cb816325e625ba18dc6fd0f92216c44284c3224225ba0ccc98b130e066418d868912261c1c3b7849b0b3215b49cb802b005e00b4903861b124623c449b870505fe491418e461b805e00b430d88e92102239a30dc02b005e186c499880f12721b0645d863d052a1aea30dc02b005a05a43609075032d0c6e0cc802b005e00b44868697240e126c49089350ada166417f88ed12ae05a436094cc833323cc9cb84dd0ada16640cc9397128e13742cc856d005e00c442188f10f12186c4b587ff221a1c84496831b1245210e342802b005e00c4a4d880f10861fcc14182e305ca25ec48d86a724ed06660158031005a24fc47689570d0a46e442187cf033123ce4ad851d005e00c401688f30e0219fc2f6889510be13a42b684dc91e74e5c84e851d005e00c4016894309ba15b427488f3214b216c30d509d8a3a00ac0178031005a45942b684e910ba1fbc14182e31791426617b86baa11f1a3485c905f20a90c6e017802d069e0bf4382831a9353071c0e480708c0b187c30248a38c7a26a2281c757098e4574451432b90ce1314a86832b0a05423638f92e0a1030bfc2638705110a530c18e507d805e00c438185eca0eb1f24263885b11091b0636186c1005600b40b48197268a1f1a837c4c71109243e18e890f051108b637e8579098e221442e883f005600c4340949a806f08b4117806f004e1062006c00d006d2d8e0068b62a0bf0034ad45049801a4da2820c00d27e940fe00693d8870700341c14137801a04da10cc00d043140ee0069596a07300349ca5037801a4752818c00d281940be00695aea03b0034a205011801a570a531c00d14c53e9e0068fa68dcb0034372500f801a545a803c00d28e1235600688d49fcf003497b4fe1801a4bd27ebc00d2745061e00681869fa700349784fd1801a4cba7dac00d20713e760068f9c9f1300348e84f77801a493a7b7c00d22393d260068f8895ab003456a4bab801a2eaa78cc00d216522d600688b49dab00348464ecf801a4122656c00d2075329e0069036978b00345e2499b801a3f824cac00d1fad00a6006802880e3003403849918ec21d7c0c2465b9322196c76a846b1d9d196e238865a932332b46548469194d26064ca899b133221ac4c8496d8dc61d324b1c0570395253e4b68963129e21ac4c0445f8116117a768c6fb20f93b3600686e7061e0c3413791d49d2b14e42e74b07960e1dba746c147024519463ab865097431d648c3455d8e062e8219dc7570675017e17f805e894316cc25043b18762157270ec67d29ed379e2df8f189bbf1bf48c14ad38ca62b4a6ddc759207d359e37f9560970f15bc5c34d658dfa40725f1d4fd2ba509e62c38be28113022413c4d3f8ec2467a699c6ff21c9337637b91c4993311349a34c498e023f42435c69d10d50c1633e8304901f19f44074c358e0a523a211c67d28a504460a2811087a3108c1e84c2d8bba5092615c4d12b35309e2ce941c8faf033c3eb4a198d0e2862185c30b2a5d021e01e8086984b06dc97d4c218e0255fa2ebc7010bad306e3ab91cc919b1a2c4664c198afe51fa4e0c0e11381302e2bd91da980f1d5ca724c038e064d325fec7591f692fde37c92b68367059c0d94bf58ebe4f4a5f8c59322f52fbe1d091b497db003421f8257216504460748110936f0f649ab40058356051407484ff000a26da5f3ca91241e28ccabe8b4a97cb47d4a5f4869908e21a25f1c705246d075e0248045099e075a5f0ce15092a385a5efd12125e6)))) (q (q (ReplayFast.packedGroup 6 0x56624a6c63d0c92187c82f897f16c2253296cd29b0cda2e5c15452d585fa44aa967cb6114594b365bc8a8aa22b224456047e18c7a1f8482f46ab8d565202162d1150589113e245844f29190b0e16182cd0ced3ebe09a81391f5d4b0e1b38f8308ba031a960cecf29054aeeac985a08bbb01ec4e481c48a0b14142ee52b794c60d1293fc9dd0b5a2762766c6eb1d990b4621282d0976316445d8513982e649fa726c7592a612c6e213913888c7393458d408b8116118a958c6a5268d2f7e2cb8bde85ab095c16a43b18b6e0ec23f3c74726cd19ce33987e691e7176c479513b889e5542846c6a52275418629c908c9857094410146458e3e4182001c6450005176622a8c2a87af17641eb51a78e02469a168c0d705a100ce11e8032a44b1bfc91250318e4640c2808d0b9202149b67078e5103423d121bec37d0309497e96d85fa961f0eac5874f1f98723c7a72cc3a5134936fe6df8e59031633827ead1892642146a7b2d237093231627abc43b26f53d56307803686fb1d841be4f4d93ba26f42d589d89bcb0c941918de4993b0ad464e4f1fa4be3f32576c67503d23b3a4dcd165087649b4aa049b5936a26e42c9858115d9340e24984991a0511a62348f6519e611ac7aa4d6f94b62b141d68aae9a0b285c2a88a148f5f0a7c7ea8067040911c64e789d90b6626f2234c47119b611a4674447188da11c47a6420193ba1ebc4e740038402000a62ccd0518b2062c6934c8b831a322a57cc01f03c62dba4ddcd6f1ead26e64da8af10af62be24dac9b5137615e44dc494f81aa253a01ac035072d334678f846b19a14a2e22380609adf12746b745f783be17dc33b4c4f81ae03640698c4ea4ff05dc186c30d005149be0338362a4db123c34a91650916113c1fd525f8d320a4c33b4fa9889a3ea2328c6fd0ca1322e0c88c8aa4b3062c0c68ccca49f1a6413682a8927324e495582a8a4931c1c3b85245859640aa080c6e302013a2605382a3187125c614c94288b1325c42c48e891d91490ea818398a46f370c673818b1cb948660c080ff1f0948469ea9034a3cf051c8f340538cca014a69ed1150ad504fe07c91f5027d017602e8d3c9d130aec74451ff84da2f128f3c3290001344e01e8d12a3b701bc8ed51df80d201942a551db80d6152a87bc29b21ed475612b90d892e325c42c451d38142028c9c2429d851e0a7433b51b78cc646da32ec65d2acd0a8621b841c85230a441504a9b869e2a6a4d3c261134d3cfe2e885d316913a8625b89ee9d2339bc75483151b2938366f78edb065a3a2a6fac66329b50cd67278f3f034a35720f2c33503c9344e0208d129bc7378c7758e0d06523a826f1ce911bea0c8c6f14e91864a0cb474850e3864a0cb474945dd883217748714d0b807a342a8e8c4ab239b12b422a841a9df7127477d51c5a6a6009c0ee93769a1700fc01d8d0aa383011c1248070a1b3010c86c51b599ca034c62b494f819e035c69e40db8086036c0384905929e24128d0c6ab0c3937de0a28df6a33f012421a8070981f03b40d08c0e9a2700ec68947a78f4e4b128c9c0d101aa314267cc2b3056e33e27cac3d5005130be34590728d271a4c3848f948f5f16a44ec43d1892a30bc3d783d0a30f0914a7d5183804e4c0a000c2b500012e465c88adca2f7109c0024d1b837e48c267dcc4f19f6062c68d515f9946364c0c58e289b9b37346ba818b18e9001624e8004a10715c4841515589924554a394d3f801a34fa8aec705242140b6653902ca2b30e447c55149899216d42ab495d8dd6257289cc14909fa14ca002c0cf0009077e0ef82028a5303b421789190a520702146c28d05360b3a89bc47f24e917d62fa9447136e1bba88ec0f925c917fe17f810f0da242f20f0c5d90bfe53fc01181e124bd265e262911c930326044cb511f965a3ef456d50cb83ea442c86591d8a23b16445bc50ffa1fe20b2889c599227d4446262871b238143fe42f82788623007c18841e583ca08aa876cbc313e138867208d85062a3882726c2ff0602299a646ce4d1c9e11ac64650e5875a2a62870d3df2071436606f80708b6316c44ff8b290b6a2cda64bcc6d197e0c5464b50d1a1a233cc636818d192543468688e6703223612868c18b031e372a85fc045008e0d02188c01d062142ce2bd909ca15b011c12680708fa31f440b390a7a90e220a84ec2ff098e05a49a2890ca10344942cf507f950e2a142d48a80a0eb1c043828a8aa0df09944d350579e3a36d42718f30912700444498f7ca06713ec0e04fbf8502332a740c4030941002653e8a2100122ae22d8ce810b6216b45934e8193fa16a44fd4e7d8e3e55743a44b8d971a089a6c5c34d21d5318685f8c6090671f54486418990663efc0c44d8980de01ac2a34c619bce2cda61bc09702ce30625b2c89510be13a258dca9505fa29a22aec10f0ab92a26007939e90b31c1442c4a7b9cfa3b6c18a8dac83cf079c33b4a318dfa50fa077c2ff01dd284e0588b02941336d418a8e809317089c125824d0e95261e263844707da47645c2897b112a170c420847292f70fb489b91d892df0bf4008496b812e043c2c88c6a92af1de459f4951a0b60eec33a8ecf043e4ee24a1c2ff171509de1128276927f29ec5448705163524e613595cc926f039414a92d2926b036426041c1829214cc5ba8124826f133c7c181370381) (ReplayFast.packedGroup 6 0x2a1a9a7d1cd20b53a7e6ac8ee51c123b148f38e9e9d4b358c7788ecb1c223a948f3c0d123cd4d3610e8c3ca6874d0c9a3cef107963b2a9a2c30725cd366e7198caf0316366a9a1c3c9078e3ada796c6630cd61aca668ccd11e594d06371874aa67b1b64370874aa62f100c8aa4dad9c8636b40c58cc2a0d34c5c834533b94aa0e8c55f4e89996236740c58e348907120c74480aa8907120c78f53358ebe198c3358451286549b685f92b6992b00b40158c6488cf31942338c94a30749b4729819f1a2d07868c181e08f4f06a43d3531d961e394a98dc6410c7e01c2936c1a31ca545fe4cd9376a29b49b48bf914ca4db1a94255914d0c664732020c041007635b2729cd631ca606747084e1b9cce386c0cf926c974f4b9c3908ba6a5ff18cc614515b894e456c256430986124b9a2fbc3ff0bee22ea97bc7210e9a1b6c1a352f5829205340a78d74a5c31d0c39f86eea3ff1d7c22b91ff1b213a361928e8c8f4f01cc3d352dda6be1aea8bfc4390959137e26f95249b5f18e438e840b22fd232601383508227044c57044df9192137c2708daea5ab0a5c8804fbf9cfe3efc76046e7976e279236ec6dd0dce0d12112c225068148ee53e851f150146be53192dc993f32ec6408329193d3a6e7708e9b06523812887cb250a3e2cca53cc6fd0df61bfc53c4bb7976e272a85bc68325c1419638392da92871d6c4a1504b874a2a52293cf6b161a149c28f8b2283ff07fc45d4fdfa0be1d227eac26d00510a3e9d394570cda0a3c9f24fd18ebe4192741c72122191f8632387e09c4b16044ee4db79b723bc418a8e829b231a3482546678cce278a68cca5d216e2b1a67cce531b72062c66a4cd380f602a404084aa93ab2afc2a88aa68d6f09ac35382db05521adc0ee93592002567c7e549c7938e15bc4ea4c9d9b6e39440c58cd28147028c6ef4c5595c215fc59b4c4d95c2025c51547eb8fd6315415982b71899315664e8c548fd71fac0c58cf905660adc68c4cf99a420ad471247eb99f2364415a8d008ccf272c4d291ab1345197e333865f0fd61aca7e2ce1b29c6399a7d7c2c92b46400a257c6a5095d297e1a9835b14bd0cc61988b529bbf1a2c97f466f8cde3f441b340b7801e02da6c5ca7707392e862639578816f4bb405b4b9382d2244a56cc2f105e601c253bc2f505ee01c24a6c67b1bbd23c61d58ad890f7198c98e44e987c61d520ebc779140d02de0e680b70ec213a4267817b203e075c7da92f48da31bfc53b46bd85fa2e82274c0b7022e1c7c2748b19162a2a7c3ac8779164a1a2426e83910b3e2d9453e8a21224e427458e82fd069e2bcc35380110892293c7ff880089d302dc08b871f09d21b4434484dd0722167c8778b65224e41d479f8aff15f62a7450e8a730d7a2c02368c4e9016e045c88386d1166e2bf455384c7210e409c5a18a550ba61c641d3821124762a1a368c4e90a7e14f41ce868d11e2449c3529319129a1ad2274c0b7022e1c7c28e86d10d120e448778b651e7e41d42748b37154e2a1c5158b4316821af63ac84c70e321af2274c68921de13a443d8aa514522a1459c89d9213a0d3c96a86a71002294c3f793c890f741d426e856d0eb2131ca9d844910fe21f442d84eb10f6043c8de89a290f72a2c508909d1ffe1a9c51c46d1816e045c28e81fb10f62d1c59b89dd154e1bf426386d1150d21ee05b81170e3e21ec1ce868d16ca4c6a43dc1fb016e045c38f851d0d1621ec5b2c63d221d21ee83a92f710f62cfc5428b3913b2043c17e834f0cf6489243dc4c72a7621f442d84eb0ef24172274c9e11676216454640b78e3e0e5c3838d8b1f8a0bec29e875d1fbe3ebc29f81d71faa1a2487780b715722c8456b8af3163a111433e8393263a0d9c9df8163279a293a05bc53d072e362c7ef871f0e0e3f147d7853f03ae3f5426e856d0a3a21ec05b89dd15c22d041f686bb09d22a1a43dc4dd0ada26f45668aff07da1aec53984e98c3e043c5b29084816f14f41cb8d8b1fbe1c7c3838fc51f5e1a24877853f03ae13742b6851d09d22e4c34e83930d76187c82f887b073e0e8c05b8a49235e295a05bc6a7016e478a43dc2fb0ada4cec43d82fb0ada187c8d79335151521ee3ad89df235e21ec30f82652652267a99dc9b314d64cd6087837102c60d9c98ec66b0d712e4e79f8ae516922e4c33e91af1076187c9a186b30d4e2962274c9a515662b045c983ed107a216c27492d9821e29a284ec6890d71362e1cb84dd0d12362c55c8b19162a167c4e5909d224e2bca84ec169242a220c84594b720d2293a6c5c3971b162afc59b84dd0ada1c1c38f89dd213a2a1a6c5c39709ba15b438f87070a7e14746c5859f224e26f457d8ab5213a29ca6c5c4dd0e0e1c7c2cf931d07264cf499a8973150a276452992d9021e1c146c593a4a66b54ec99d888321164cd299ec68920d14cee51c90b3133d4cd6a5b8ad102d22682997cbef14894c7655e89a510b229a298dc9572a7621fc3bc883f169a2e4c574436f87460dba98cd2b10cc643c24a6c94d131e417a97fd29b0d714bee768867b1b76236a97bc77915613f5634486a508ae4ac47ea52d98d1218f482f80a325b22f627ead05f0d693ebe38f88bb0eaa3ebc7ea52f5a54a52a2368c10f0da24882978c68100bd4ba62c9921b1da228b25dbc99d134226cc5db89dea5c319ec516497f803e)) (q (ReplayFast.packedGroup 6 0x224438b8aff128629ca766c6a715e62c8444885d30d3a2c7476888db113e512c47095cb14413a3e56b8ae50b261314448871715c63b4446c894314d538065738ad723562a62361c6a70ebe1a2c89084510b2e2fd437493bf091609cc8ca805511a9017e02f86c30de71ddc59846c380be29444ed805f161a2bdc3618ada80bf017c8a5805f123e293c5c58a450de6292489085970db2173c0e490d715a91bce26285930dfa1a043b388d90de62964a8682ff14711bce34086a31122295c51c83ed17e10dbe13091a680bf017c62a86f306de579c2cb85cf038e57021b7c6c306dd1bce35186f3281244848359311136d1bceaf38e010de63c8a700c6c3164531563bb8b0286df2c8c7478b2084473b3456b405f8446017c1b789db8d16502489084510b2e4bcc26a848b0b9e2cd4a1088bb052e2f221b7c9db0d0211141b786c38dfa3c8a1b7c2650eae3c9c59086c3294a20641b749db95ae2b9437e8593098a1c5c1d18f7f05fe29aa02fcc550e42017c89084510b2e1b6437685cf0392276c86b906715a9315654e8b8b15e5017e56683a30d02165402f8a7297bf2d8457f42238d462ef4406871d0c3a2f7c4488c550446380437e8f231d99088e111903f14f215b47918ae326d229aa793cad71e470e8c6264c558d461c7430e8bbd17be203462a8223207e15b45668a7307464bc2766d0e52ad62a62700ca9f15ae2c741d686fb1899315654e8acd15e60eb47b94b9b97362a72626c5952771304e7938f2309f638025d7c4810ad52e2e1d0956a968f16cc9e9492d91a621e446c875709921604a374853899205a42d993d927a5195658a865514a51e5e5528a9d15521604429888c8c5f1c7438491810c5e505c49687970cd209448e246c9874e1b225a1c3db08bd2ca617790952b7e4efc9018fcb1be92bf613094a4938716044bcc4c90e2616cc20190c122aa21fc44f873311c11b46826901a8d7b1c6c10883a72112406a32ac3ad2ad5168e177927686671aa430b41ff84e247fa089c9dd0da207fc0898b2912f22e44543833322622cdc81d813116321c1ca06857b175e2bf4a398b43285221f42e987170d7a2a9a199c6d103fe2a1c0898b2902c605ec59b84c902622c6483c857b021e5094853855683ff07fc515811316521b44543833313862cdc5a38a2b0d064724469887928e6304c57e4333950e2d1c0bd8b192436043c46c8333060e0edc90443338ffe2c6426281310dfe1d5c553871b05fa543418e8b8b168607aca0b8b4083ff2a1c08986d104de2d1c0078b290ec20ccc59b89c303fe4fc4553871b05fa4e9c6308651163107fe5948b3709922d1c137800f12f21d840b1817302ee4e9c63085570f162374768856903fe42a21f9c6ff0ece306c469865528e90cce5a386ff04de1d5ca788b190b0a2a9c262810f0e3648841a782fd0ff6489432787d482273b343688b2902260ccc6268a870b461a2400789790ec20fcc5a2835b18aa09d45ae83b90d4e485ca5591bf06ca40dc6308cbe98ab2b8459b84471652132462a8a2b14aa54843f488790aaa318435286b9238751347fe43f39d9a0fcc0894ecd97221b44089833302622c641a59493188b30ac3aa863d004e0fdc94387508b472b840b1817b166e3154264943511061f3c98f819686671b4408992070261044e3688113188a168c570839d272a0cca622cae102f60cce5158b47150e0e7483194ef11b629543f7952082272ca43688ae1172250b459b84c90b462d1c346826f0d02044c4bc8a870dfe418c8e188d911a6318440488791d9a50d40b193f124122a9c1cf871b069e0bf460d833309f63112a16cb4704de491ca788a55154e2a1c38d83a720c6236440490c9041a08445a1880d0ad150a61db830727e230ec3368ffd213950966308923a856248a1f9c59f09b907fe0ff875507e600a2866c67f03ea56cc893861f05c643348f750178892405ca39541d877220ca615c63d117630ac3a8540d924641e27f3c00d16ba0ee47f394aea7eb00345ae83b917f64c143088ca6a48f05ec3b0800d16ba0ee49df8fe7a9563f9a829c17b20a61ba4935411f823e491a609c5a127d1274600682751825222606989d111114f7e2268d3e9fcf117422d8fe686970edc803906506963f4a7f3c611005120ce0bd92f91fcd1b463688abe8d9354843648f9e8da31b445c88b2902622c6438384c509ba15b45d78b430ba61c5c543875b05fe1c14419875b0e1e1c8455383a11f714f6e1c99078921b569448653d985fe1be432bc75b0cad4f4e0b49442a7471324adc5351806a4922368c6d1168d3ee6180870524423ee43fd46d18da22afa8ddc5d10cf6306a368d55f168a1b445948b190b0a4e8a368c75717221c84368910d072e42a42e8867b26a253148678b2916322a1c5a184c525d20bfc38b91baa6a34cec52a858526a10af639987351dd9004e15e83cb00254f2e106901aa4f3131493c46d18dfa1b4295ac71d0e124ad237ac4c90de93c7ea93868d053221ec78f4e8f8de6174c74753b98d7e3a3a9dac2752b594ece35389cca75f08847674fb787463eda9d1caa727430e84a6f539f869e0bf41d3943a90a71e2c46e8ed08c5710c4315885309814e560898c4d27ce33329b8c2f503114dae3c594e69413282477253698cf64d9e1d1805ea6a75084242463581c60a5c31a535180be) (q (ReplayFast.packedGroup 6 0x245411181c7211e173c1cc8cd30b463d5c7cd83ad0bed0afe41082779fba02e41fc81c7211e417c35d9449267a1d442e68f848267017c1fc82bf018250aca5e905b077609dc25685a5094a1154abb90951fea254446182e3073204cc7978f1b1e523cd4a3e8e0708d613ec56d42bf8226232437981131192208448990fd015a1ddc5918a5b29961bf42c983a3225a1e1c893864d0fea0afa410c3f91fba208405f8777001e2c8c4d78a5b15ce1bf41d186810ece44b446d81630fde47fca908a32922b1ddc37acaaf167a2b9c1d081690de9244e3bb834995ce2cf452d94bb09920d22473caaf164635bcab548c98f2e232246ac0c10e8a0fe40e3914d183a2b62464c8c90b4a071c0e485cf07f21c8482f854120aa1aec7a489150e8a1b6c0dd81bf25cd23267ee80b917a20fe439081c720be423c35d944905f253043a5933d00de239c9bb86db1f462322410c3f90d4a165c5fa88d504da4fa23cbc6a519321a2c1fc81c7254e56ca361d055036e1d122fbcb8b149d088e1118a488b472a9454c8a1509924dacadc4349903a56e219dcad50e9107c639291a104ed017e089805f069207c45998b05158e2cfc2d993d31106422c19d8bef15610cee56385b327a621f40b484c906762d4c38993d91525047e0e7811f2409120613582ef2b7e4a8c106901b16a10cee35390cf16a22244549871712862d32150c4030ba6132486084a1202e21fc056825b113e4f2c17041f18d4e017c0f88abd15762ad42c0888d0f16237476889131582224456241f180be0cec0b4848103e22bdc550830110422c320f8c1690b020a845cd85b31f8e2fbc0f842a182d2160435382a1111a16cc3c58fc729ce2fbc3cb85a314290a8654e82a117dd120619d816909022bdc22486f30d4e433c597889115020e5c2e9869d298a288c17f89a7144d12062c0800f0d8622343c588dd29ce3b442408777266628ca240c6a70cc21c841cb891f0d0e1c2431e87550bf2435c994906b090217da48fd4c514591b0e62a85810d4e433c580889114e61c5c57f86ff05fe24b4768433b80be2c9c57d833b154a2e2c58a433b8caa0eec35390cf1676224454283970d3a2ce49e28a2904c203bc19d861f20d62b7a1a4c349158e0d24089805f14ba2ccc5828b3f168e220c84594ba8693044c02f83490d862af455d8ab5158a244e2c094730f1623747688ac12622270c56146c38d861bcc0b4858118aa16cc7e387770f2352ec52d46c380be19563bb8b3c8693044c02f87290692291c55e8abb156a1a842c085b30892223443f878b108e227c46e8ed115821d543348bbd1586174c20188e12036475c24f8239057202bc603862a8693017c1a48a5115ee2c9c132858102d20e8c4898b0c86930d2436186550b0205a42d98fc729764cba361c7210d8616040b485b3168e3f1c3c588dd29ce3b44a5d891f1416295c001863d221a426456a46c394a60e8c92a8b150dfa164c62686bf15be1a2c87a8b3b0e2e083c54246558caa2a921a4cafb149a52ec150c1690b02206c845878b11be28c4579405f80be2b1c02f82a115622ccc38d875b164a13141d08fb915250a863c886c300be2ba45828b33001e1a9c3af83bb164a276c5a983490a4628d41cc8261012e2bf45a686872a5a547c5a88ccb08060a846634afd8b220fb4610885d19b9276e22286a7219e2d44448869d169a4ccc51a90c517611e4602f8ac70f22017c52e8b33160a0cc468c8ab104ca1a844ed918d1f822ba45a888190fde1fdca9090f30d1a28d23c8c05f158e017c52e8b3307461e4457e8b528f330fb43cc885f19b92bf659286f715264174aa6479193b61c845928ae9098a2a4c2c888bf121a205c384885b169a0fb48ae436fa3122eba107c75b05fe1c1492e405f80be083c3618abb156a2ae48588ab3098a11143538f272229083e02f836f041e017c54a8ab915661bf42c986810ece23643ff922114d11bee37e86810ece236442d88db107e3024262844507da2d8470e91d909ce11dc258823f03ee14943ef8790841f017c55d8a47156a2ae41078ab306df276c858420f8b261bf43ab86810ece236c3f79521142e42c4346889f088a43d45618403294a096c0e3820f0e2e187ca0f420f8e421a3449e83970d7644a453b85f91581017e02f86c306de2b6c58686810b2a1bf43b388d90ffe083c5509221150118165b08b2c841f0dbc02f86c315b61a042ca8b0d0dfa1d9c46d8af7077618141078b2f0692174c34e944b144d181635390cf165e22442e9869d165a512c5b095cb144d0dbe02f86c306de18145bd8b8b03e1181602f86c306de1d5c1dd93e30dfa164caf386810ece236c107834918aa11143bb8a3315fa2d3a1a4c6a70d1a0bbc1cb93fe841f0d24a96861f16c2083a1b7ce8f1d9a1a042ca86050dfa1d9c46d86fb06de2e2c44f8aab0ba61a74470944b0c3e4ca450a436f8d4e18cc9948891171628541b78aa88df72e2c54e46058d4e2bcc54f93e10e360c047918b210d3a100c30286fb11222c72302cb9f2b2a288444d860526513c8e3538633265222445108b1d0df62e7a766cad717162a62747c6a7219e0eec74786810b2a3b3437e84c50ece236c46c8f23088a3c9c448889f1e7e2d2434e901b28960834adf8a2c9e4f1a042ca86fd0ece236c41f83ed16c22ec45f8861f26522842791c4c51602) (ReplayFast.packedGroup 6 0x1be446c95e48df7500c5578ae7135e483c17e86fa8df31be417e834f0d7a1cec46c906315ae2b942c9862f1da22b8a39dc85b0ffe202439d46f995321be48bb90628df71a0491246f595022c3456d86f515410c0e46d88d315220c0c1ce889f04fa1bec545862f0f0f2474546473b8df21c6c91090c9149e0834108880d16411be637f8a99153e1654087890707c60fb43aa8aa88def29cc5798acd153a1bd62c986d5821e1a0417e834f24491b06891839d27e918ee36093c0875b0d6c1d646178c7624ca1fec17b1f6a3f82145ca930df241745928be30447148c5d0413395221bfc5a9412d85fa50ea009c12d0266004c08982230c720a2c55e8ab90446285c55980970d1256ec82a861f04ae072418282f91582030482d93110c7e473210bc6892b76085c82a422395761a5c11183fd157a2b14534925315721c4c087835b0af6148ca33885f1196559439d42238d2e185cadd42178392413a096c1330026044c11186892b760b8c30b812d161a2cc410b8639144e0a1c56d42178dee0bbc54083af14a104b634495bb0c2e072482a825705c6088c2a7812d0c720be4060905b095a1b540f88e010dea0a1c682412d8d1256ec30b800f0eba0bbc096859d051d04b6111854f042e04b43898bfd0b4729aca518a38850f098414387e910f23e947b342178446168c56b8707057e4e8c441908b2976085c527463baa86548231cc3931f15085e10b91e08aa32a4417f85508b47494c0b48a7d15ae2c8c58682ff2746132438986568aa32b9cadb8a5a844718ec31c86892b76415412b861703922c9cae885a30aa2088a30bd05504ae0fe430b4731838e29da111c22305f11546344905512e642e42a8871d838e417a31dcb150c73166422b86892aa9088e06081f10446416a30bd055183a43d40e3905f21c21b549584551a4a615422fbcfbd1671175e382810f274a0e8c1a7890d0e422a9210bc0c10b9a085c8e684ad08721d243a88721250d168e59e91ab15490ff62cc8f8511ae1b6401a43ad95060d3c55141338266004c0898ab515762ae4262828b157a16cc2bd90df10fa216c1d68ac525b2519a1d6d39715660ff4560875507c60eb21fec3ed075b4574534428b957216649ea9557227e45941fe8ab302ea2b042c8811b178e29a20e7c70b23f221320b0d2c92a4104ce009811302c20eb41cc925302662bdc5868b31164e2a04ae88bfd0af65374087887d10b61ffc2758731186904ce929925502660a2c2a881690af653742d9887d1106219c3e7908b22ea2a445f7850114ce100420181cf151915463ad8a85167a0bfc087835b0e2644ac3fd88030faa217c2e894672b122ce222ac8830f9e45d2205d33307250e66353839920f10eb60b085990d4e55cc1ccd327072504ce53e8b23162a04cc57943498e0a0bfc0b494dd21661c3c32b42bf8e0e4d420b0c2bf02c229345298a4f29ba05a42bd95d51105058615f8265073257440b08695272e0a2c35083a30692102c593428b95ee0eb457d416187320a2c0b094a30d425744593868908172a141d182650eb60bfc087870515a24e9440c881706b61fdca348b3d21e62cea145c28b15990eb65818a730e262ff21cccaf3161a2c545a38883211652ec58a43498af62e4a15fd5570b321d6c15f8a511492293c26e84c50b22459452d8a570e26148c51c82ff0bad0afe13285990eb63d7489f916502c60d241cc86a1057e0e8ca5b8819102e216c1d6844508165524596440b8b221e64a33810f15150eb68b28ae315b6174438984c5041e29aa15fc6a104ca1d6c57382bf16950e6657b8b03159a2bfca5b859107da205c42d8cdc869309943ad8af315ae2c7435082bf888a19f42e89015296d0a2e57d94a315e509de50e95211599086e2e88fac82c309945668adf15b605a426484490b663eda099c71310a504b61a48b3080bf10e4796401382662b1c099805f0226004c0b0812c842f1ab438e861d042d04b6198942b018212b4a5e85a520b611541fc812d042f1ab46d7821b13510586089805f002607c4a1580c120b652f425684550b4a04b646185ce8027004c089805f0266071c13b95b321fa4234893843923a9004e00981330662004c089805f026604b40e390a30b9e165c0b08fdd17a240440df92031fea0e647cd8ae883874d542564161838e072422b83f90d521c9498784a7017e06fc0dd8411081649b44d4825922fd04b61fc812d23b6115c3528fdd17a2563405f88c3004e0a2c5e281c327f504b622b83f90d521c948b6930f094e04b40b080bf082246bc18040138226017c099821711922ac452e801316a1092e90082a8842f0afc354871d0c3a085c12589a8857f1aa4205863929d5085e0e483ad0d521c7430e85cd15aa18ec15f8217187a53ac1de8d1913163dc41cb8551089a43ec05f93848aa31294789424b8c7630f41258750875b115c354871d0c3a4c3c25380bf0822102c18089a9042f1c7431d821718790c067d38bc4857f1c7431d934c8437086c31d861684ef297459f94bb1666206c3c593a315d1088e36a84ac8267044c02f83f902662ae485888a3038e1e5c8478ac125d22acc5da88d504ee2af2099c05f022604cc15f8223285652f446a8914857f0fe45508b0d060215441d086fd0b262e7c5988a27038e423a111c2bf04461e5c3bb88e684470ef41fc86a50b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148622487590d0a14845408a8d0b661a7418182a11471148604b810f1f7a30640b185210c9a2cb2290cfbd0d0a025c22494730b6621fc43e8617107e1ffc23b922107c61d54554921714ad127e224875922362b5c5868b210d0a1a741818a4f05430ee435382a0847311245088a27122e288450d8a2f0e0a043ca3985b308061a7443f887d1742211c44f885b0a42149424f88e12036312425a823924ad1b063ac800f14e62b3450e8af316023ef4223830315fe293431e8f2d295d193e5148a85164e2b7c58a853124aa19363aa88bb07c607ac852915c83c3574456d8a6b28e621f442d87ff22ba48841f18a990e420782317d11f150102ae4e491df0b9d02a605480ab12e246fc010801f00d2019c35d86a327f2192a315cda9197e064478445f79b5239040c68f088bc719a424284531fd601a47e64217929e313c65c40618226004c006848100c2087c10b453194522a1456f85f7162901860898013001a12040308216817302e434486a52b76413c35941618d0a09740b044e9990e38b42358e2e890341ec0dc924087e72cf455280f316290f5e2cc817b227d087e1fc90070ec2087a181c6850ba6097434f816085171a9403d90fd19a5087e13a8b5d0182263410f8745206d04ce2e9869f06350186060898d20b612b47f78f2c801b0a2c099800d0026003c599898f06060edc183900f24122cfc0b1817309921a9437c80610d661ae452e861f04ae120433a844d1d9e404c574839d052a50d49eb8aed10fe2d44106889f13110c0e5a98ab101e62c92145c13302260034009898f0f2e13a41f94211804e106a0c3c541030d04ce00680130606003c35283f900c213a432a85810eee2cc4548813314b613241088aaf076e0c1c37c920920aa43c40b1825707ae12042268ae684231d5c38d8211169e4c448dd8b4a80c30fe45ae898d00c20a2a1d6c3ad14c20d4c54144e9a0a60e741fe448189563f9482843f3894a0fca181c00d0026044c181854f0b020fce352879707f2071c2d2908f1fe60e7466981c91b66496438e86c31c910f5ea2f90628423174c17e8211069e0e9c29843038d4a1e5c1fc81c7211e3fcc1ce8cd307fa2c542d28adf145225ac542428b87724fbc813898d073a0bc47ba9150815f08441d382fd069e202a030d3af20b50036009830300c202bc5828b330772003436085b3099209d43b08ae90afe24cc43f8883113e1f3c1458a352a06025c0b18194851756fc1779095277e12049018b291bea568c800427b860e047a111c27b27e219b4948930b2a5102be03083030a9e2ccc52e8223160a1a842d9844909921d64a39887f108e227c1458a350c2e3ffc5a6931116a225e4057428b960a51cc43f887d10b6227c42386a10b6611242648a930eb2153c3468b25051645745a983e321ea1d545a88b4d1e7e100c470901b0bc6475c15c901684472f8c5924197821e088a030c013032e0ee45ae8275060613a4a81839d02c605dc1eb8af7144e1124341806087af454417d9305271616043ac84c907e622343c588dd1da218ac4958a8b07ae00a2315c8dd0c5e472c38d8a1487e713242c08a73143a2a74341871b07e513a6999819680c3018458644a1874e1a7c7cf4197860616043ac80130226065c5408af714a2112435084a1144e1a0c8e582e504ba236c7268b81165e4c4459644a18de609bc37f89690b021d642a784a123923b443278b2d11761c2431e800303d6426419d8b0d0e1e1c84ae892c71541128646c88d30ffe21e439d8b0c832f16040098113032e28e4539888d10fe1e2c3f7889f11ba3b445458777152222ec25081eb14221a0c172825d05091286539892b0e1218f40018755213219a419d8bbd0e421bea0cbc19709421604446878b11ba47243268ed110fe227c42386ff2a9e1ddc5a59311169e02bc52d44a18b0222343c588dd2392193437f954f1da2472c50c887f113e211c2d984490e5243d42748a590806238480d84a1093e08e4069862a89d31ca42c0888d0f1623748e4864d1da221f442d887f113e211c37f954f099202bc5908b4909d24572057c5b30892100c470901b23ae127c11c80af0c55065e2c08a4d032e287434191cb05ca097446d87ef050a4f240f58aff117631520cbcc550b02065c39891c8832f1a3413784c90b02234c46e88790f9a1cc437b90f51602174c38b8c1b153a4fc45798163021e2fc4a00819707c6110c8fd46f791a621e42648acd286a058c9f886f68e63254c340867b159a2bfc31e8bc90e124584398473ba8ba48840b193f115411bee3c38a668df31994346956c8c5f237437f91c90c9e20b2181c01302260c0c59f951310660ee41db8b3315262c145928ae914ba2ac482e82fd069e1c1407992210b221af45a9880316a2217c31794ad120d1bd6345848a8c772854522952115310c0e3ab801302260c0c5428afb164e1bfc3bb8b3d0dea1a2c87a8b3b0ba61c5c58a92550c765514552463b97c61bd434590f516762a141db83072412058c37c921b1da228a431d8b388df3043c46d88d911ba227c42d87cd11c245740cb861f07c6023c94d906a8deb2a1456f859520c6236442d8b1524aa45741f183ed0eaa2ce2181c17b2a2620cc1cf83b9076e1bd437b87570df228e45358a7d125624a453385950d0203cc37e84c5203a1c6c18187668df31bdc3bb86fb0e76) (ReplayFast.packedGroup 6 0x1ba41cc859b0a4e15142aa843b0ed202a42a4940306ca32ec71e818b182a36922a4c00f076e1e5c3798fd323ea1c3c392877b16062c8c3498b4e8877152421d4555872218bc21dd40306ca3b821ccc1ff02f60c043ba858707310f7e02a8908873316fc2f185270a8a398491a8c1519da0d260c58dc684470c040ff86890b7e1e641a4859f03fe0c045ae85bf0a4e151408d8222869307fc5ae85bf0f0e149c2a2811b1b921dec907430183fe16fc26e83490602167a057c69f015d0c060ff834909ba15b490388e920f21c1c2df94250b1a49541cc8301021e09e442b886110f21f3c40281932442058ca148aa521822a72180d255001e2c545798b21060211242aa83b70e424b6c368887c873307fc1a485bf240e16344749079284a13742b6800f0d121d745ae8bfb07721a9c1ef811b213a18444ae86b3112244049708db70d860f1c0878da88693481c47484dd0d121d742cd87990dd20d2c180827910ba21843f78805244218ea180ca4f15e62a7c590829185fa0d3c35e41ff869207fc1488a8114d22a1453593a302d210ea148c29110860a441a481ff0cae289c55d8b2702d22b6c22382ff20f223a41cc8b2f14a22b449e6881b0cfa1e2c59691ed06021a9457b4291869207fc148430191760a5493b42918b7e167c26e85d683ff07fc1a48a6b0b16200c540875d20f223a41c98a8d14fa48ec262829114e616bc46788690e9d0a4600784570d4a3f4414890f71f2222ec30f92cc83ff07fc42181ff0c9e0c0437d827910ae21847d2880515a2548c61a464f8d4e07fc1a486890b7e1d74293854526660e4c60f8c151b62043c56b809714410c063bd8ac484ef3054111c77b0c9d07fe1a486890eba1c1c26e907911d20e641c981ff15762b6c5288b0d05fe2b44382810f1032205c9d28c090ffe0d341a790bd154207ac39088bb0e96201c59641ff8ada003c1118ab9156624f4561810f04f2217443088470f9e233c0c98ab502c607fc7e8422384461bdc2d7880a84470bfc00784570d4a09dc60e8fd121ee49dc1ff825b04da09c47c88bc50602187c0b1855f07c20dd42008819102e227c42d822304f21b1c590941f149d202e40582790a3e215c7d2885115a21d3c52c480b95ae2c8452788cf10922b4237bc2ff0eb629345798b0115a21c1430bc4c527b90d262df858706922a045348a8520fe13242ba81690aae10ee441877b21162a44a5b90791472508c1c943498b0e10ec4218b2715761c1c83c8393161a1494ae8834915ed10ee2c3843b0baf1dec30b8ac488771c1c26e907911d215b41c992550a4a379ca1186c30e0a147c21d88590dee175c52946c396422c543618af28b0f166c26e858710071dec54845878b3613742c386fb8ef62c8a2c3c5bf0b0e043c7b585450df6371a3facac50746296a374c45725ae1a9441982770dd20e0c33b479982f63f9a3c3c9d10f0e31823cbc05900ae0dac85f47878d2a4f7a3a7c71712c91b4637684c308061c5c433889d0da11cee40e92148e6330546e1471d8aea161c58846fba656046c26b8f8e8df3058ca1446c38e2e100c34e86c28def2ae455e851f10b110ee55a8afb16021c5c21d469388061a4a379c8331bcd1b0e224947322aa21fc2e592b28d8309d41dc92472a051a4e13c88651f5510ee2ba843a8caf2b6c55d8b2705fe0984442443b89920bfc0b4843a8c9f2c8c90785871b8d19361db88328c5f0edcaa34617967a2c8c605909704f1178e2c3858b15ad1636ad986490d1643d435291270952113469f82f88a4b1a94226875d20f2042c87b91268a431a94280c00f208913de5638a3505fe09840b48375103a4cda257c7090c86458224fc4f709fe381221dc657266d0a8638486430d2610ec3a7427b9d86479c74e42778086012425741cf964a2d442628717158e2a4c592875b05fe073a111c85b04f22ae458e8b210e2e250a0e7c70521fd065e2c68575167d02ae0898013001a01840e784dd22ca0f5c240819b04ee1d6408f84610d2a065c466807b0bc602ac1118365280609ec2bd8efd1c7e3c0c6a58425092a222213dd253164629f45868b1d153e1c4c92a9454832f2874510857b032d047e0f082a104f65014ae8811f0c5d09ee56b857f04f50a865138a211466286c51685b322dd09de1f98531044602ac46641e195fe29cc5668a1d1f7a2bca0e7c00d0026044c1eb8061090215b42ce876b0ed207840548277039e1d64224819704f6574408f8b3115022b6c31780f3021e025c5508c19076e058c90b94ab14a24fe43508161004a046c5aa411fa8e616cc43e885b0ffe219c150871301e6519c280810f080629ac5338a8d0c2e0edc183811f14710a86548920f15ce488404b8617155e3064a6a8a5a84f71d649298b2322362b5c53e8b0d093e1c4c92a94730c2e21f4527886726220ee413d8b1d28aa2a7a0cbc44924a6289c5108a33142216cc0cb41cfa4a628a459e8a85164e2b7c58a85310a46043c1ad9255088a025c34284eb10ba218441f880508ee0f8c0e7427796062bec5398af7159a287457980f3021e025c54e946718320c1c42e816327d61fbc13b8a4c83c300343b4876b022616742b6801307ae0184240872921ea06640f042398eaa28b20f0c7290ec2193c3ac86c1089208e424f95d10a422b6c0f08ae528e616cc571869d10fe19fc7ff82a11491)) (q (ReplayFast.packedGroup 6 0x27321c4c0610ad21c7c1c480b7072e232c3a681b5037a23da1c4c0610ad213dc1fe871f1bb61d340da81bd0db60e221fec0610ad20f7c27b83fd03f61684421927b11ce213227bc06926e60f7c0308569108613dc09781b5037a2f0418044f78ad21984030806926e6210c38f8ddb15ba4c6406e86bb0c661d0448681b920d21e1c282900909ed243693d92bb0a4224261e581fe91ef1b6c90448e787963b0a3b8d203224e4ecc35c4323864638346fe83291d2d14f629e85e3918a26543a84587a24a1dbc3b8859f0cc60d9a1edc5871d110a4e1518c3905260f6c014408b8d121d7439186a30bc6022a442d5290d46221246ac5391bb5232e05b8dda910b2324442482d92921062202c82d0a11089e202822691931994863489d8d4a1d1435c43d19d623abc7148d3507a23ab22c3c1ff1016161c0c58c7718a6479c64d488d9b2e3aac18a8e708a131ae435d86a32b2114162848504910b1aec3468ddf26be0aa2202c405045d213e9da8847a552211a297c4c1109e21c43c9852f005e39da434c245047e39ca191ce0d064a0c8c6f0486597aa2732430c1e32a691b0e3078c288d83367c0c88cb280030d9484a89390d861b046d38d4b1bf23ad48c98e93028a438c000485986ca1b22429cc470df121468718de51bf121366ce8cb103223b8a424c26f294d211e28a86f90dda3e22421c71f02551bce3798e3e905b42548ca9092897311ac25c4829805a00ac6314821899e144c28a872311a1202e6bb8d8f19fe479c6ca48079aea36341968d9e9007500c74447978e222aaa15bc2b3056d155676d85551d711e561b3866f26691e1e39389c48eeb08ec12082351cd51d3e06880d91aa5051e0a581468e73053c0a48de88e63144c28a872308311bee3b0954a828f051c6bb429385260a8c33b42cf80523dbc5ff41018a2601247bb40bf881e02fc167826d02011be636986d90a2909e666682791c911bde0108418881b123c65391d2843b0124206821d13511bce6eb8d271c62479c71346c9a8061b1ea0886c7031e063463146c7991206446be42d784d60b5c15446c386ca1b042c48de5146e0d6c52046c19d9235847778e0f23ce3a8a1b1c139025e0d8a35ec50921d11aae35589ba887710ec52f8a9a8d57124c24c8d6a8c371ce4a8a45ff8c3617fc7b1842d1e951a4e27183ee8c3710bc30d42d7a3c6401416b46579bea1a6449d924f1f2a1222063c067018d04067b78f9d020200a2327c02d005e361a317c499283114fe217853e8b371c9c2cd462d8932124c69d461b885210c47a94611884e10ac7a345ff885610cc7a7453f88563c5a29ec53f0a7a01c22f1c5db0d55175e0948d0e8b5f00f401d8d0e8b4f0ef40e2408d838a04d404680288b3704e492690208b1b391c665818b1b61162e01f803b1a5d079e76f8e031d7e079c6a945879b9e347c8f38e228aab353c6fe91e71d2d0ade15b8d2e84f7077457c41e7a3ce3a620adcd5704f6381a045c5db02b61e8431690310116079a2a4c42f0f29151601f803b1a5904ae7f9811b247e04aa298c42f0a65149e6d883151cfd01a603493c68a433b8c71a818d1b3913de2d081fb09eb3c4c77183c51d8512a679884fd1c1112069848d3688eb392c6da818b199d10ee52f8a708733038c564929886033a240ff83c51b5909e60c58db284ef055c7fe86b8844705346bb41ff9b2a32940c58e2a839f171c2e58f06832f13d4a8240aba50a0574937406180c200340558779152502ae030800d0c36018400680ab0ef22cfc0cb8ae903fe22ba0cbc0ab00c200343bc8b3f0b7e15a40e78197044614842c64223960a51cc0ffc87d10b609e459241cf80c2003405581cf0b52255a0e7c061072e003405581970b7e15a43bc8b3f158e132427b82ff02d223dc1cf90a3278a047e353889081570184006861b00c200343bc8061001a02ac2d78b05131e1d7c00785bf164a161482e910f04f221843e78805032648840b18ab124d61b6437080f5201e0e5c5c88db08157018400685bf01562ba42b481cf02f6571c58281ff14ba047c51a82772a41047e582826f0d1a53c455882fd069e1af408f41ff82f61b020e7c061001a16fc0558397039e115cae392b103724a1478a83c71dc9073e030800d15d22c14259858b0b7e41742d3873081571d7c030800d0b7e542c2b4868b01561ba4592910f160a09e442b88510e9e047e87a8b508157003c030800d0b7e2b1c2c28b25221e1c1413c84c50bfe215c43081eb1f4a201445d8ad124422d3452e85d103ea20a449081ce815307d433f828880c302a408980ab1f16004c1eb806109023eec2989079023d02a605488030152088c54285750b7e07fc26e859f150223a45468717240e16fc83f8a850b1a29cc91d9316844702a40ff88030d121e6451c875d0dd229cc35084dd11d2481c1a5859b151a284453386c914d502a60548223108509de81e8474844702a40ff85bf04462c9c26e856d240e41e42cf8b0d0b1a50940878af721be21f444187ff0f9e48840c986f91541088e9038a2711d22cbc34487990696294455082e504ba02be38c80ae815309dc0548223060207fc00786890b7e1d742cf85270a8a15543bd8b3d14b628cc591825d10b22c0c35293a7224e56cc866825716964ed496584a884ef0c042df85270a8a09da054c30103fe1a242df875d02f6) (q (ReplayFast.packedGroup 6 0x1c1c3a680b721024922046c77b0fea023203dc39300f60b5c3bd8d6f011904a61dc80a184ea424a046c77b1606296c5488ac5167a1cec45f407b93aa2d12018c6bb0d7210e43518418800301840008031008a01ec0468539118a1d4412b84391351023603080a100f600c47d9812f0272011400081b5037606f490494ab02520e744df86c90b9a3fc46c5840708723cb40464129814200c40de81b5000203940308fb302720e2c0c48802814301ec0308031025e011400080e5014214e4941853c8143018401881bd037606d41cb807b027213cc2df94031c6a3b9476f8edb1a86034c03c849909e101ee0008061006204bc7fe40338e4e4ada018c00100c201ec0e380e500620e7417a829b006641541fc899517da144a019c00100620e7414d82f505de01841cb8117137e3054072807b038e235401990590b9e14dc82490d90d9206e4a01862b026a02843608eee8143503c3bb920e8067071c2e68513233e2654796901f16b100c660a807b038e01840008033014214dc0188f8707f21a945f68a7720d6415414584a50e8a06dc13c403180f6071c00080e500c2028429b91c1006206e41a081b7064604a47728edf1a86126454e412980f6071c00080e500c2028429b91c1006206e41a088d5280500c603080331ff2305403d81c70002039405085372382235429094030e4e0d1c37695810a362fb453b8f2d28a2106401093310062129413c40a18066173c03d40338002039403d81c700c217342898049006610244d48ad904ae56cc82a8745036e4b0c2d2403380c201ec2e68513006606e40508421086a018403d859b182a23542df84f30336500c7708def1b3a3b7407484e318090286030807b0b9a00cc0dc859b036e305428980490df2000407281c711aa16fc279819b135229dc8e0823104ae093c59a83230bfa193c8b985ff28063b846588ee51dbe350c97a80cf044d00ce030807b0b9a144c01985a506ce017c410403380c201ec60a85cd0a26012437c800101ca16fc279819b0d160a4c0378421276e10e421a884f20d63cb424486a72752219496a827d014207141de83210e4e3ddc0ea829f006638d47708def1b3a3b742718c0e8067051c09482a31e6639fc293873500650a8e39b85328253051c43a886d0fbe1edc0948d7724e6377214fcf311c96382482b891885271a2c2e6851300921be407281c7135229dc8e08ad904ae093c83585fd1e5a514433691732ab6121c2448727077a1772125c4990975089e2d79071179a1ef424c85d682b70bdc9b8407b80c200042b492ed1bb500c63459003091100060308389038e072400085390bc619243a8400180c2056c1cb8117006201ec0008fb3036a1b22000c07b02b60e5c030803120b20e741378117071207240e3819b0d1a22141548c15094a173c29b86bb04a601c4021940300020dec363407b80c201ec7d98031036a056c1cb81bd022e500c08ec173023a05de1e4941a82e73bbc1e48eb480f701841c48031182a056c1ce82a3072e416408b81c900f643c42e793e510f61a8c11381b902ee5614a019385200605cc9a1422782b601841cb81170d760e2429b865f0062416457581c9038e07141bc94030bee05cc02486bd26361c320b9c135241e1ddc82e41359b4e368c68189b48063056c1cb839d04de01841c481c9038e17340188135036a05ca09ac031071217340ad8397073a09bc03081c9038e089c0de9209026a3fc2113c031071217340ad8397073a09bc03081c9038e05ce28981358d1a092c35d403182b60e5c09a817302f6561423d8061071217340da851300922d8c4e0856d038e30541ce829f006211840e49137036e06e415181170b7e13cc35d90f10d46101421c89950832342ca018231079e0eb406c83c907b504d61c485cd00c2056c1cb83fd037a48247f88045026a2bac375839d29560a4c0e487950376071c60a82a3053e045c2df84f30d7643c483482270d4610e44ca9003083208c425e85a5079e1184a01854501b2141426d83c91d5a3acc0a683ee8a0b0f246c940d99dd63ba46cf8eab1dda03640a684e30a910ff603083890392173428980490f2a071c60a815b073a0a8c14f8397022e16fc279819b27ca1aec03d90f10d4e1a8c7aa8439132a400c20c8d0b0462169425e83cf08c2500c1d683db09ea0ff426dc10f09b62a4227ad2f51bed0ff61fe8f011dee0364214852e87fb0fbc71c8df307fa3bd21edcead1d661ce434943ad9b4a33f46d48d931b4610bc97a80d10c5d056e030815b037a04e4a018ea907923b6a0c4c26f2329056e1c4806102b6062408b850520b20f6c0dc932b109a13d41d6858114c90f6e1c480610a0a07240e3819b0b9e1aec4648537215a0e2c91f81bf07b514162e688c909ef121c0dc8177260a0e1c3718100890f144c02488468313056c1c481c9038e018424381b9036e13dc27a887b0b9e1aec84885370312129432088cc89ef07240e3819b0b9a144c2cd86bb20d210e485685551ade1ddca07448782b630544848e8887fb10bc48c415b871207240e3806107fa121c0308389182a056a243cb352b0a54a4351848725ba509a0adc1c703920ff403d819b1ff214842e786bb113a14dc85681e71d3e056c40589b5031a126468f43fd80f6173428986bb11922274900899508722dbc31b86f680f701ec9019123224e) (ReplayFast.packedGroup 6 0x14dc8b9904303720c2c206403780c2000403d80372b761a2482a81c707f2095c0e48bed132a1ff201bc061000201ec01b83d711ae16641c480352b42444c2cc93d5175a1b4c34b84cf036a146c37c843714ee00c201bc06f03720004045907b00c201ec0e381b500fe02947f982930d1204748b286df1f324af41bf8fb116861bec47994af0d3600dc06c411d80021a2403781b9011641ec030807b038e06d403f80a51fe6072414985cd0df2144c3b7804926420dfc5b18b430df623cca57869b006e071406cd40307e6078479f87590892031c06c80f3031103665228a9902c22852063ca7d163a28845278f8115ad02fe22a945c814b450c2ce848f13721be2045c06f036a01ec00080610d12022c1c9808d8ee61dbc2e686f881170004344806f129206d403d81c700c2022c2e792bd0a6e3ec40ad803081170184000807b052601bc0b181b900fe02340db9095280606d42e686f90a26022c09a932108724c5423183f31e7e2f2c09680be811b450c2ce870b119901fe030806f036a000403d9585166a01f47c591430d2a45640528fb1129200c2037c00100fe4904030807b038e3fcc0e482930d120474364859d0b9a05cca018e89011a031c17194c105f201bc12b824f0d6651449bc866d07e63cfc0bb80d9071e0bec0e793fd025b04b4079831914cd073e54f83a7149d05de3ac8f3f00c2000403d8293073e06f41e6955b104e2094411870f0fde1ffc31d8177098e03cc4098a9082ef29f458e896f1441031e030800100f6071c7f981c900fe4904344811d05261b242ce85cd02e6500c0bc88290b7e13cc0cd88c90a1221ec35d915f02ee23cc900899507924c84aa9823101b2031c0de82170a8a37340e784f5117a1ef43e09071103e16f4a8d84b11972062c71d41cf9052368c63183ad08d636820e2d31b228905e665f8e41031636a20bbc5131fe206f41c74173a7d61a9c7f886b30d720bc44ca411da46a3f348a1859d0042114c38593530b9d01fe030800100f6071c7f9829300fe1a24a018e890726487c1de80d927c24a246b780f3148903666cf8cb3031638da040cda50e6636aa03fc061000201ec0e38ff303920a4c3ae84f3033601fc2e691650dbe036490180a7246a550401080810d2e1dcc14c9403277e00c41de83d102ee05ca06cc061000201ec14981c70b9a500c000807b0c723e2c14c8ff322460ef408e407f80021d7403d85cf0b3a48d434b810b267201fc04086770622007c0108a6f240601840e38ff3052616fc279819b277e23cc1de822f038a500c2a280d902f2143c99087691db650c49f04179a40605e44b886af1f7650da0bcc6bb268610f41e883c900723bac6a284991499036620c83f7178229dc1e882310d760f2406c8253005e39d20bac4191f6104be3538ad90d7104b638a8796817f1544562407b8002018405f806100f604e4000875d0d1204b4352812f188e166c37c81bf0eda43f42cf412f8e4e04e42678f8308ae4034ac0817502f2103c33782cf14c619dc0f190b4825b311c030807b022e166c9e183bb07f901ee0008061017e073c096807b036e073c03090fd000201a434481b5025e0f7c3ae86f90a261db4207859f099e4b5c22b866f1f4e0e4c1368d90839f000403080bf00f606d400080610d12073c429876c839f311c030800100d201ec0da8689025e06e41ef875d0262074c267955702f619bc28a83930e462ca4a018d99039e35bc77541d380c201ec0dc8001036a4cac098851300d21a240978769036e0f7c2cf813507220dfc5b181d323864d0ca018d990b8a483c6d241d3a95e30b435382e124e23cb209ac08b105904be3b9876f26ca1be205fc689044d01ee000806100f63e0c09a86890d4a0a2c13b830110b202fc096d2ed26322b7205fc12f017e04b41c9412f825e06ec7fe889c825b04b48e183b91f4104b67c1891a817f1a9413b828b07be1d7408592412172074c0978513017e0a7c1de82ef0d6d01ee000806107b60c0403d871f0e0e075203dc06100020f6c180808d188e01ea046c769182a1b2203dc06100021a241ed83010eda01ec1c9808d025e06f47fe8833119221ec1c788f31fe2400c244859e811b018400083db060201ec1c9868900d2144c046955b0a2a104c37693eb07dd023603080691042144c00083db060201ec1c986890dc61c8c9f590030832470c0139303018e07141cf94031b32496c49f83f3155e2d3c52d8a911646131c096407b80c2000434483db06024904046812f037a06ec7fe887b06ce01ea046c0012482018403486890eda0f6c18083df0a262084202955b0a2a104c35186ed09a6167c0468675194e21ec359829524e207a2046c1310dca0232202c10b0eba1c8c88b93bf07fb023409843018002018418087070b0d0c0600080610d121dbc36986d9182a311c28a812f037a3ff418043db87be01a49b9927b178204bc37c85130d121dbc07083db07264cc42ee83b900420fbe8e1803087b71d74085924105323c7c3b886a70b4d0a2e352875d0516042c85c9433224e0e6414740c78d7600c421c864b0042031a1c5c72702721be428985152286134491a869723ee0a64018438987ae0e4c46b437986f60e4a16bc8bd093201cc0698f92853f4be40e280bf0a250a4e38f853923d5089e38f870708ca075605b874c8313483c40341358e3e)))) (q (q (ReplayFast.packedGroup 6 0x44f2109c7a50fc6084c05940f981f242ea09ed103027918be1c88f8b0555186602291048c2b236442d88db107e3024263858f0d021bf41f691d9210a3124418949b09ce08fc21886c486ef1a843ad8376800f1c843aa8007221a0f64a304611a2861674a94870b119a509c35d86a326ae10f4010864b00ce3f3227ac6890eba450c7c5859d2a521c2c27a88cc8c13174c38b927911c1175e94485d68bff2f0c4d245fd939e1c4c4f1427184e23f522fdcbc3134a0e2455e45f791920b6a0f8d30f095a1aa446140c183e203049a745f5979e4d122f1c9a50742268a2eec6a523a1176e5248a6b15c64f2450d425993b226f44f089cf080609621bed20d06f90b0e16186b8856f134c11082b68baf29141d08a468457009c11545bb9e823cdc2718db883fb4ccc1e040d98c7a22ec615910d0ea207f4390928701b116ce81a93bb27f1169e4ce89a113b2058c9dd9439185621fc4ef8c091289161e0b385868b370bfc08783708b0f50e444187cf1eda161a155c391279e1a5c137924115ea2c1c033824f0555161ea698a108aeb07aca9f44a9872e127e609849f09511566a2c83da8463273c4e589a3137a264c11889e0803f398c39b8e40801f003c00f41cf801e073a0bbc00f02ed155600786fa81eb003c07a4483801e120a2a8c00f23fd151600792e0851f003c147429d801e0a7229ec00f1fa114ce0078d908a5f003c83242c3801e0b0a1bec00f06f9149e007925e827b003c09e4521801e50ca09fc00f027d146e007902c8a33003c88e428d801e0a32287c00f0ce514260078bb28a0b003c9ae4503801e2f9227ac00f293d13c6007939c89b7003c2fd44bd801e1862258c00f206d12ae00794ae891f003ca484487801e4e9a240c00f187111ae00787a081f3003c07c4465801e47d2231c00f107103ee00780fa88ab003c96d4453801e4a6221bc00f254910d60078f788853003c5f44413801e19da207c00f0ddd10363418681143510264ce91cb134108c6118901911c106ce0b381b2880f249c55c44058b6a059ca80914916190ff60b389ec87f3212c25f43f386c6264a1f7c6650cda1aca1efc00f23ba55ea1edc021004e116c5e243d188ae520a1d6cc1728e50af66a28d31065234420d9c6cb236206ca09acb330b6a2cfa08ec11d057a3d0a096c12d026a3cca1cccae9169a28d45498fbd16490e2e0b391490d9615642238aca8713059c87643678b7e00321b1c9cf0b6a27621a4d02b058b003c06f82c483630ea40d8432ba42e27aa191c45729e501ee22b926b09561d1426a866d00f50c6636d896c86230f0c921430b93be26cc5b089ca860327cc18089f883870fb4485407b80f6070a180ca0116c2281a10bc429042d02960528202806742fc01942d782c6460a16ac0cf0f4d0b3e38e89c6856f0fe4960427b8ade09ea152c7610dd1089e1498226853f1c6c19542978b2a55d2145c6fd0a0509ee380898684ef1c5c785426d8db22ada12cc5b322a908c62dc9110845f15d43e8421d8e0225ea10bc46b01ae1e8c5be420d81da1cdc0e041ff8376072a05bc539016d078e5898af1163e2c2c43589f683c3502c35c41d58002072a0e9c29725a5073e07183992a4d02362aa8323011a29120e2c0710c2a08aa0c7d27d0f6a4a320c4caaf07422b120bbc6af182105d6217861082e733b41a48e6082c3197415291b72046081a0adc76b0a3104e61a093070451007e00f8015003a09c481b4135825a1cdc773412d8e6a1ccc770411d8e661cdc779410b8d764a3c35c40d9a0524514101802707ed02fe6458c65031e35fa05ec6bb0d46192a052c25326b60822051c241047639ca03dc5db0ebe115c91440618e4e0d1a000c06100020574052807b014614e432281c9014e04e499140a380c2000494280e1014a1c7c03d87070156045c05e8393021602dc9e182bf0b3e1d243ae81390a2a134c1ef8b570a26195c2fa80a2817b01ec83c80a480f7018405288430002057403d80bd0a7207240538139037a06d44509323181a1b6c90483971b5a0f240ff40bd80f60184000834d09e6066c94280ab16ae037409c8117072e02f404093c2817b16840fd8e071e52333479a947b05ae355a03dc061000202940ae80e1250a14e4053813900f5029e38f85130df214540248e7d156d0296000815d230a41dc35d408d856e1202045c57b017d02063f386ba80ff09641b1407ba646228435d4037885e427c298403184f608a2000c061000201ec01b8139022e00c41c9806f8d120232018c07b00c2000401b803102721a5cadd905521720bd40e39039132a14dc2894031800200dc03d8061006206e4037403180c201ec0008037006201be2cd90210b9a1b6c95e403180c2000403d803702161c9c09c812b00de01fc0e38697077600c429b85cd257a1b6cad08fb1216a29dc43086c30d7500c601b83bb073e0184000807b02161c9c09c812b00de0a4c03f91130d2e045c2df84f30336231c28986ed09a2100485a8031041a0b5410e82e30d661a6c04581791b9a0f344138823113e20540408b3d0f222b12040c081117a1f0440f85bb0b7a02f438886088117022c59e8a5b16462b14a518ae681171cdc39a835b1cca29a40b48a8480ff072409c875d0716029ca9385370b9a00843518175257901be39381392286167436d870b2b421be47d89021216a) (ReplayFast.packedGroup 6 0x19244d440378e3e14e4207851502a60cdc03181c909b5006629c8618802b01643248647002a006429c86191351006600a80590c8e19249cb836711f626a200bd333133d0056330801900b2005c370871f0e7a011439f86e3002a18f43948b7103324e5c070804920be050c0ab803700850116345844d0d4a449c240829d2615010e91980e108c64e442e7847b00862cd40464043a7224ccc021803987864d0a01bd23308c6023c30f868b0b7e11449f98fdd0b2e15ac801935702c6501c59a8027253a09f4999804317060f0c8cc87af008a281c01b8039148501160298045078627e401b80391479014e1e18589133e06543e788df1da227a401b8a3e809300640708962802f012400b801500b2191c3248b710cc22a2402940498032005402c868b0cc2015c2cb847b08c64f449c880e10092061459a8e550956010c82f83c302ba4d0a024c015002e015c2cb866124660064070846308f64f449c8805916e24e5c7e7815d06320124046c429289a465418895910786465c98e808c809319842319333008656441e18049263a175c7524057802e173a022c5930461010e357829c80730eac5338039111900de6898de307520af402180b1006e3b1c01cc3cb0071010e0698a4f1d8e1dd43fc9325085e3cea00bc0590d16150c00b845127e6165c97e87e0802f006402c86490c8e00543a0866101f24d849cb91070032016432486470a86036c29c861f16e2198400d80172b1e241426c9391086e0bec2e689531caa010c7e2876512d22614435860912b1010e48188fd120223fc2e98717051500de5258aef21ba29b200cc01500b2191c324863d0c3e2dc49cb8661119a165c00c8037008626a4544805300ae0114118405782ae046ca05802526ae377a029c753110e054409d9157118901161e186611512191c324863d0c3e4e440229357206a33e42eb8049a41214ac18c4045a4661984544939116e2107491883c308c2014c6ef80e5116a0be418c8045030a0e1c14a80491b7238447a08f371b6e063c79e40498092293454e83b313e901269c88047162a27e4586886b164101161c785d719f1010e02c863d119a4e5c2cb80190b7e006c02b958f0c324d5c6ef8043001a502a021c61928c60124021847111de011c47540378d4e54a4179801900b200dc053861902a2417a01bc0590c7a233489193ed00321a9ca948597002a191c324861f0e522dc4345939708c219842df841d008a0d9c9c882c5281648cc0a1839d1e62127c6678f2b1ab2033c01b404591f626a4118401980b218f42e688cc802b01643238649008a26a402280150e42016432386490c7a187c5b88661013a165c2e68a89182a038c0388f4904da054497b83190a2a400420e939103a60d445848ba7004e4eec9ab80191cda061c4fc8af30162293a0e9d5291bbe1a9c9ab80271851038e3908661013a173460a8a890b2e005402c863d0c3e2dc4345939701ca23246ef900326ae26dc5cb8511206a0aa49c8839d260211d44c0409d802a0164323863d0d16113a022c05700aa0124022939703963f8c1b388fa802b1c8402c86470c9218f430f8b71272e11842df872901c2038c04e912710f6273400a8ad504da01c44d48f49182a050c0a88319068a4bdc1238c290062009c8218bcf26ae22cc2b593910032061c579890b21aa3d6c4fc842b0a6a21bc417928d1ada38540ce8e5a830f011c4fa8a731c42059c57d4047921643542718f5a803327644e789bd13c221ac4c9401581c60274a9480590c7a006c00a85cd26ae509a00ac049002e005400c801b008a038c04e88c901c2016431e9397008e4cb43a185cf0b2e2dbc7f1839709b21152071c0e10cc2448c214409d8e420164323864916e202745d580450032038c29c934b217e0d4418383c1000223ea071c72100b2027435786610e9a1b3c14e850f0b9d027602c86af0cc21d040e785ce808f011402392f680b31a2c35d8f2d013a1bd424280e300b6006c1fd80590e1214b2071cf2d013a1bd49cb86bb03a626fc39080e30d161acc353866d030e1b6c16a82f928922cd4a608b17071a0d1c0de83c085ab1aec796809d0dea038c17a82f683a71aec796809d0dea038c34584850d661a9c16a81d325260cf417a8ad505ba1d4219ed3a907f6008499841d381c6074a0c3c749030e1d2a17bcad50b9d0b5635d8f2d013a1bd4345848500b6006c02c929307f5016602b805900b618d2168c3fb00424c2a04ec5cd0ea205742e687510d7618dc17b809d181a1b6408cc8a1118e072a04ec6bb0c6e0bdc9cb85bf013a279400681ca813b1aec2e6863705ee09f43a885970d161acc353866d1e5a56cc5b8939708c216fc3948fd903360d9c23888fb14ee1084257811908820fc423f8fc926262c248d68321067a2e6420f82d1013a3d046b88cef1eb60b52168cd17190a38541688e16883f37046368dc505a2341a04ec0e9159e07043dc84fd0f3635b404e8ce2823311c43a88ff5083e12240128299023218ec80988a08c77267c0cd863b077a06f41908f1d1b6a38244b08f308c7726941d18f1487e312bc47d899f0ea23f642b6844108fe0fc4320863a8c9f0e8c4d246419fb21f741ab864122722d6c45046419e7e26f44ec89df25f6269231dc99f0ea20d3445093f1072e0ab44d281eb074653244d046378d761a2c35986a70d9e)) (q (ReplayFast.packedGroup 6 0x98417f83ed128a432c449888f078a45a22bac4c704c20bfc60183751032206c604878b1efa13942ad4257962a272c00089f902ce095c9038a2105064bbc56b8571802a0732141c5ad0b6a2c6400c8b0c84af272c58a800113f2059c53e86890eba15c42d685b70b6a2c645798b0d0c5e56ec12b86a520aa2a2451082e30ada187c90e8ad71eda025c3e58c090fde47bc1418575163915c653e8b2306b6272c0008571289e3b922b8cb23139600044fc816714fa0e4451092ef15ae15c48a184f502c21c2c3538b21163a293c31090e68ae336645914559a89a502a2a8c001139512c625885b08a9b059c8c845478a2a1bb4030452d8c662e0c2fb452b8ae215dc58c42578d1256ec82a825722ca173c06f9348876705fc1d9408b93ea27f44fc808b13d9149e1b68b0f2a6d146e36993868a1b1c0489a84e68a0f07e4a2382531b1253a2278c4f116322d042118ae089e316b44fc89f308462802277cb870b8a084226dc6d710dd13667f482470559134e55280f3167912c6000820082fb4e2c0be839c895f08244be44a790f615aa06fc41501bd06064768c2e80ab01540c0400f80aa003a138c05504e104be02a812e892b01542ac43db80aa0f6a0e2c05503890cee02a833a891301544d4448580aa3f7a240c05515b111ee02a8a7688ab01546c5445180aa146a227c055211d022602a8088887f01549b0443780aa2fb2214c05520bd107e02a9040881b015481f438380aa0e0a10cc0550431101602a84b087f7015481743f180aa40721d9c0551fad0e6602a8bc0855f0154157436780aa3d221b0c05515a90d4602a8f18867b015445a433780aa3b52188c0551d9d0c3602a8cac85f701545e2402980aa00a2038c05500e10bde642819d18b50bce0d48dd885b7044c4ff405591f6000402a896285ab38640ce8d70842319f410842c58d4e17da14ec29d1da50af62d590c0830303f4186818082ab1aac6b941378b6e2cfa06fc7230d52411c8f8861d049a10fc09b853b00e212b425380df10f504de09b95b502aa47c4843854c826f47c409b86330a9904de28386d90d5204dc87c84a7239e198c8998568853b350424a8ed685170d4c1a78a9084db1a6407d42319e8a3a9c1598ed8801f1a343af800f0aa108b63438b648423131c223917083a7115c7ee86a509e243c20e1c1a7034237f20c7ce35034237ba0c3c2e51d95058635184f482a714949f641198e4241e4344863d221a17e487580b706c2151a07cc681251503c607b91a281c7264c4ec85b7137900fe01f915281b72074568409d88721b0c3078210811b13ec2e1852880c71a34007405b80b6353478284951dfd016e02d8d470926352202dc4991df5014e5f08d16809303c4533404584de53c2021c58f238d000e02280030086006400a8a6b150227b42da8bb8808b000c00dc0011341000e0218015008a01243aa800300b618c2001c043008a012400387210e1e00543aa9321177a228c00085790032000c622851d04b1000e02480070e4218f4001909915aa1d4494389a8800f1a1c45d863d0eaa1c2400a8661221a2d94a30800721ae006c56a909922f901260008015136600042bc86fd0eae00645dc91c711b6236460489df10b6131c2e883ed23b231242738313032e273a022c0430af2006400a804915b627cc02280530eaa18f44519321159a2ef46b28ae5081a100c9948c011491014e56d857915c63b444698879080a26ca024c0430af200640248bb9238e4e4446d88d911a6228c604885b10f2014c8ec83131891014e5968e7914010126021822d0af200642df87291772471c9c888d9114601242da89670c2a2cb2024c85b0dfa1d5c50089fb0ba20fb40cb919c808b2b6c2da89f280871bf43ab8019002a198459395192ba22b7c54286810ece236c46c8c0910b6010c59d91bd28d22a9417d800716720fb427791d880872b7c3408a850d46224459c83ed17e2276201bcb15080e27e2010c3c32a560b6a00cc019181a14e43a8815d0db20084072811880431aec00cc7890e3e005431986490c8e010c022801920c2498c267804911a2106474a80f70042009c2b68599267225d40c0815123461194a0583070de21d0c4aa8c2924ce2f3c0b08ae9216e1d9c46d87ef0bb50066022801515be00540318015008a2b5c02189f30f12191c1ff80190c9218cc29c86610e0e0a4c0ac88b51fb256ec06e80370ea62b3428685b7008d011602180150f12191c1ff80190c9218cc29c866100a6011404687070d120a4c0ae88b51fb22f0446495bb01ba1ae401b87530d361a9c37684d30a1a4e0404e89f9018f27d40e18a00813b111c3ac80db0556027406389ca81b706145878c8d071217fa04ec4dd0ada0aac1c785870b4d0236029801500c7169474a40598d02015e53c876680a700543c486470c9218cc30f866120c2498c26788d10086058c07b80490832008401393d5030215b42cc8151228256148d182070a4e502c4aa83070e86232497f9267179e529c0298057145a421444a888b0f9a23644ce819325d2043c50740578dce0e6404b8b61231e2a2a029ca21139629f44be8b1c8093498c00c8fdd02a2037482f40458a72005402287071745011600a87890c8e0ffc00c86490c661c7c29c86610e9a173c01b84d1175609b42d280dd2b76106459c8afb03862c52021c0190c8e) (q (ReplayFast.packedGroup 6 0x215c41d817100b2179c0ec81f303de179401782ff012a09f438184470016131c2bb949b22ba169c273847301ae10cc47c878f0f3629d404c807728f1002e223895f139600042bf81692372024c4fc8473012210c49d6881b0f1656e484186cb099613340058855097d04160b581d9021204120b5c1d902e20bfc02c802f0bca07cc2f3810510f222aca4587030ba21d6426387d502d615dc26384470e0617443ac88f913ca010c46d88d9107e216c239949b0b4e139c21885c301ae1cb40cb937e82d7076417f87030ba21d6426387d502e2025402c810510f2522c4558577088e179430f854f0d2e05ac454860113c205bc4e791f11e9a26f4322849713c61cb4108416f8c02278427990f50bf905ae0ec8059020a21e417f87030ba21d6426387d52916096c132899f012a1a5c2bb84c702e2179c0ec85e503d61c0c0b584e710ba20fca4d808f05de0aa20b5c70f0c3e1474396920b13c504167d2887915ae26cc366865902dd016602c8659020a21e40b58ad7136605be263857b2a1d05ae08280590cb2194c0ec82ff012a09f40b88703021221e42e88759098e0fb42bb827b084647644078b8529161f54286889509f21cb4420885f08e6169c06b84db0a6104261b6854f139600042bf8036820b016413382690ca6076417f81710e06223c3e387fb03b617b483e91d907d20f944e5895f0afe05a418e831702120414122877f25a21e1202cc1d905fe05c438185e102de131c2648ad7161a111c10a87fb11a601644e58b25000215fc0b486cd13f20c5c40d834d0f164644278829302d6576a10ac16f098e07647d286cd139505be0ec82ff0e0617443ac821502de1f5210ac1d9111e076c8ec8215139501662be8058842b56e440e86cc83b71fec17f8ad7217a26ca0b7c1d91f4a1b344d981d91f4a1b3443c81710ba21d64223867d1152272c1f6857704f647644078b852962087444a843309f2210423980d7092e0fe204dc2150ba902560b881d90e0617842e887590556002426380951296251c50d8ab30cfe07d417f82610aba0c140b7910b23e60a24121810704be026c086879d063a300c3f288010ff605b46048fa50faa17b495783e70f02175419782b3042905be17f81f50cfe131c30f87030fda1fbc44587ff1286236c2f6831d062e1c3c272834d0e5e472c57390eb15d1041e2ae826105fe07d433f84c70e061e4c3c2879d0fc60c7c083837105121fb43f4888b0ffe250c7d2831706ea4abc0b783270f1a08542f681db07ce1dfa10ac60304290dc62ae825f01350c7e13082ff03ea19fc3818c03121e05bc04d4305898e189c219842d0c462b9c2868ae50af223a4574425f80ea112c2ba40958bc20aac004817103b20c7c2df83051f7a097c47c809484bf090c1229399134902564a2889510be312408387030b4e19f4223857707da210423984c703ea0874219880f012a108c03a802b111e2e147de85d1252a01443e1885504be12fa182c2ab03b21784004830513390c7e381831f0cfa07d413d8589157d0c7e2958a21145613bc2e38b86863715dc1f6867d088e1c0c3b380f911b62364604883f10b6476423b88310b4e07cc03a843101ae430a155c1d90e060aac4e589b3133a07d44a28423112e058c3f98805279249a44cf921713450aae00081710c3e07642a782ab0afe0c14510825713f2025c5928167231d0c162bf80011f7a161c4f342ab8e062b5c50d89f3098e15ec08781f529a61f2442d87ff09d60c7c28e834d06b61d44573416b8b6e05ac579855b098608be06f92de82e30764381817115ae19f41178b250afa1d9c4698879139600044fc854d05064f8a117c17115ae07642a78257139600044fc8ab902d215fc17f867d12b6257c3818407074a223c3e383710bd217ac0ca8109020a0fa41f281ef03e602449cd417183b2153c0b8822f136615ec00089f3060a2ba4a6987cb0f8e249c6048ab323de0aac50d43058a9e000caf3422f82e2076457089b30002043c11789f2847f53e48e54171898e076438185d10eb2111c1f685770cfa0c145ee908516f2275c4478895085e170c43c885f287231242d3915d00ea041c18d8977047e21cc3e286710b6a13e4ae2817086370764842889510be31240838305111e21e4a1c807507da15dc263915d17ba2de4223870313ae170c217851d0cfa17443ac854f11f208fc47287c517461d8c0b187590a9e1df43958bf70faa268c17f8171134a066c155921701c61564add425f90f250e42238759063508fe06b802b106e1e7c25f8099092e124c45483d304be1e0a0ecca6b14fa0764842888f10f208fa18dcaad092e05c413088a883b329ac2c78a7d03b221fc11fd439134207de00083fc83b3187c2f08a7d20ea19f42bb83ed088e24944948c09107e4764239949b047e035c21881f700ee2b4c0ec87d90fb61e3c3ce85a70132215c00088792b5627b20fbca7d07da19f441f949b088e15dc23980d703ee16fc2f09075124a24a42e8831b0d36125c5e68373152645e42d3c4c70aee0fb4624814d09cd07de2df867d14fa15dc1f68447124a24a44558bdd215e2e1443f887d047e10cc41f885b08e6526c62480d7029a1e3c02887d9114a07645e68e4d23ca18a20ecc1d915a607da2c7ca7d0b1e29ac54385e120ea15dc85785c70421163e54385c5150e29f45c38a6a8b13) (ReplayFast.packedGroup 6 0x62c1948e27019e00ec0b88321011e040c01687bb1c1622f45b581ee8277023c08186c7029607cc62c8073019e00ec0b88321031600b40728091287a48dc2df81c903da07dc71386f3056a48cc3eb84f30f5204ec3c98173084a142c6df41f78206023c0c5832103da48dc0a58c59019e00ec0b8802d041e1ea43d28793230e07dc9d884251cd2375c0b98dbf0a163fba107c08f18b208269628f651ccd07de0a580cf007605c4190818b011e040c01687bb0f26461c45e842503df07bc73441f383e6023c0818c9d02ba075404780e5079250f20f9c08f0206327436381f301ca0f14a1e41f38206023c0c586c7064a375c0a881d482e3023c08181f318b2033c0b841f38336040c047818b03b30374190936d03963f640a886c71bae0ca41928e27193a0b4c5c6417183360c840c58103011e09e462c817102e643440d58f65035e375c64e81932466142c36380b7095a10ea0b8c103011e062c19081f70b7e3164039803b03e6066c104813b03b2375a09dc103011e50540a6818b005a05440c9813b28161b1c0129237287a090430d81710a9239a43cd84e319b20fdc61984611752387a104c3a9193907de0cd81cc83e713cc190819b024248cc6eb41ef9b7e13cc7f741ed848208ec36388991c3d076e27d8e6683b306ac733408d834202320e8c6691fea3dc48b586130665064e45680671fb105c60a6802d085e07b20b7c24f06a105b627982da82d717340e8416984920d42078c1b501e105866dc8d85033e35ea086cf151bfa06ac6a741099de206ac6a241079ca603be07781a503423442077cd210356374206dd0db1e1900260048b1c817b16e44e7409981da40ca045c9df00ef00444ec405985de09ac1dd9563200256fa008c54f00b2004400081850712002c03b83971776305454480991afd01de2a78059002200040c28389001215ec00580770b3a13d435286a701160f045878e5080ef0244008c0090016004400a89dd0ade01dc02c80bd11a6036c76889e481b700544ee856f134a268483c83930a4a508c4de899f01b6437a05ec059134a2684004800b002200544ee856f098e17842a788791f4a249c15e8ad1132626f44cf922f01de4f6c2d0401180ee01644d289a10012131c2f09075001617444f18011133a02f46cc8161266627844cf81058e220e8c10740bd934a26844f289e305fe19ec3288d650e2217f44de91cf13c100464f188f911ea11840fa867f0022525203bc059134a268417f8009098e178483a800b0eb2153c03b899d27da26f47a68449002a15d44f18553017a18e44f240bd83ea17445c4823f1ace1cbc3ea407780b226944d082ff00161a2c00484c70bc241d42a78077211a45cc83980ef017a448c7fd40bda11a1004226854f2856267c05e918b0962309c61140bd93c21a7c05e40ef802a14942d040bd93c2278c88493f7113652ca03bc9a50a9e3d3400a89e3137a0bfc2e887592246267c5688819102e36ec8f4867b13c205844f24059817a016403b8c22817b016403b89e50016005404dc77913b901de02c89a10bc2002483a800b013600540e688e913c200544ee90790a9e248c4de8f4d00ee54ec2978721076e045c43e86d1139d026e02c89e3001636644d089e306b617848ac84f502c2267430886a7221207d4880944d20ee1abc73d40598016178402c8091002a026c054c59d09ea233430893a905a2509a04dc5e10016016404893ed002a00242bd80010a9e0e749e78209182a2f9c04c944f1b6617346ce87371b6102660008009021e41744f6894d14e5016600081cd0ec2002c1378487001215ec00085e120ea153c317801500b219ec3b388d310f202640fb89ed288a29ca04cc67b0af61d9c46e87cd021e064c0b38b7680b300045498a07160a059c02c4095a82a005405e9528812300040e64077898e1d644ee89a313c24b8ca9d40598a9e2f8c4f2945b0002220c03b8a06802303bc3c6826105fe131c2e8875905d20bac02c889300220fac1f388010ff6041c3f78fa50faa043405490d306ea0c7c12f816d0f3a1f9404d878080b30bac17480ef0cfe0f141ac92af020e20641f5938c8013002c2f0805900122ae404889cb164a00044fc875d039a1674891828f149e0ec457940919396016453e867b0a9e00042c091c9006e234a02cc05914fa002c048854f04ae2c944e58a210cf616048e48167047e234c30f88790d9656cc57940918a9e095c592867b0ec229f4005826f139600042c091c913f2234c0b388790d96121c579400b805e002c02cc55113f1002e0178ad70a9e002c55c8257164a5384469887902e2187c73c8b0d00b216dc57991f1164218841418b2280b315344e5402f80b215dc1f684c7001607642a7802f134a00048ae85fb2932215a017c0590aee0fb4223809503b209bc048887f10fa1e2c42d88dd005e538404c89e48123025413780590aee111c263827d02e20764455943902c60244082800127e223e447a89a3063603cc4f2920713c5041613783ed0cfa264c8ae8bf110ba281c04cc3910d2e44a2048c61f0bc2153c0cd816724fe038c1b191f10032442202cc4c7001602540ec8ab30ec209bc02c89b3000227cc0b3809129ae156c56684430a65024644180778f9e534a02cc57b1365002e0b881d900b2179c082885700162b5c4d9802f898e15ec8ae400b820a))))) (q (q (q (ReplayFast.packedGroup 6 0x10a435d825503363cb49c1815902d200fc8cf875513be272c2e884c50e020fb403b85990ad6279493a81b90fba05ec4d28ed100821d5c46d88d91812216c8ec890709ce26841898196808336f46b48cdb0b76384c1d083a3245a25045ce403f8b9e00640ae8067039600044e784290d760cf4210819b1e5a05640b480150e5216fc5de84410332278402085d308e200fc74192868083273c9c185990ad61f740bd84a8807f3d6c86a814d0082277c4d9869d0e2e100c61f8f5f1eb2189425a878520e242843db84c50e0200fc13b87b318862b3c17e8110807f01044d984031eb212d44ef86250f0a35b434e867d07c6111401f88e30f521df406382130fae0a7c41e8476818f26cc4ef867d05720aec0ea90ab13b20d5c4d84067802a006407281c901ba1aec5e486332502019c95c89f9018e27ca033c1e501ca03742e78067058a1aec3a181c90032198439f813d0e5218cc0cc92810c3e2f240668159002a08440ba93910b7216640f48b3282eb344c7ad8053029216fc7ad92b9008e05d45868a4f2142100c1738ed2842307942e980e501ba173c03382c50d76187c5e481c902d2005400c8a4d137a2bdc5668aff0d3e1c5c33e83ab048a4e4457d87590716059c223887f0422229c44f82b90c0d09162cc823b1609079607280dd00ce0b1435d874303920064330873f027a18cc9408a03160229649c78b2e80cf173c07286bb03920064319928101ba0384033815d03ca4c8a11dcaf317be2b320f4cadb0c0a2c320f2c6610d7618cc0f285450e861cfc09e8bc911920ce480090692ac607a42af8f6883d30e3c1c9849f019e27ea0b7c68d055905a60b4856d09ba2c940b480150462272a0b4c7ad047615042a1856d09ba00540e48429094a1aec1f7840d02de05a419e817303d108ee3d6823b0a86502a11dc0150ada137400c82450f5a147435d861f04be164c11d425faa66279212dc6bb0d661a343674245802a1d542b684dd048a4f542524245a8c2173a059c543281602cc12282498b9a150c00c86bb10f610a42b380dd229a4e42122c0190d761d0439e837d0a86072c06e85cd24221aec319801926aa187c43d801528c21d5426e851d0ac62f44261821d047608c62ca859315ad08760aa8acd15e62de457f40b384b608741248543089e09148a7801917ae150423d868d21de10742e684dd002a56149ea86bb10f62324ab1946126961cf42b1824708d21bb41a38ad715d20f0c2c980b30462055451d42498b9a48fc124421d8b9a13742a08543043a150ca0585431fe6006431e801525724d2c12d85cd09ba21ec2b3958508d218ac5ed8ad715d2164c1e38f4484b7096c2e684dd0739096e2e685410a86006423d86bb0e821cf41be8ff30493218c86842458d4e4ca45ec842884874e44000847084772ba45928b33132e2d3210ec4550d7508661e083bf0d5a52241a391d1042b0b4c5c741538e3e41e405b910d09ba1c1c344875d02a61a942cf8f8d08ae3e0c2ec84130aaa11ac1388392842346cc975420f8e6e2a42104c1cb02be173a0ffc1b70399032606486a5086907de0fb80d126e907de69b80d518a507ce26a83e083df1b6c9a04099834202620f6c7270a8d074e3af81d281830864060407b9f0601ea0a7c14f0545012e0258c5883b70c341d941d9887a17ba0eac759202d070e4c88502827f1d8409f41bb80222802093d101024d05ce18c86db0dc610dc3a540b390a202ca0b8c4370b9d049e53d8a90817f02fc13c4103809639240d18d56819f033c7048e4b033e3c52067c1c31c8606b46e7404b8096033c00084630ec21d7c2fd40cf80962efc00084628097000405d804a81673a8c4288e0f06523bba047c71f016e1d32025c00121a203740258193019e023c0599236819f35e40c58c828167072c0af8173085e07342df8fd90d8e06841a98098811f012c06e808f193a06fc59581cb1fb207340af86c70b7e05cc39b80cf0316320c0598ce127562dd458d40b381ba023c64e804b019e062c5b49259037e3f64363936d0165033e06e808f193a06fc0e581431656012c6bc80ed019e048c0d08dca819f09e406e808f193a2cac6bc8b95037e3f6436381cb02be05cc39b81cd0b7e4db43e08877163636fc059c0b324960a34922408f811e05741e386c6811f03740ea404b81ba012c0ea407389c657a2025c091028605446eb8d83192201cc0748103024e1f0443b815f02e6057436382790096023c067410382be05cc0a881db1bad023e0358241046e08f41228e311c4e387c73485f3011d012e2df804b0545033e0a181511bae360c648807301d2057c0b9802b174a10bc72e40b3879650f2047c29522fa513495e839480e7040c047818b064205c403980dd019e327405981730376375c0748325065a1b1c713815d250a266c2df842106d243443949032837701cc0c9c0dd0376578a059c0dd02be02cc0ff8dd68167033c64e80b3064a1b1a067c1bf03b102ce06e80b280e705c4081808f031631640f980730276375c0678208827706f40c940cf828a062c081808f00e60c8462c80cf007605c43d487bb117a04ec0ed81728277040c047818b005a48dc05980e5151e50f43a381ed29f639a2059c0011fb101ce000818b011e040c36381f302762cac6eb8c5900e6033c0b883210396057c0b981ef0f5202cc15883c283df) (ReplayFast.packedGroup 6 0x79c92581e483cf2db40ee81e5879632ba0eec2cb0d1a12f20e0c19d034a32120d9c3cb18e504fe2718c7b26420fdc09f8c7c8307318c2718cb526420fdc09f8cb6828f10bc39b8098827f0f3c9c440ef8b7e32141068cbe81d332e466b842b029d02fe39b8cb4814b12642498d5a80cf00048d2818520f616ca002c0bf1fe6001400081cb01ba50549b68399039a0204a05887b0d762324add88f30d12192c09791651f76525c2ce859901d203bc0528067078246949208afb02ce3224ae78acc80cf1c2c34488c90002051c83d8b7f0b664fe4981915f071e0f647d786e30a2204fc0334147830a2c3c6a28ef1034a38da052c70b00b6400c20c953f004e40d4052839107822c3c19a8d4509323bc2077c70b000227d402d9003083254fc0139035048e02948af839107821fac4f540e98002504c2cc856d2b7603a4077835b14b606cc59e40ef947206cc54240e996060d6c53940bf9fe6001400081cb01ba50549b683990102502c5f980e901de02fca4b889d079602c4162812f266630c40ad8ec11d22083a058c0b10eee284c52d40b194ba02c458240bf8002502c04081cb282a4db41cc80051fe603a446486bb10f64bf41e580bf073a558c9f286a326be196c06340ef81ba0f1c0a380ef079634e20a3c3cb1a6d03be06e8bcf079633ea074c0dd01d233f46a18d3518a2062c1cb8d1d06f60f246a240e980022fcc0748cbf034a06bc6448cb3179e32c2074c87b00022fcc06680e925fa03bc0a38da708da031a0a3c6c70322213475a8bcf07923bba077cf030322368a074c001039a16fca4b80ef01d23c140d281af1c763bac5e78ede81df457c75b81af1d562f3c75440e9807620a4074839d1dc23674772842f029a12645e68235014630c474540e991921aec13e94a72ac64f94351935f079203a40d28499097638e45e78ee881d336a4778818b179e3902059c655167d027e07781ad035e069c68440778e4e49341a240399a4e06ac6eb40059fe602cc03b800103960374066941526da0e64040940b007200040e687510e5216fc0e88147013e013c0c180051a863b946f78d9d09f603a40d581c0800b013c120823d046e34dc7628d951bd632947378e87000a07749ac8ebc83073b041208ee0828f051c97a8ee0813f00040e681d111aa32543a8813d030610bc213809f1e56354c79081ab1fde079a0e8c1cd003248ca0c1c7290b7e23542d7937f2142127c0e8905709f635dc2718dfe827b3b041e58ee0817f060c7614039810202cc000940b282a073403b80bf027a0e749998038827b173c3b5812f027907566cd83cb02f104f60008038817f00040e68081281602fc09e81d505261dac878824283ab00040e5839d028242e49c841418032073209ec001039a006400081cd017e165c2cc80810ada01dc0e58141027a07544f789f313f21b544f641d5800204f41ce81d5150216e485c8a7283ab42e4084906303aa23645869223154107562dc8a9d15e60d3c090810f1ae904f65498b3303aa281a05fc1e501670004a0a936d07320734040940b292e3fcc059884d11ce0f2c0c140959e6a36d40c88cce80ef0004040872100ee1c1c3a69497257901de7f9800103960374a0a936d07320204a058095017e04f4a4b85a500021d440e6936d282a00643198fdd0fba107497b81e900ee127c56d8a27012e32c41e58ca4827b00040e6940b0396505404a80bf01ba079428e8539242204f40f8841702d21aec43d8bc90c3e158c261821c83d317d40de413d80021c8409e87410d7507960008100817f00042b840958e420004a0a936d07320734040940b017e0794a4b874d0e1202542d241e58002073486882490b9d02fe390800103ca02fc7fc830707e20e743af83db0ace1594331845d0db2135c28c802910c20d1a0f2c001292e4e4c25340818002502c0e6936d01020daa0f1cb0f0a4e27c205fc397017d06f60008185072e166415f4183994a06446ca4081810200fa034c1852282020c90c4031909200c415381e50d7500c6018826f071a1b6c8fb826f030601a40de84f7006200041c686e30db6212407081e3038e121461141e384de00c41c683070dc615a4153822d0a0d060e1378031071a0c3c183929700d2060ca958450830700c40c1924107e216920c1c84901c2072c0af81018b9e0732018c76104de2124ac280690372073407081cb02be456428b932b282a4db459583810a0a01f40808031068e018497b86e10e4a060c890802504da12b49c885cf0d7644dc30f905727c6078a018d38b0ec207a4351803083d3114c2e741019092561403481b922460f0a034c84901c209bc3b09305247a46649e080f100fa56148b186ed061e0cdc22880290306000483d8c23002a14cc35186ed0dc649ec03493730202107489d81f88307060c89081cc83cb094c15741d5956241741a781211ae9065e7728def0356350a0bac18f1dc904f60c2920d08c904d609a8a06822331043a6410995b616e456640c7abce2ba2056c00b15c501de346933309b1019e1e583c9008304246f8403f803200fc02080e501ba4532020c6a502ba10a40e58f2d20b6096a01fc15d00ce072c00089bd0b9e057403381cb000210a47969383007e02b48a0856b13b200644e78169002a1694474837313c21a6c740403f8b9e00640ae8067039600044e780151366)) (q (ReplayFast.packedGroup 6 0x2c1202ec05d053901be35d84390c1e0934938810b004e182a02ec62d00b9017e519862f1589013602681c700be05ec03788d70b3242442e7866b0a6e02041c9406f809a017c0dc81c7253e4ef40bd816300323f7419880c718461ddc55785950d0206245628b030d7e3be42228a33212a0ddc52d405f80de133c7fc856b0126173402f851280df013400c81b522260004611404d8032013426780f10ad6198c335815103c1013605084cf009a49ac1e183230bbe1ab47fb822f26da042a026c0a1077e0e0c9de84cf0ebe16fc07d941500de0134049cff90b9a2082026cc23018e0f0c999923526da50541b2952b09e64cac8cd800500ca050c0af8c950b5e56c4289873102164c8488b8027009a05dc9b7812d19a22a44557886908ce3a6c049951480df01bc1bd9112814302840778107212219ac33193d5099e50549b686b902230d4439841078b322fca077cfdd0142133c07d912f17e5028626780ef014203ec89783a9155e1ddc55840fb81ba450469e40a181de03ec24884cf074a0ea41d58a95148a107c0bf80a10d4e09d4a0a936d06a2402c39895b1045503ee1d48fdd153903be07785cd282a4db441091a901f64504a01804081f71734a0a936d099e56c48d488212656074c352868d02b6047408540ef899e42447c393d526da5054398853706a221ea076c2d7020e0bcc69440eb8342069468a40e99a9a06746fd4029844200a206fc6d90e1644bc04540d395822c7454583a5017f05942cd40b588b2411c20a80df1f2e12b49508512811b1de44f2400b873e023405a800b242e034c0ae944f036e02fa069d21706be034c8a080a1007e03941b040d382ba1ab410f940b1fb2037481240bf86d641dca3b400b933e02d404689a1073e05741d58993039219344ec80bf20f61b3c4ce800b06ce1c841af87070676187c32190e713bd002e1b591850c22094400584ec817f072405f40b5816a193c4cf40b5811a39644c981c902ba02d405fcc2306ce150401f40b58d4e1a2404c8707230a41dc35a40998d12102c3b7408d811e02342f1408f933e0e9c4d1408d82ba0e7c98688a1125d020623d93e480fb1474027407982ba0202035d3bd00d501b626288cf0806147c422406b88ae1d7c2cb869125e644848398bd309164f5403e80ff07ea03ec1fd937d04e629fa027c03f0ea1012e02587370e663302025ccbb0e6a33c201ec04b0036054463b815d02a231d401e8c6f009e2f3c0b6404f82ba054463a803d18de073402589a102be32040278391037a083a027c37902d9012e025815d02a231d40ab8c5d007a31bc032806b062a31dc638829505f24dbc1bc839d1862077c353868905c206dc8a0848f2775012e0a881a718e500f601e815118ee057c01e804b038e332c664808d199d012e02581cc809b0b1c44082c1255605ba025c03d024e058c0a8815d02ae057c2df89931d1231dc0b1858d1992051c667403d824e05440ae815702be050c035806d01d6023c2df81c7026200f462e8c8118ea31fc642842f0e6e012c625807901a6126405a88890f5211844158871027e14d2025c1dd02d900f60af815d02a203ac04785bf009604c40e3806b024e055c0a1804d16ce31a4677802d009e13cc27f8cdf017e00f428484a3069100f66728cbb007a315c8da809909321ea416f91870642327c7f78cf0817f071c0ae815f0cc619943b581770ea22fca027c163117a1ef43e087ab103e02640ee804f0cca0a6c3b592428133339462b91b509322fe2027cb67069212442de404d81da057c0ae815101d6023c2df804b0262071c036812702ae01346318b5f197232fc21784fb0132303c09284e30f7a02fc41b88350306118423e84791ef61424628404d81da057c0ae815101d6023c2df8131024e055c0a1804d19d231b4217873701de13cc27e8ce3009e14d4436886f0f6e1ec47468123022a33541948c97126e0b1c650404f89c6336c7fa931122e50136076815f02ba023c2df8127038e264c0ab814300da13ec09287bf0f82204443b81c118ce03a439b814f009a013c2198b73021e33ac8b983d506ba17c4088828a8383049c07684fb024a1f0443b808f0b7e10bc0a7413198e632ac6518ca9028e32ba047c151011e04c463f416d878e31e2098c151011e0704093815f00ca32142e182db014e04c2047c1c1024e05440ae815f02da023a0e0c15f19ca07340af8cef0b8e06ce00089dc834f05740a883cb18e905b62e5816c81d7069c093815102ba055c0af806d0796318c65d8c7501d610bc2e58cbf09f6303c09287bd106e20d449a8461030505b60b68528834f05741e58cb8811f339465c8737039a33a42e28113168a1be4047404b8096071c0d381b3038227742e28cf28383000402541b38096071c0b181b302263fe40fd84dd026106ce2e481a78096071c0ab815f19da31a40c689dd0b8233ba025c12702ae057c0d38127132606cc67381270096172c4ff404b8366339c0ab8163009631ac075802d02a2320c0ae8cbd024e050c2df8cf301a610bc01e849909f6026416f8355228d06ce0af85cf024e17244ff41a799da31a40c68992824f05440e0819b02a20574035812718ea312c64281a718f207740d941e5885e4dfc2dc8bcc824f06840cf81e4823b1ac43438751023a049a0eecbeb03ba492a0f2c19b02ba01ac65f8c5b19aa) (q (ReplayFast.packedGroup 6 0xf14885400382e62cdc05080f300062c5203ec61f00f905ce3bc80f2819709d406540818142066c00485b718a900260048080826b002409a40c78012031a0b8c009152505be004817c82db0024180415b8012308a006c0090019054e00490a2829f0024a0741478012482209fc009179d04de004905c826700242c2413180122e8a096c0092a0504a60048b24824f0024503412580122792091c009156104760048a5c82330024599411780122b1a08ac0091609041e0048ae8820b002451a40f580122442079c009167d03be004839c81bf00241cd40d980122a5a069c009144902f6004870c816f00241cb40b3816638140a28db08167052411140b1817a26f2057c0090b4902b6982897e815700245f940a9801202c2050c0090165024e1179047082a0ada046c009012501fe002853b257d01b626886d90a2649c445b40678e4e0cfc28a405f82e600d201bc0090002023201ac0090ad1005e00481d713fd00467318dc9031633ba004c0a90012273c0338034801300244ee827f0022002400b808f023202b200bc0170d4e22440454011802e276401a801106da01b2008c9a50012277400884dd04fd00464d0800913ba16a4008803700be01fc1bf899d03fe4cac050899f2386061a050c009039a00dc353812905c22d5c6188db680ff017c3b489a1001227742d48011295601fc1c78275006e00248e188c880ff00dc004875d0dc60c1c9b980ab01ea080c6db405f8012017c4ee4011802e276401a8011001200dc4ce899f05ca097447489e100da268405789a3076e0732036d079006e0e4a008c03700da267400489dd0b52005c00889e300fe26942fd83bb13461c6c86988171036219c3c588af13660afc2b689cb28e63eac4de840124ca3ea203fc00907720732036c06d001227742b7807f0ada005c15f80a080ff005c12b406d899200244ee85a9006e155c441908b00da267445889a480db00244ee85a90992155c44187d300da267c43f87f7006e267403f83b7134612844f088e904fd01b61dc83b5132606c44d14037801207340008009039a006c01b9207016d00dea118009133e193c0368017040200dc05583bd01a500de05b8721006d034e4d1834f1de102de0548034815b005c045406d80fe004400089e300cf1c7c01bc0170116002408c822c802f002400b81b300fd005e054807f00ce26f44e59557136602b400b89a30cce41e447489e10e3201b44e784cf0e3e02dc01b851480db4cfc0364017815202b44d2875b00ce555c4d989cb0b0626f425980090022278c83c88e902320e4c4f089df0d3a19f400b821a815b02a403f80ad13460d2c01a40ad8152272c056899d240e03cc4f140ad815201fc3448799133e097417280a91396268407980af13c623a44f040a9800201fa052c4b720963a82033c009039a006c033807f80120732033c00100ce267c00489dd0d1209fc4e5815311d227841528705134a1d6c17f8ad10c2e273a033c0090002277422b91e1283a0e4c02fd07904fd012685580a51aba127479c4037a0f21a24383871f016e089c03f8748806b00241a140119b32002601a80370092153c0088009011615ec00080d31401012602480350a9e00dc008800901162a2c000862f1402059ca6987c7015221e4a1c80ac8093012401a854f006e022a024d397006a00dc00084dd0b9a013c30f80ad037600d401b8167001250e443f888318121f3c84294d3151500d602f8049006a00dc58a80a900ce2762060c6a7058500d69cb804900be00dc58a8067006e017c0248035282a4db49cb83ff162a082c4d089d3133226ac0fa83ed1d0a00641f9406796722a1456f8fbd145101269998c1500be2c5401a862f13b201240878a84809306142fd804880bf1a242cc955500b321ec0b88f2c802f099400b4035806e1d74033955707ae166446b82bf072600d488980010036017c333869701be058c4d989df05fe55544de867d0ba2110c3358bd90a4201644cf86a120dd019e00089d880bf00044d240379f76459401b80c1000203bc082810f00ce0db41c880d922ca16642ce8ae7167a281461b805e81b345942ce85cd01b1041605c8b2281df02e454840c193c602e631e80998b9a013a033c70b22ca166460a859d1f761a3c0008067021e17ec04c80498782078c6c04037809249448b28c150b32167438593110172026401b8b15150a2af44ec83af14a500de01b80010036272c4d289e1133e131c2e98104806f15b40c285fb078203044e58ad714fa00dc5908ab9149e111c3e3852705fe0654727846f2799030606089a10b4629a2060c35b018226944d994651325030608780791af902e63949165182a16642ce870b1f761a3c12b8391142228a44ce80b906b6019c087810713cd01263949165182a3eec2cc859d0ada1c2c347827d0726095c98880b90b66030454689a100922a1453592170eb2111c1818a38818309f42d980f30e520d6c060875901dd03062698adf13b2485c0878a5324721fc4a9040b9a2ca4c442cc8fbb0726095c079856d0d1e00044d189e1022e1c444e7852304b2415431f85dd018202e2077c27d0b6603bc4d989a313c2264c3429217133e0b9412e83ab0266209c1e640ef821e03bc4f9810782ce513c6be40ef812e111c60c816713de280c181832a81431dec1674093a7c62c92040ca07026e) (ReplayFast.packedGroup 6 0x4ccc183826f071e03dc29e8b7e80df4ccc8a5811c80d31a343b09333019101869c5815280533f6c208802880672c340268b188027041c0e68033020e0f04009806100d200dc0518033265601e40839459030a264405b9415000a05440379585017a126a037c095002e01dc0528f8500dd029636c86ed0dc2133c1ee9489077d01de03b80a5035635dc0c88c76814b33fc0c88c5280ef3cbc6668f251b66355c8bd8e0680c300dc0518033073e041c0099459030a058c00b856d0abe165c030940b0bbe02dc9b6941502a20c8c0888417093e2b6c55d8ef900ee0bbc50f40779df202fc1778a0c80c3018401b80a3016e041c0098185000a054424f851307a245040198561265626440609333058a003458640618026041c0c280330abe00dc051807928b25054002815100c20c8c037c731082d0186a2c88b901fa0182019c013265600dc03c810728b2061405b81cd282a00142df80a300ca050c0a8806f08ae01acac283f70922005c8ad80d3161e0294356803300ee08944c140d39e2a3c447878dfd19863c3427d80db025101be0838037002602dc0028151002e4504005c00b0219004e08380170026034c05b806f281605440688d1f0342343a068c1a50356373a037c0b701a600dc03c8107002e01bc01d81a5035638d47158dcf048203447d98d7f005a052c72284990b8e2f34217816d1c8d01be05b80d30026040401b8079020e005c6a18d371a3e09040d08d0f1f66054467f802d0296062c3a78d5318a6227435d85c701c210a47e1816b1aa2355403787370b160792069c171002600dc0838017016e35640ce8e09019f054400240138026040408380dd006e01e400b80b726da049c595817503ba500c1e083cb01a5004e080810701ba05ac01b8079002e19843a884630c6610a4324815102ae029c05b80cf0b1a11d410a85c525ee004a0b8c0b71c95040601b80a3020e04020b7c169007105b60518036824f00dc0838017016e00140a880ce80f701ec3a440f78d1a43c4093840505ea03da0a9c001133d051e6f68e33033a3502034c1b700d1010e1ef804c802f010c00b412d88b607ca094c0d70971045e5db81248207102409240ff8ae63892035c59700d6060207cc5390e3e01fc03c939281ef03dc07f86dd0682146c95640f3862a34aa017cb0d164e00bc59640df94f62682005c00b00ae005c1d283ab0752037c99980f3022e02b409140f3802e0eac06f933307520e943bc8abf015a2a9a06fca550ef2047202bc00b00860e941d583a900ae027404c80f301be0472079c77714b6037e99980ad81de4e2a04ccaaf0eee048a02bc00b00860eac1d28169002a015c0b18099000e02b408e899f149228e414b8a4e815b4ccc9f380ef271602b401b8ab3142e29a42578ac081330ea447889a302462a6499986a701d63db43e788df1da22244554405780ae029409488f080af015c07c81e280af001c1d283ab0752015c0b49333242e037c075803714d22b0411f81030c3e026202bc117023a485c091400b80ae053c0798001006e0064005405781e6015c083812984ea4ccc096405781e604a402b80f9860e051a079c12102c600040a780f901e6277207cc015000604944d980f91395015e02b87792675053e000815a8253053c3bc8a55074e2a9a090c17b020d04662dc8118820f000401b40878326021a07acc55022903665ae831120b5035611881070b2204a205ec0ff2241028e0af8004802700dc00983be80af054c08b40558056015488c8e9b01aa028c140853f01ea1fe202ac0d91429012e0cd81d30d0e1a3433c8fdd17a2066c04181630ebe309499587dd26da5054176929f02be00f42e7856d0abe06543e788df0096009c10280ef08ce015c0b8404b8336015420d9489009618cc027404b817a103c306804b1662048455740d3a7164ccc04e86a72a52031c35c86870d76034c0508287020b03ac08240d3813a031c30f856d000212540ec808d02da3aec0b283a507da3be4516409da162045a006c68b0d0e16fc006941507fe4db47f6923500f20014032815102be137c05786bb01a6127c836809d0c1e3fbc3908319250205bc10c834481a72b6c0be80eb01a505f67df9261012e138c66240338066089420d4061877e0b4c0309489083504ce07280dd1139049e119833d21e102ae02684cf1fba074c7c1872701061a1c05e81c2808702ac0938133002a010c027861f0c7a05b2021c01513e61a0400c89fb05c605a428e85430a8227e423d84810dfa010c26280eb13d6236c46c825d0fde216c14284e703d60fb445d8a0082671aec31e861f002a05b2053c0dd014d044e2c985811629001e390800681d71de40758a2b003200545138a1b1442010c46c885b0226013c28e919d07c60fb411c41138c3e18f496740eb8eee28ca01ccfc501d600e205ac49526aa0f4201bc12502b61de44ee89a5006e006439080b5139d03ce3bc8124806f049404d8125000e277c4d08169134a3b444698fa511b21ffc46d87ef000e00544d6936701e6267c999899c8017002c00080370226071c0e4815b085207bc0a3400b800200dc0ae883302260724005813308e2056c214844f07de04b20b9c03f02b504ce0ad8169007e17347a240d9812e0362065c0cb229e0e3a05ac9a3139604949d081690265024e04980b481e707d413092af1a66)))) (q (q (ReplayFast.packedGroup 6 0x15ac67a850f0316312a00ec013002e002400881a1034a513c01a801d01de064c0319403031d000e00c8002803b004c9b6944f006a03bc68792971a863ecc067820319fe03cc4d04003802e0d8c0b380028023007c067801d039a004428e815b002a04c200ec1cd0056007c0a881cb282a00b4008851d07e200cc9728023003a0bec077866b17b100ce1f88043099e013407788d100ce203401a402d806e007c7d9802b282a05449b683990276502c0ea402b803e064c015801f02a23ecc0048017005a068c7e78cf8805b00ac00f8fb302a23f3c736402b806e007c0a8940b1192534405f401f805a005c01581cd003e00bc70d401f805a00ac00b801f008100b600b80090056027c0208463005a062c05d8160805b32140cf8cd480575054008851d0012073400b802b005a00cc0b9815b01d223543a88015017218cc2ee9281137a014c0ce83cb1ada350407292b912624d8c0234033839a005c01c802f82d2056a016c02b26da5054004809f002e00bc17b80e111820e647ec802d01d2063401c850f0076382424180330796051a01dc50f01c206746ac848307963504019c2cd05325132017c02b0012005c0c5802d02ae0012016cd07033a35ea015d36d013e118c05d82ed03ba0754008851d039a173c00fc0110a3a0734176815b272602f40374011803e4db4a0a809f039a005c00885cd06c214e41a880dd0d761cf43a0851902dd0046004809f005a00ac0178fb3002100ae7b08009013e00b46778075003e07342df85cf02e61d4400a80b9042e4ae47a8401f8056007c7b0402f8012027c00b802d1c3200440ce80bb1ae100aea0a8009039a005c00f802a805b4db4a0a80170732118c0a882d48057056c0b381650142027497980a7006a031c7a8923522cd007e00481cd002e17340ad816700b2159c0504009839a50549b68009005e007c73185cd087e399c72f8c9308da031c02c86f4803f007c017808c803f014428e802f0012505404f81cd002e00ec01e802d0056361427084e31cce395c0ad80a7003e02bc0ae82ed15121a2c0978094805700f401d8051005a148c28e802f001200ac9b68fb3023600cc6ec80e7174a0c848d4801e80a300240a681491b0a3ecc6ec403d801250540e680cd0396055c6c284e109c6399c72b80a71cbe02bc06b847f192500ee004842f1cbd00b60178009005a00cc6c2815b021e2a42019c009002e055c7d980bb2816051c120803a805b00240158033282a07340288855005a30546c2403b82b23902016c5bf09c2138c7338e57014e397c2608461015d00ae016802b1b0a230464940338076021c694402f8012027c0e68e5f02d2005473385cd0172013c01f8e631c8200bca0586af02ae073c6c28c93257201cc72b402f879638ca004c03d001250540e6801700da074402083c3003200bc05383db25e600640b48fdd023e00e405884170b9a4ccc027803f246a187c9c9856b0cc604bc0ab80330103046408a40339fba4bcc2df80eb021208ec04b85b91216323c62f84e3006500be00b8363272200bc35690fb015e00e2036c03d0012073400b806d02a248cca05804d00ff2274040406da6da00248d4803d002e500c05b403da6da505404f81cd002e03740c981cb02be01b4042803d014e01fc040851301261a9454484a302160b243438508814f4bcc1b74085839a01b406e81cb02be0bb40c99393014e02f403f403d8012027c0e6806d002e0214026803d010102169b68009013e118c17681cd00da01fc979815b018e026400b83a9191a0efc0ee803509d204141e58097191101fe00b8135000616d43bb8b3100df0054057406d839a0374104400980120544a0581cd002e064c067815b113a0064058403d951202ba017c113026900261909415039a005c009806300da00d4017800925e60f6c93183f7083600f4a63803901aa02c201ec01300da00d49318c150e5209f42e684ad0162001403c93930ad6143c01e81ab00de33da01ecd091ba63754125803c801300bc009801700c601b401a8721282a0734004807f007217342ee8ddb01f205ca03fc169039901be0a285bf0b9a348c692842f09f6484a017c01700c601b4042802e80db03bc0688d1e805f1c940098017006a002422c86a906c6140400180a300f216d495a802e8013018c0e680170012038c9c8806f0b9a01fc03c806d03d902160099415039a0f6c1f880ef006a498c042841717790216354930e80c7004c1839217013e037491880c3010a0e3403180ee817b49ac07d40b7aa72347204fc7610025010604f80ec806b053c05e803506ca500c05b826f008203740344041802e010405fc0f104c6468a020c041035e06b468640bd82b6000401a9333078502de0ad8001002e00d43b0940306ca00140ab81511bf602f46a680b71dc902f623181792666309205bc19d0352390409f8ef0814b005c04080a91ab102560508167015234a2037c00502a2044c01c403582b600d403783b5029e005c0548d1b00ef00140a88157014a33fc6838cf5027e068467b403584de14f401a826f0ec214cc24380af00b101be037815b04de0c1c1c7814f006a01dc02b82b1002e02a418380cb012a1c9c0958d01014b483c3bb8136812b005c07a80a9060e032ca27941526da028c3ee8d450272357c1a0930720861cdc6ad8b4f08062cc203bc14f0ec2) (ReplayFast.packedGroup 5 0x6404d401b81de268437f899d0136056c017810311b2006c3ff89df000e22eca7689a2803723643ff88db0fde00dc9e481f500c250ba005c037006a273c34689a10dfe1d5c00589a3060e011439083b713b230ec87a89e1003611ec35d861f085242e44de83ad02d203fa00dc5f90115002e01b80352666267c4e7868d1342002c87a89e0801700dc148939f137a132415289d880130024009801d060e0b7402f80090026007418380f1061e006c00b800b001a489a00dc0130012007418383850dc64c1499580e5036e05ec0e3801b049e4dbc0fc8071054200d200dc1c700360004009930501ca037c504808f0d4e036417882e1038a11c200ec013260a4cac072915123325304367855926de00040da80df0682023a008c00d0309002600981b9002e039459583570bbe065c004803528064e2c2ac40098372073400690352776004ca05815f1322505407285df002222042ac804f00320054353909b101a00242ee845e802306e40e6800d2776502c0af80e516560d5c007c2ef009e4bfc97b83c2801b007400f85cd009e191c00c800f0c66107401f93930c92122407d80030fba344c2cb95850ac24cac00b80b9257204b439481990c3e1d7c2df801303b602240bb800d0612004424f81f701662c3482b813d004214fc9bf805b04820172006c0130006561400b85cd001a0dec02b8049268e008611d8080801b004c00187dd2656005c98294a707860084255849f161a00340589056803b003c00e81212282005c009944f006a056c07a80ef019e002c03b80a9076a500c76f84991dc9007e00f812100b2159a00fc00f00064504a0a93d500b2173c848815f2456028c2a5816902aa26f2008c37906f607f2007c0110242003a008c011003b053c00140118026003c0bd883325ae531c0df86d90dc2173403d400f803e01ac0019585002e007400780c70156012c04b8104801f007400f800303a61a1c9b68fdd05da4a7c0af8083184a064c5e8806b2b0a505400b80190ea2012c31986b126aa02d40128027040a03bc9c58029001e00442469119050203aa00fc75f1512074c7ee81330d0e4db40ad82ed06c21d4430f830b0249007634681d280234db419180dd06c250549b6804d002e01ac91a86ad01e2048c158929f05da050c3a883d126f63fbc45181d3009618cc33286b126aa0b64013919b040a0154246400fa666026409180eb001e05a400a8a991346000c0b18f6d0f9e237c90d8a9e801f048c3bc8aa6801314b435880c0800b3b9476d81ad1bdd000e00b8009002206840d281cd0026007400c800307e23054077800f0162028c067800500f201949c980690aca)) (q (ReplayFast.packedGroup 3 0x13a001c0010006006400883b5184a00040078559113a0dec00680a480230064000800f015a003400b8c250ab2227403f80a900ae358a007c0010122007404880110002002c9e0936d282a003401893cf018a0d44067800e8023004401a8012803b00d4005401b8002000a008c001039a0044000800300160dec3ee807926890066000800a802300040a0400b8022000a003c1251342002c00b801b0136056c0178019002a040c4e788d9101247f44d18007022d006e01b80350016005c4d086ff0136006400a8169139e26cc340876711b2216c40491fd1346001c4e589df07da2d8403e919c801700dc00d80350016) (q (ReplayFast.packedGroup 2 0x54a05815f0017003409840058036024400280152b0a2f24000936d119201e400980a306320e1c077868d055200345bf8206800b000400b8003003603c40098035000603bc1b294030009000e00081cd001a003c077801b00024eec9b680030e42002c183938b014601e4067834704522ef439083470c1e) (ReplayFast.packedGroup 1 0xe006c00081b9039a0014001952b2a52028c00540058026006c000837b001100060488013000200d4002801b01de0022000c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33519 : (runProg 6 (evenMask 217) (s33519,get4 s33519 0) p33519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6643 := (m.poolC false [34, 46] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h30 h32 h63 h64 h78 h80 h90 h96 h104 h106 h111 h120 h127
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z903,(R (R Z5046 u63 63) u127 127),Z903,Z903⟩,⟨Z1765,(R Z6496 u30 30),Z1765,Z1765⟩,⟨Z2618,(R Z7250 u30 30),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1088,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1088,Z1088⟩,⟨Z1969,Z6759,Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R (R Z7528 u30 30) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,Z4092,Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6892,Z2210,Z2210⟩,⟨(R u57 Z2954 57),(R Z7718 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4704,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,Z6106,Z1485,Z1485⟩,⟨Z2358,Z7059,Z2358,Z2358⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R (R (R Z5156 u63 63) u106 106) u127 127),Z956,Z956⟩,⟨Z1818,(R Z6554 u30 30),Z1818,Z1818⟩,⟨Z2668,(R Z7317 u111 111),Z2668,Z2668⟩⟩,⟨⟨Z264,Z3791,Z264,Z264⟩,⟨Z1120,(R (R Z5480 u63 63) u127 127),Z1120,Z1120⟩,⟨Z2003,(R Z6815 u111 111),Z2003,Z2003⟩,⟨(R u53 Z2822 53),(R Z7599 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z512,(R (R Z4273 u90 90) u106 106),Z512,Z512⟩,⟨Z1341,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1341,Z1341⟩,⟨Z2244,Z6923,Z2244,Z2244⟩,⟨(R u121 Z3029 121),(R (R Z7748 u30 30) u104 104),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z718,(R (R (R (R Z4798 u63 63) u78 78) u90 90) u127 127),Z718,Z718⟩,⟨(R u32 Z1554 32),(R Z6194 u30 30),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7120,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z5219,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1865 u104 104),(R Z6654 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2705 120),(R Z7350 u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z327,Z3854,Z327,Z327⟩,⟨Z1156,(R (R Z5576 u63 63) u127 127),Z1156,Z1156⟩,⟨(R Z2056 u56 56),Z6837,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2917 57),(R Z7647 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z544,(R Z4476 u106 106),Z544,Z544⟩,⟨Z1388,(R (R Z5842 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2285,(R Z6979 u111 111),Z2285,Z2285⟩,⟨Z3092,(R Z7788 u111 111),Z3092,Z3092⟩⟩,⟨⟨Z742,(R (R Z4860 u78 78) u106 106),Z742,Z742⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6282 u111 111),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u64 Z2457 64),(R Z7155 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3715,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z5319 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z7388,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z3881,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1181,(R (R Z5692 u63 63) u127 127),Z1181,Z1181⟩,⟨Z2149,Z6865,Z2149,Z2149⟩,⟨(R u121 Z2937 121),(R Z7692 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4588 u63 63) u106 106) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1430,Z5998,Z1430,Z1430⟩,⟨Z2330,Z7005,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7834 u104 104) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4897 u63 63) u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z6410 u30 30),Z1706,Z1706⟩,⟨Z2560,(R Z7217 u30 30),Z2560,Z2560⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),Z5071,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1796,Z6508,Z1796,Z1796⟩,⟨Z2639,(R (R Z7254 u30 30) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1101 u30 30),(R Z5405 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1973 u104 104),Z6768,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7574,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z452,(R (R Z4120 u63 63) u127 127),Z452,Z452⟩,⟨(R u121 Z1276 121),(R Z5758 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6901,Z2223,Z2223⟩,⟨(R u121 Z2974 121),(R Z7727 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4726 u63 63) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1496,(R Z6130 u30 30),Z1496,Z1496⟩,⟨Z2362,Z7087,Z2362,Z2362⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5171 u63 63) u127 127),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z6590 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2691 u56 56),Z7332,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z279 u78 78),Z3801,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1125,(R (R Z5498 u63 63) u127 127),Z1125,Z1125⟩,⟨(R Z2026 u104 104),(R Z6823 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2844 117),(R Z7633 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z518,(R (R (R Z4311 u63 63) u90 90) u127 127),Z518,Z518⟩,⟨Z1349,(R (R Z5801 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2254,(R Z6929 u111 111),Z2254,Z2254⟩,⟨Z3052,(R (R Z7755 u30 30) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z722,(R (R Z4839 u78 78) u106 106),Z722,Z722⟩,⟨(R u32 Z1559 32),Z6206,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2402,(R Z7125 u111 111),Z2402,Z2402⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5257 u63 63) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6682,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2710 120),(R Z7358 u30 30),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,⟨Z1161,(R Z5653 u106 106),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R (R Z6842 u30 30) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7656,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4510 u63 63) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1392,(R (R Z5856 u63 63) u127 127),Z1392,Z1392⟩,⟨(R Z2291 u106 106),(R Z6986 u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7800 u111 111),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 Z793 80),(R (R Z4866 u78 78) u106 106),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6359,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2466 64),(R Z7164 u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3454⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3721,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1935,Z6743,Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z7393,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3993 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1193 32),(R (R Z5707 u63 63) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2158,(R (R Z6871 u104 104) u111 111),Z2158,Z2158⟩,⟨(R u121 Z2942 121),Z7697,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z609,(R (R Z4620 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1445 u96 96),Z6016,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2346,(R Z7013 u111 111),Z2346,Z2346⟩,Z3203⟩,⟨⟨Z859,Z4931,Z859,Z859⟩,⟨Z1724,Z6424,Z1724,Z1724⟩,⟨Z2581,Z7227,Z2581,Z2581⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R (R Z5087 u63 63) u90 90) u127 127),Z935,Z935⟩,⟨Z1803,Z6517,Z1803,Z1803⟩,⟨Z2658,(R Z7262 u111 111),Z2658,Z2658⟩⟩,⟨⟨Z237,Z3778,Z237,Z237⟩,⟨Z1107,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1107,Z1107⟩,⟨Z1977,Z6775,Z1977,Z1977⟩,⟨(R u117 Z2785 117),(R Z7582 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z461,Z4183,Z461,Z461⟩,⟨(R Z1282 u90 90),(R Z5765 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u111 111),Z6908,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),(R Z7736 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z670,(R Z4733 u78 78),Z670,Z670⟩,⟨Z1535,(R Z6146 u104 104),Z1535,Z1535⟩,⟨Z2366,Z7098,Z2366,Z2366⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z5190,Z970,Z970⟩,⟨(R u4 Z1837 4),Z6610,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,Z7339,Z2696,Z2696⟩⟩,⟨⟨Z301,Z3823,Z301,Z301⟩,⟨Z1129,(R (R Z5508 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2031,(R Z6829 u30 30),Z2031,Z2031⟩,⟨(R u120 Z2898 120),(R Z7637 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z529,(R (R Z4368 u63 63) u127 127),Z529,Z529⟩,⟨Z1363,(R (R Z5815 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2265,Z6962,Z2265,Z2265⟩,⟨Z3062,(R (R Z7760 u30 30) u111 111),Z3062,Z3062⟩⟩,⟨⟨(R Z728 u16 16),(R Z4847 u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1567,(R Z6224 u111 111),Z1567,Z1567⟩,⟨Z2408,(R Z7132 u30 30),Z2408,Z2408⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R (R Z5284 u63 63) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6720,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),Z7366,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1167,(R Z5664 u106 106),Z1167,Z1167⟩,⟨(R u121 Z2123 121),(R Z6846 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R Z7667 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z4550 u63 63) u127 127),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1398,(R (R Z5868 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2296,(R Z6994 u30 30),Z2296,Z2296⟩,⟨(R Z3103 u128 128),(R Z7809 u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R Z4876 u78 78),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7179,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3727,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z5370 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z6750,Z1942,Z1942⟩,⟨(R u117 Z2748 117),Z7503,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4017 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1215 120),(R Z5715 u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2162,Z6876,Z2162,Z2162⟩,⟨Z2946,(R Z7702 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z620,(R (R Z4646 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1470 u30 30),Z6052,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2350,(R Z7028 u111 111),Z2350,Z2350⟩,(R Z3207 u128 128)⟩,⟨⟨Z877,(R (R Z4978 u63 63) u127 127),Z877,Z877⟩,⟨Z1739,Z6450,Z1739,Z1739⟩,⟨Z2600,Z7239,Z2600,Z2600⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,Z5132,Z948,Z948⟩,⟨Z1814,Z6526,Z1814,Z1814⟩,⟨Z2662,(R Z7284 u111 111),Z2662,Z2662⟩⟩,⟨⟨Z249,Z3784,Z249,Z249⟩,⟨Z1116,(R (R Z5453 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1986,Z6807,Z1986,Z1986⟩,⟨(R u117 Z2789 117),(R (R Z7591 u30 30) u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4188 u63 63) u127 127),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1311 u30 30),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2240 u111 111),Z6919,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3014 57),(R Z7743 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4760 u78 78),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6162,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2377,Z7114,Z2377,Z2377⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6634,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z7345,Z2700,Z2700⟩⟩,⟨⟨Z316,Z3837,Z316,Z316⟩,⟨Z1141,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1141,Z1141⟩,⟨Z2052,(R Z6833 u104 104),Z2052,Z2052⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R Z7643 u30 30),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z538,Z4397,Z538,Z538⟩,⟨Z1372,(R (R Z5827 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2274,Z6973,Z2274,Z2274⟩,⟨Z3072,(R Z7776 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z734 80),(R Z4851 u78 78),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1593,Z6250,Z1593,Z1593⟩,⟨Z2419,(R Z7142 u111 111),Z2419,Z2419⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3708,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R (R Z5306 u63 63) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z6727,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z7379,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,Z5677,Z1177,Z1177⟩,⟨(R Z2131 u106 106),Z6859,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),(R Z7682 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4560 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1406 32),Z5974,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2319,(R (R Z6998 u30 30) u111 111),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7820 u104 104) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4882 u63 63) u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z6390 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7185 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3733,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R Z5376 u90 90) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,Z6755,Z1955,Z1955⟩,⟨Z2753,Z7518,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4047 u63 63) u78 78) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),Z5730,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2195,Z6888,Z2195,Z2195⟩,⟨(R u57 Z2950 57),Z7708,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,(R (R Z4672 u63 63) u127 127),Z640,Z640⟩,⟨Z1474,Z6066,Z1474,Z1474⟩,⟨Z2354,Z7049,Z2354,Z2354⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z887,(R (R (R Z5020 u63 63) u106 106) u127 127),Z887,Z887⟩,⟨Z1761,Z6474,Z1761,Z1761⟩,⟨Z2607,Z7244,Z2607,Z2607⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z911 u90 90),(R (R Z5050 u63 63) u127 127),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨Z2622,(R (R Z7251 u30 30) u104 104),Z2622,Z2622⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1097 u30 30),(R Z5394 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1970,Z6760,Z1970,Z1970⟩,⟨(R u53 Z2762 53),(R Z7536 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,⟨(R u57 Z1250 57),(R (R Z5751 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2215,Z6894,Z2215,Z2215⟩,⟨(R u57 Z2955 57),(R Z7719 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4706 u63 63) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1487,Z6118,Z1487,Z1487⟩,⟨Z2359,Z7064,Z2359,Z2359⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5159,Z958,Z958⟩,⟨(R u4 Z1822 4),(R (R Z6558 u30 30) u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R Z7322 u30 30),Z2669,Z2669⟩⟩,⟨⟨Z270,Z3792,Z270,Z270⟩,⟨Z1122,Z5485,Z1122,Z1122⟩,⟨Z2016,Z6818,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7601,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z514,(R Z4281 u90 90),Z514,Z514⟩,⟨Z1346,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1346,Z1346⟩,⟨Z2245,(R Z6926 u104 104),Z2245,Z2245⟩,⟨(R u121 Z3039 121),(R Z7749 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z719,(R (R (R Z4812 u63 63) u78 78) u127 127),Z719,Z719⟩,⟨(R u32 Z1555 32),(R Z6196 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2398 u78 78),(R Z7122 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3679,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z5220,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R Z6662 u104 104) u111 111),Z1871,Z1871⟩,⟨Z2706,(R Z7353 u30 30),Z2706,Z2706⟩⟩,⟨⟨Z328,Z3859,Z328,Z328⟩,⟨Z1157,(R (R Z5580 u63 63) u127 127),Z1157,Z1157⟩,⟨Z2083,(R Z6839 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z7648 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,Z4489,Z546,Z546⟩,⟨Z1389,(R (R Z5846 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2287,(R Z6982 u30 30),Z2287,Z2287⟩,⟨Z3093,Z7789,Z3093,Z3093⟩⟩,⟨⟨Z745,(R (R Z4861 u78 78) u106 106),Z745,Z745⟩,⟨(R (R Z1604 u96 96) u127 127),Z6350,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2459,(R Z7159 u104 104),Z2459,Z2459⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3716,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1033 53),(R Z5320 u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1929,Z6737,Z1929,Z1929⟩,⟨(R u117 Z2740 117),(R Z7389 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3889,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R (R Z5697 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2151,(R Z6866 u111 111),Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R Z7693 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨(R (R Z1441 u90 90) u96 96),Z6002,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2342 u111 111),(R Z7006 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3158,(R Z7835 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4902 u63 63) u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6414,Z1712,Z1712⟩,⟨Z2572,(R Z7221 u104 104),Z2572,Z2572⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z916 u90 90),(R (R Z5072 u63 63) u127 127),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1797,(R Z6510 u104 104),Z1797,Z1797⟩,⟨Z2646,(R Z7255 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3757,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u104 104),(R Z6769 u30 30),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7578 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z453,Z4143,Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5759 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z6904,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7728,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z657,(R (R Z4729 u63 63) u127 127),Z657,Z657⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨Z2363,Z7091,Z2363,Z2363⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R Z5177 u63 63) u127 127),Z967,Z967⟩,⟨(R u4 Z1833 4),Z6594,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2692 u56 56),(R Z7333 u30 30),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z280 u78 78),Z3806,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1126,(R (R Z5502 u63 63) u127 127),Z1126,Z1126⟩,⟨(R (R Z2027 u104 104) u111 111),Z6824,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2845 117),Z7634,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z523,(R (R (R Z4312 u63 63) u90 90) u127 127),Z523,Z523⟩,⟨Z1355,Z5804,Z1355,Z1355⟩,⟨Z2258,(R Z6949 u30 30),Z2258,Z2258⟩,⟨(R u64 Z3058 64),(R (R (R Z7756 u30 30) u104 104) u111 111),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z723,(R Z4841 u78 78),Z723,Z723⟩,⟨(R u32 Z1561 32),Z6208,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2403,Z7126,Z2403,Z2403⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R Z5258 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1891 53),Z6714,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2716,(R (R Z7359 u30 30) u111 111),Z2716,Z2716⟩⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,⟨Z1163,Z5654,Z1163,Z1163⟩,⟨(R u57 Z2100 57),(R Z6843 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2926 57),(R Z7657 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4511 u63 63) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1393,(R (R Z5861 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2292 u106 106),Z6988,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3100 u128 128),(R Z7803 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z6362 u30 30),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2471 64),(R Z7167 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3722,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z6744,Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z7490,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4008 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1196 32),(R Z5708 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2159,(R Z6872 u104 104),Z2159,Z2159⟩,⟨(R u121 Z2943 121),(R Z7699 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z615,Z4625,Z615,Z615⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z6018 u111 111),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2347 u111 111),Z7018,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3204⟩,⟨⟨Z864,(R (R Z4936 u63 63) u127 127),Z864,Z864⟩,⟨Z1726,(R Z6428 u104 104),Z1726,Z1726⟩,⟨Z2582,(R Z7228 u30 30),Z2582,Z2582⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z5100,Z938,Z938⟩,⟨Z1805,Z6519,Z1805,Z1805⟩,⟨Z2659,(R Z7269 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z243,Z3780,Z243,Z243⟩,⟨Z1110,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1110,Z1110⟩,⟨Z1982,(R Z6776 u111 111),Z1982,Z1982⟩,⟨(R u117 Z2786 117),Z7584,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z462,(R (R Z4185 u63 63) u127 127),Z462,Z462⟩,⟨Z1296,(R Z5766 u106 106),Z1296,Z1296⟩,⟨(R Z2237 u111 111),Z6910,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),(R Z7737 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4750 u63 63) u78 78) u127 127),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6150,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2367,Z7107,Z2367,Z2367⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5191 u63 63) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z6618 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2697 120),(R Z7340 u111 111),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z302,Z3830,Z302,Z302⟩,⟨Z1134,(R (R Z5531 u63 63) u127 127),Z1134,Z1134⟩,⟨Z2032,Z6830,Z2032,Z2032⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7638,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z531,Z4373,Z531,Z531⟩,⟨Z1364,(R (R Z5816 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2267,Z6967,Z2267,Z2267⟩,⟨(R u64 Z3069 64),(R Z7761 u30 30),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z729 u16 16),(R (R (R Z4848 u63 63) u78 78) u127 127),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1570,Z6238,Z1570,Z1570⟩,⟨Z2412,(R Z7133 u30 30),Z2412,Z2412⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3694,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),(R (R Z5291 u63 63) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R Z6721 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),(R Z7367 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,(R Z5669 u106 106),Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z6852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z7670 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4552 u63 63) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1401 32),(R (R Z5872 u63 63) u127 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2299,(R (R Z6995 u30 30) u104 104),Z2299,Z2299⟩,⟨(R Z3104 u128 128),Z7810,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R Z4877 u78 78),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨Z1680,Z6374,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7180,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3729,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6752,Z1945,Z1945⟩,⟨(R u117 Z2749 117),(R Z7512 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4025 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1218 120),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,(R Z6878 u111 111),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7703,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,(R (R Z4648 u63 63) u127 127),Z637,Z637⟩,⟨(R Z1471 u30 30),Z6058,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2351,(R Z7031 u111 111),Z2351,Z2351⟩,(R Z3208 u128 128)⟩,⟨⟨Z879,(R (R Z5001 u63 63) u127 127),Z879,Z879⟩,⟨Z1744,(R Z6454 u30 30),Z1744,Z1744⟩,⟨Z2601,Z7240,Z2601,Z2601⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R (R Z5137 u63 63) u127 127),Z950,Z950⟩,⟨Z1815,(R Z6534 u30 30),Z1815,Z1815⟩,⟨Z2663,(R Z7287 u111 111),Z2663,Z2663⟩⟩,⟨⟨Z250,Z3786,Z250,Z250⟩,⟨Z1117,Z5461,Z1117,Z1117⟩,⟨Z1987,(R Z6808 u30 30),Z1987,Z1987⟩,⟨Z2806,(R Z7592 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4249 u63 63) u127 127),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1312,(R Z5776 u106 106),Z1312,Z1312⟩,⟨(R Z2241 u111 111),Z6920,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3015 57),(R Z7744 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z705,(R Z4763 u78 78),Z705,Z705⟩,⟨(R (R Z1551 u78 78) u90 90),Z6170,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2382,(R Z7115 u111 111),Z2382,Z2382⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z5211,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6636,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2701,(R Z7347 u104 104),Z2701,Z2701⟩⟩,⟨⟨Z317,Z3839,Z317,Z317⟩,⟨Z1146,(R (R Z5558 u63 63) u127 127),Z1146,Z1146⟩,⟨(R Z2053 u56 56),Z6834,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z7644 u30 30),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z540,(R (R Z4418 u63 63) u127 127),Z540,Z540⟩,⟨Z1373,(R (R Z5831 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2275,Z6975,Z2275,Z2275⟩,⟨Z3076,Z7777,Z3076,Z3076⟩⟩,⟨⟨(R u80 Z736 80),(R Z4857 u78 78),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1596,(R Z6256 u30 30),Z1596,Z1596⟩,⟨(R Z2424 u63 63),Z7148,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1023,(R (R Z5311 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6728 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z7380 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R (R Z5679 u63 63) u127 127),Z1178,Z1178⟩,⟨Z2138,(R Z6860 u111 111),Z2138,Z2138⟩,⟨(R u121 Z2934 121),(R Z7688 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1407 32),Z5978,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2320,Z7002,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7824 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z833,(R Z4887 u78 78),Z833,Z833⟩,⟨(R u65 Z1698 65),Z6394,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7204,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3735,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z5379 u90 90) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,Z6756,Z1959,Z1959⟩,⟨(R u53 Z2758 53),Z7520,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4048 u63 63) u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5731 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2196,Z6889,Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z7712 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z641,(R (R Z4689 u63 63) u127 127),Z641,Z641⟩,⟨Z1476,Z6074,Z1476,Z1476⟩,⟨Z2355,(R Z7050 u111 111),Z2355,Z2355⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z888,(R (R Z5028 u63 63) u127 127),Z888,Z888⟩,⟨(R Z1762 u106 106),(R Z6493 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,(R Z7245 u111 111),Z2608,Z2608⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R (R Z5055 u63 63) u127 127),Z913,Z913⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨Z2634,(R Z7252 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3750,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1971 u104 104),(R Z6761 u111 111),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2763 53),(R Z7543 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z446,Z4116,Z446,Z446⟩,⟨(R u57 Z1251 57),(R (R Z5752 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,Z6897,Z2217,Z2217⟩,⟨(R u57 Z2956 57),(R (R Z7720 u104 104) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4708 u63 63) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1490,Z6125,Z1490,Z1490⟩,⟨Z2360,(R Z7065 u111 111),Z2360,Z2360⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5163,Z961,Z961⟩,⟨(R u4 Z1825 4),(R Z6562 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2670,Z7323,Z2670,Z2670⟩⟩,⟨⟨(R Z275 u78 78),Z3799,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R (R Z5487 u63 63) u127 127),Z1123,Z1123⟩,⟨Z2022,(R Z6819 u30 30),Z2022,Z2022⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7602 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z515,(R (R (R Z4309 u63 63) u90 90) u127 127),Z515,Z515⟩,⟨Z1347,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1347,Z1347⟩,⟨Z2246,Z6927,Z2246,Z2246⟩,⟨(R u121 Z3040 121),(R Z7750 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z720,(R (R (R Z4825 u63 63) u78 78) u127 127),Z720,Z720⟩,⟨(R u32 Z1556 32),Z6198,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7123,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5221 u63 63) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6673,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,(R (R Z7356 u30 30) u104 104),Z2707,Z2707⟩⟩,⟨⟨Z329,Z3860,Z329,Z329⟩,⟨Z1158,(R (R Z5585 u63 63) u127 127),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z6840 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R (R Z7649 u30 30) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4491,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,(R (R Z5851 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2289 u106 106),Z6983,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,(R Z7791 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4863 u78 78) u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1611 32),Z6354,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2460 64),(R (R Z7160 u104 104) u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3718,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),(R Z5325 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,(R Z6738 u30 30),Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z7390,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z3890,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u32 Z1184 32),(R (R Z5701 u63 63) u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2154,(R Z6869 u104 104),Z2154,Z2154⟩,⟨(R u121 Z2940 121),(R (R Z7694 u30 30) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z602,(R (R Z4618 u63 63) u127 127),Z602,Z602⟩,⟨(R (R Z1442 u90 90) u96 96),Z6010,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2344 u111 111),Z7009,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3170 64),(R (R Z7837 u104 104) u111 111),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4903 u63 63) u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z6416,Z1718,Z1718⟩,⟨Z2573,Z7223,Z2573,Z2573⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5079 u90 90),Z917,Z917⟩,⟨Z1799,(R Z6512 u104 104),Z1799,Z1799⟩,⟨Z2647,(R Z7259 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z225,Z3763,Z225,Z225⟩,⟨Z1104,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1104,Z1104⟩,⟨Z1975,Z6770,Z1975,Z1975⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7579,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z456,(R Z4149 u106 106),Z456,Z456⟩,⟨(R u121 Z1279 121),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z7733 u30 30),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z659,(R (R Z4730 u63 63) u127 127),Z659,Z659⟩,⟨Z1498,Z6138,Z1498,Z1498⟩,⟨Z2364,Z7096,Z2364,Z2364⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3629,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,(R (R Z5182 u63 63) u127 127),Z968,Z968⟩,⟨(R u4 Z1834 4),Z6602,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2693 120),Z7335,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z281,Z3808,Z281,Z281⟩,⟨Z1127,Z5506,Z1127,Z1127⟩,⟨(R (R Z2028 u104 104) u111 111),Z6825,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2848 117),Z7635,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z525,Z4337,Z525,Z525⟩,⟨Z1358,(R (R Z5806 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2263,Z6960,Z2263,Z2263⟩,⟨Z3060,(R (R Z7757 u30 30) u104 104),Z3060,Z3060⟩⟩,⟨⟨Z724,(R Z4843 u78 78),Z724,Z724⟩,⟨Z1564,(R Z6212 u104 104),Z1564,Z1564⟩,⟨Z2405,(R Z7128 u30 30),Z2405,Z2405⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R (R Z5267 u63 63) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1900 117),Z6718,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z7362,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨Z1164,(R (R Z5662 u63 63) u127 127),Z1164,Z1164⟩,⟨(R u57 Z2102 57),(R Z6844 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),(R Z7661 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4512 u63 63) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R (R Z5862 u63 63) u127 127),Z1394,Z1394⟩,⟨(R Z2294 u106 106),(R Z6989 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3101 u128 128),(R (R Z7805 u104 104) u111 111),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z4873 u78 78),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z6364 u30 30),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u80 Z2493 80),Z7177,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3725,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R (R Z5363 u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,(R Z6745 u111 111),Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R Z7491 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4009 u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z5709 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2160,Z6874,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z7700,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1447,(R Z6020 u111 111),Z1447,Z1447⟩,⟨Z2348,(R Z7019 u111 111),Z2348,Z2348⟩,(R Z3205 u128 128)⟩,⟨⟨Z871,(R (R (R Z4951 u63 63) u90 90) u127 127),Z871,Z871⟩,⟨Z1729,Z6430,Z1729,Z1729⟩,⟨Z2585,(R Z7235 u111 111),Z2585,Z2585⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,(R (R Z5101 u63 63) u127 127),Z942,Z942⟩,⟨Z1808,(R Z6522 u111 111),Z1808,Z1808⟩,⟨Z2660,(R Z7275 u111 111),Z2660,Z2660⟩⟩,⟨⟨Z244,Z3782,Z244,Z244⟩,⟨Z1113,(R (R Z5430 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1984,(R Z6796 u30 30),Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z7586,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z464,(R (R Z4186 u63 63) u127 127),Z464,Z464⟩,⟨Z1302,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1302,Z1302⟩,⟨(R Z2238 u111 111),Z6913,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3003 57),(R (R Z7738 u30 30) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4757 u78 78),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6156,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2368,(R Z7108 u30 30),Z2368,Z2368⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5192 u63 63) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z6630 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2698 120),(R Z7343 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z303,Z3833,Z303,Z303⟩,⟨Z1135,(R (R Z5541 u63 63) u127 127),Z1135,Z1135⟩,⟨Z2034,Z6831,Z2034,Z2034⟩,⟨(R (R u120 Z2907 120) u128 128),Z7639,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z532,(R Z4381 u106 106),Z532,Z532⟩,⟨Z1369,Z5821,Z1369,Z1369⟩,⟨Z2268,Z6971,Z2268,Z2268⟩,⟨(R u64 Z3070 64),(R (R Z7763 u30 30) u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 Z732 80),(R (R Z4849 u78 78) u106 106),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1590,Z6242,Z1590,Z1590⟩,⟨Z2414,(R (R Z7134 u30 30) u111 111),Z2414,Z2414⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R (R Z5297 u63 63) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),Z6722,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z7373,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1174,(R Z5670 u106 106),Z1174,Z1174⟩,⟨(R u121 Z2126 121),(R Z6853 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),(R Z7674 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4555 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1403,Z5957,Z1403,Z1403⟩,⟨Z2316,(R Z6996 u30 30),Z2316,Z2316⟩,⟨Z3105,(R Z7812 u111 111),Z3105,Z3105⟩⟩,⟨⟨Z811,(R Z4880 u78 78),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z6378 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7182 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3477⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3730,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R (R Z5373 u90 90) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,Z6753,Z1948,Z1948⟩,⟨(R u117 Z2751 117),Z7513,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1221 120),Z5719,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2190,Z6884,Z2190,Z2190⟩,⟨(R u57 Z2948 57),(R Z7706 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z638,(R (R Z4670 u63 63) u127 127),Z638,Z638⟩,⟨(R Z1472 u30 30),Z6060,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2352,Z7042,Z2352,Z2352⟩,Z3209⟩,⟨⟨Z882,(R (R Z5011 u63 63) u127 127),Z882,Z882⟩,⟨Z1750,(R Z6456 u30 30),Z1750,Z1750⟩,⟨Z2602,(R Z7242 u104 104),Z2602,Z2602⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R (R Z5147 u63 63) u127 127),Z952,Z952⟩,⟨Z1816,(R Z6538 u30 30),Z1816,Z1816⟩,⟨Z2665,(R Z7290 u111 111),Z2665,Z2665⟩⟩,⟨⟨Z251,Z3787,Z251,Z251⟩,⟨Z1118,(R (R Z5463 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1995,Z6809,Z1995,Z1995⟩,⟨(R u53 Z2818 53),(R Z7593 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4250 u63 63) u127 127),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1313 u30 30),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z6921,Z2242,Z2242⟩,⟨(R u121 Z3027 121),(R (R Z7745 u30 30) u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z716,(R (R (R Z4767 u63 63) u78 78) u127 127),Z716,Z716⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z6186,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2388,(R Z7118 u30 30),Z2388,Z2388⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z5212 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z6642 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2703 120),Z7348,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z321,Z3840,Z321,Z321⟩,⟨Z1151,(R (R Z5565 u63 63) u127 127),Z1151,Z1151⟩,⟨(R Z2054 u56 56),Z6835,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z7645 u30 30),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z541,(R (R Z4420 u63 63) u127 127),Z541,Z541⟩,⟨Z1375,(R (R Z5836 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2276,(R Z6976 u104 104),Z2276,Z2276⟩,⟨Z3086,(R Z7779 u111 111),Z3086,Z3086⟩⟩,⟨⟨(R u80 Z737 80),(R (R (R Z4858 u63 63) u78 78) u127 127),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6258,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2426 u63 63),(R Z7149 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3712,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R Z5312 u63 63) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),Z6731,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),(R Z7384 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z3878,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1179,Z5685,Z1179,Z1179⟩,⟨Z2141,(R Z6863 u104 104),Z2141,Z2141⟩,⟨(R u121 Z2935 121),(R Z7689 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1418,Z5986,Z1418,Z1418⟩,⟨Z2321,(R Z7003 u104 104),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7827 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4888 u63 63) u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7205 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3737,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1076,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1076,Z1076⟩,⟨Z1967,Z6757,Z1967,Z1967⟩,⟨(R u53 Z2759 53),(R Z7522 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4084 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5737 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6890,Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z7714,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z644,(R (R Z4690 u63 63) u127 127),Z644,Z644⟩,⟨Z1479,(R Z6090 u111 111),Z1479,Z1479⟩,⟨Z2356,Z7057,Z2356,Z2356⟩,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z894,(R (R Z5035 u63 63) u127 127),Z894,Z894⟩,⟨(R Z1763 u106 106),(R Z6494 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,(R Z7248 u30 30),Z2610,Z2610⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z914 u90 90),(R (R Z5056 u63 63) u127 127),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1793,Z6506,Z1793,Z1793⟩,⟨Z2635,(R Z7253 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3754,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1972 u104 104),Z6767,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7568 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z450,(R (R Z4118 u63 63) u127 127),Z450,Z450⟩,⟨(R u121 Z1274 121),(R Z5755 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z6898 u111 111),Z2219,Z2219⟩,⟨(R u121 Z2973 121),(R Z7724 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4725 u63 63) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1495,Z6127,Z1495,Z1495⟩,⟨Z2361,(R Z7085 u30 30),Z2361,Z2361⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3617,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,(R (R Z5164 u63 63) u127 127),Z964,Z964⟩,⟨(R u4 Z1827 4),Z6570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z7328,Z2680,Z2680⟩⟩,⟨⟨(R Z276 u78 78),Z3800,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1124,(R (R Z5493 u63 63) u127 127),Z1124,Z1124⟩,⟨(R (R Z2024 u104 104) u111 111),Z6821,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7627 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z517,(R (R (R Z4310 u63 63) u90 90) u127 127),Z517,Z517⟩,⟨Z1348,(R (R Z5795 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2248,Z6928,Z2248,Z2248⟩,⟨(R u121 Z3041 121),(R (R Z7751 u30 30) u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z721,(R Z4838 u78 78),Z721,Z721⟩,⟨(R u32 Z1558 32),Z6202,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7124,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5234 u63 63) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R Z6678 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2709 120),(R Z7357 u30 30),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z330,Z3861,Z330,Z330⟩,⟨Z1160,(R (R Z5586 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R Z6841 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),Z7655,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4509 u63 63) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1391,(R (R Z5852 u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2290 u106 106),Z6985,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,(R Z7797 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z4865 u78 78) u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6358,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u64 Z2462 64),Z7163,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3451⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3719,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1933,(R Z6742 u104 104),Z1933,Z1933⟩,⟨(R u117 Z2742 117),(R Z7392 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,(R (R Z3985 u78 78) u90 90),Z387,Z387⟩,⟨(R u32 Z1187 32),(R (R Z5706 u63 63) u127 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2157,(R Z6870 u104 104),Z2157,Z2157⟩,⟨(R u121 Z2941 121),(R Z7695 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z603,(R (R Z4619 u63 63) u127 127),Z603,Z603⟩,⟨(R (R Z1443 u90 90) u96 96),Z6012,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2345 u111 111),(R Z7010 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u65 Z854 65),(R (R Z4920 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,Z6418,Z1720,Z1720⟩,⟨Z2576,(R Z7224 u111 111),Z2576,Z2576⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5086 u90 90),Z926,Z926⟩,⟨Z1802,Z6514,Z1802,Z1802⟩,⟨Z2649,Z7261,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3775,Z228,Z228⟩,⟨Z1105,(R Z5415 u90 90),Z1105,Z1105⟩,⟨(R Z1976 u104 104),Z6774,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2784 117),Z7580,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z459,(R Z4150 u106 106),Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z5761 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z6907 u30 30),Z2235,Z2235⟩,⟨Z2999,(R (R Z7735 u30 30) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z661,(R (R Z4732 u63 63) u127 127),Z661,Z661⟩,⟨Z1499,Z6142,Z1499,Z1499⟩,⟨Z2365,(R Z7097 u30 30),Z2365,Z2365⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,(R (R Z5186 u63 63) u127 127),Z969,Z969⟩,⟨(R u4 Z1836 4),(R Z6606 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,(R Z7337 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z291,Z3809,Z291,Z291⟩,⟨Z1128,(R (R Z5507 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z2029 u111 111),(R Z6826 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2892 120),Z7636,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z526,(R (R Z4366 u63 63) u127 127),Z526,Z526⟩,⟨Z1359,(R (R Z5810 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2264,(R Z6961 u30 30),Z2264,Z2264⟩,⟨Z3061,(R Z7759 u30 30),Z3061,Z3061⟩⟩,⟨⟨Z725,(R Z4846 u78 78),Z725,Z725⟩,⟨Z1565,(R Z6222 u111 111),Z1565,Z1565⟩,⟨Z2406,(R Z7129 u30 30),Z2406,Z2406⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6719,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R Z7364 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,(R Z5663 u106 106),Z1165,Z1165⟩,⟨(R u121 Z2121 121),(R (R Z6845 u30 30) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z7663,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4548,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1395 32),(R (R Z5867 u63 63) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,(R Z6992 u30 30),Z2295,Z2295⟩,⟨Z3102,(R Z7806 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R (R Z4875 u63 63) u78 78) u127 127),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z7178 u30 30),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3726,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z5364 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1940,Z6748,Z1940,Z1940⟩,⟨(R u117 Z2747 117),(R Z7502 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4012 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R Z5712 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2161,(R Z6875 u111 111),Z2161,Z2161⟩,⟨(R u121 Z2945 121),Z7701,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,(R (R Z4645 u63 63) u127 127),Z619,Z619⟩,⟨(R Z1469 u30 30),Z6036,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2349,(R Z7023 u104 104),Z2349,Z2349⟩,(R Z3206 u128 128)⟩,⟨⟨Z873,(R (R Z4965 u63 63) u127 127),Z873,Z873⟩,⟨Z1734,Z6442,Z1734,Z1734⟩,⟨Z2598,(R Z7238 u30 30),Z2598,Z2598⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,(R (R Z5114 u63 63) u127 127),Z947,Z947⟩,⟨Z1813,Z6525,Z1813,Z1813⟩,⟨Z2661,(R (R Z7280 u104 104) u111 111),Z2661,Z2661⟩⟩,⟨⟨Z248,Z3783,Z248,Z248⟩,⟨Z1114,Z5452,Z1114,Z1114⟩,⟨Z1985,(R Z6803 u111 111),Z1985,Z1985⟩,⟨(R u117 Z2788 117),(R Z7588 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4187 u63 63) u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1310 u30 30),(R Z5772 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2239,(R Z6914 u111 111),Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R (R Z7742 u30 30) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4759 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z6158 u111 111),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2376,Z7109,Z2376,Z2376⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z5193 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z6632 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2699 120),Z7344,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z315,Z3835,Z315,Z315⟩,⟨Z1137,(R Z5548 u106 106),Z1137,Z1137⟩,⟨(R Z2051 u56 56),Z6832,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7640 u111 111),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z535,Z4389,Z535,Z535⟩,⟨Z1370,(R (R Z5822 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2273,(R Z6972 u30 30),Z2273,Z2273⟩,⟨(R u64 Z3071 64),(R Z7773 u111 111),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u80 Z733 80),(R Z4850 u78 78),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1591,Z6246,Z1591,Z1591⟩,⟨Z2416,Z7141,Z2416,Z2416⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R (R Z5302 u63 63) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1911 117),Z6726,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),(R Z7374 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z6857 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R (R Z7675 u104 104) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4557 u106 106),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1404,Z5958,Z1404,Z1404⟩,⟨Z2318,(R Z6997 u30 30),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7819 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4881 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7184,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3481⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3732,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1065 117),(R (R Z5375 u90 90) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,(R Z6754 u30 30),Z1949,Z1949⟩,⟨(R u117 Z2752 117),Z7517,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R (R Z5724 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,Z6885,Z2194,Z2194⟩,⟨(R u57 Z2949 57),Z7707,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z639,(R (R Z4671 u63 63) u127 127),Z639,Z639⟩,⟨Z1473,(R Z6062 u30 30),Z1473,Z1473⟩,⟨Z2353,(R Z7043 u30 30),Z2353,Z2353⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z885,(R Z5019 u106 106),Z885,Z885⟩,⟨(R Z1760 u106 106),Z6458,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2605,Z7243,Z2605,Z2605⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5148 u106 106),Z954,Z954⟩,⟨Z1817,(R Z6550 u30 30),Z1817,Z1817⟩,⟨Z2666,Z7316,Z2666,Z2666⟩⟩,⟨⟨Z254,Z3789,Z254,Z254⟩,⟨Z1119,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1119,Z1119⟩,⟨Z1998,Z6813,Z1998,Z1998⟩,⟨(R u53 Z2819 53),(R (R Z7594 u30 30) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R (R Z4252 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1314 u30 30),(R Z5781 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2243,(R Z6922 u30 30),Z2243,Z2243⟩,⟨(R u121 Z3028 121),(R Z7746 u30 30),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z717,(R (R (R Z4783 u63 63) u78 78) u127 127),Z717,Z717⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,⟨(R (R Z2396 u78 78) u106 106),Z7119,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z5216,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z6643 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2704 120),Z7349,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z322,Z3841,Z322,Z322⟩,⟨Z1153,(R (R Z5571 u63 63) u127 127),Z1153,Z1153⟩,⟨(R Z2055 u56 56),(R Z6836 u111 111),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2916 57),(R (R Z7646 u30 30) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z543,(R Z4473 u106 106),Z543,Z543⟩,⟨Z1384,(R (R Z5837 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2278,Z6978,Z2278,Z2278⟩,⟨Z3087,(R (R Z7784 u104 104) u111 111),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z739 80),(R (R Z4859 u78 78) u106 106),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6280,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2454,Z7154,Z2454,Z2454⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R Z5316 u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1919,Z6732,Z1919,Z1919⟩,⟨(R u117 Z2738 117),(R (R Z7385 u104 104) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,(R (R Z5686 u63 63) u127 127),Z1180,Z1180⟩,⟨Z2147,Z6864,Z2147,Z2147⟩,⟨(R u121 Z2936 121),(R (R Z7691 u30 30) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1429,Z5988,Z1429,Z1429⟩,⟨Z2328,Z7004,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7830 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4893 u63 63) u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6406,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7212 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3738,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1082,(R Z5387 u90 90),Z1082,Z1082⟩,⟨Z1968,(R Z6758 u104 104),Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R Z7526 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4088,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5742 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z6891 u30 30),Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z7715 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z645,(R (R Z4692 u63 63) u127 127),Z645,Z645⟩,⟨Z1481,Z6102,Z1481,Z1481⟩,⟨Z2357,(R Z7058 u30 30),Z2357,Z2357⟩,Z3317⟩,⟨⟨Z897,(R (R Z5041 u63 63) u127 127),Z897,Z897⟩,⟨(R Z1764 u106 106),(R Z6495 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,(R Z7249 u30 30),Z2611,Z2611⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33519 ok33519)
