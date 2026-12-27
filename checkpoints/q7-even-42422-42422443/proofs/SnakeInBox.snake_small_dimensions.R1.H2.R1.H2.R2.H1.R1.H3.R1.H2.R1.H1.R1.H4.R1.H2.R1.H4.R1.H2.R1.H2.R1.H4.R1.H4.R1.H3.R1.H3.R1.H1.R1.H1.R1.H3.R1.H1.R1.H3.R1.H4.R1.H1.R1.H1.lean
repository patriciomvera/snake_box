import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39139 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 990888685379911706) (lf 90117)) (node (lf 1351717) (lf 139646903238708) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9297942734051098345516) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 124806919012374) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1384601) (lf 3424599) (lf 1153030368069730352) (lf 1384601)) (node (lf 11745452195) (lf 138547525812320) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 9298077843139431333934) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 124807321976894) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 3441023) (lf 140752253861950) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 6040223772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761491) (lf 138546787385398) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 846773496364531724) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 86870478733342) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021037) (lf 1144040757645852700) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696389844703002650) (lf 138546787385434) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358953151) (lf 990874391325884436) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1138823) (lf 3309873) (lf 1153035864151556122) (lf 1138823)) (node (lf 56628540153895) (lf 102261024309255) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 7527109346167288709164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 1022431474957811738) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3318163) (lf 972881985465417790) (lf 10403045515)) (node (lf 103915728511147) (lf 1144052852743716988) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 1135002771931463726) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 1022425980218163268) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 95666437472284) (lf 1044956074325377112) (lf 10403111059)) (node (lf 797232803100295312) (lf 138546787041308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832672917) (lf 963872581281824826) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 999902480765272076) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112411) (lf 1035914784640122910) (lf 4228112411) (lf 4228112411)) (node (lf 8523341871) (lf 963857187447668766) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701855) (lf 1022399588180606988) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 120958628298772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3522875) (lf 990888686185218086) (lf 1155205)) (node (lf 2751782949) (lf 113258758144078) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 9371909854331165917228) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051))) (node (node (lf 774698310208405636) (lf 3391851) (lf 140751985377368) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 783720896249823260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 6443188276) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153052362330144944) (lf 140752723837016) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 84023517438318590189256710) (lf 113254932381703) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 1144026463994478620) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 112156629221452) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 8191020979543525720078) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031887) (lf 94566926204972) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044462) (lf 8486421095098641645598) (lf 139650796044462) (lf 139650796044462)) (node (lf 122609909481630) (lf 140752723214348) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293453) (lf 140752253517844) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3211591) (lf 855785096081817648) (lf 335889)) (node (lf 15637881001) (lf 125353251864666) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 95663551856686) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 140754334122032) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 999913479102775376) (lf 7600770206283894702214)) (node (lf 97318524510375) (lf 837765192095219740) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396576851988690042896) (lf 1135019264605519926) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111830139851395718072385586) (lf 990873291277369356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 8053293061) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 6443188252) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798002144061571270) (lf 1035941170838765646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653501) (lf 828759097989267470) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 794655) (lf 1026916381478387758) (lf 794655) (lf 794655)) (node (lf 1613893) (lf 86867861782558) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1022401787740766228) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 855787293360242710) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 882806692369694746) (lf 155655)) (node (lf 55528894308389) (lf 113258623778870) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 94564442865708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1022435872735952918) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1138699) (lf 3211609) (lf 1153040263674527792) (lf 1138699)) (node (lf 12550758539) (lf 139647037456480) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 8412679163596036030510) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 124808529936464) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 117656670355463) (lf 8560226106682844512324) (lf 1204243)) (node (lf 3288719405) (lf 8053489692) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 138546787582006) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 103366442188812) (lf 8389566565) (lf 8389566565))) (node (node (lf 86871821664394) (lf 918821194462494750) (lf 86871821664394) (lf 86871821664394)) (node (lf 138551150198956) (lf 774706000816341022) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353229) (lf 1035953265466703968) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388959) (lf 8191048004439824875540) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3473717) (lf 846773497975144484) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1144016568860000314) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 8486340038001930223660) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 1044959918455324698) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 3473761) (lf 120959433900100) (lf 13624369291)) (node (lf 103915460059277) (lf 86865042718748) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 6040240180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936113) (lf 1022435875957178438) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161240211) (lf 3489890311) (lf 140753059414120) (lf 14161240211)) (node (lf 3557187619) (lf 963872580610506780) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269854691476) (lf 102261024571450) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986667575) (lf 1153025967607234572) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 1134993975837704197) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 86869472100382) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1022413881831981068) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 972880883537870868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3440961) (lf 936849888703545382) (lf 1105927)) (node (lf 7046766629) (lf 1144027564110495822) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1144008871808548908) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1044959919260631078) (lf 1941731) (lf 1941731))) (node (node (lf 918828891648401540) (lf 3539307) (lf 140752388030558) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 918828887084204060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491791) (lf 138546787385396) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153051262549885104) (lf 17181728988) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 711652314142883974) (lf 9060433948) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512784544503480342) (lf 1026933971449659420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748167) (lf 1035940071327137868) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 7010438366023221690382) (lf 2072827) (lf 2072827))) (node (node (lf 122606218043535) (lf 1135001673023848492) (lf 122606218043535) (lf 122606218043535)) (node (lf 516145) (lf 927828391100006430) (lf 516145) (lf 516145)) (node (lf 6510338137) (lf 1022407284896333838) (lf 6510338137) (lf 6510338137)) (node (lf 3260687) (lf 7010456384819777716246) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 120958628528176) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 125351037239301) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 1135002771930923054) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 124807724597316) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3187075) (lf 999917877149286488) (lf 1187857)) (node (lf 97318524477583) (lf 95663551791132) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 1026938369496236086) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 846759202713157644) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 138546786828293) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 138546787336220) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061472918) (lf 117654187360342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131228) (lf 103366442205198) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 794649) (lf 8925921332) (lf 794649) (lf 794649)) (node (lf 11953940559313576148996) (lf 1026907583170740254) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 1022424877485293588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 8191210135125922136086) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 140749837647898) (lf 548875)) (node (lf 125905692565667) (lf 125353251864630) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393151171) (lf 927836086473244716) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 1022407285701640218) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033271307) (lf 3342681) (lf 104466222612542) (lf 5033271307)) (node (lf 26941055082509) (lf 1135032459349426276) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 95663954804782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 122058407960670) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 86863432089605) (lf 999920076843630662) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 112155286749212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787605) (lf 918836586618650682) (lf 14832787605) (lf 14832787605)) (node (lf 2072821) (lf 972878683977744396) (lf 2072821) (lf 2072821))) (node (node (lf 837756402512576650) (lf 86870344810526) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 8486276979910565527582) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034767) (lf 126451891093600) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099734106302) (lf 990882087907393556) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3424567) (lf 972878685588357156) (lf 1597587)) (node (lf 127005338443943) (lf 112159246516300) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 918828890037256236) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 124807187562532) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3424613) (lf 140750777417798) (lf 42334217805837)) (node (lf 103915728511117) (lf 963857187447488540) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300559) (lf 138546787041332) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248919761) (lf 1022435876628267088) (lf 17248919761) (lf 17248919761))) (node (node (lf 83417800140907063963435012) (lf 3624108039) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 1035930175722176540) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 1035930175722487866) (lf 1761367) (lf 1761367)) (node (lf 139654554501334) (lf 999920072951316492) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 17044242358287) (lf 94561490010117) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672815) (lf 837756398149779486) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418591) (lf 138001326899212) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 140750106034196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3391811) (lf 140749837746214) (lf 581639)) (node (lf 11879653543) (lf 1026938371710943318) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 1135001672419639340) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 103365904982064) (lf 1958115) (lf 1958115))) (node (node (lf 81605370651179753903570950) (lf 3391859) (lf 999903583498125374) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 94564442800156) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 102261024309302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958515) (lf 6493893502061884063756) (lf 958515) (lf 958515))) (node (node (lf 963857191810515078) (lf 9060483100) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515672) (lf 1144027563506122780) (lf 1515672) (lf 1515672)) (node (lf 122610110881943) (lf 1144026463994839116) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 1153003977508569102) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 999886538786652302) (lf 95661135872007) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5570601027) (lf 9298086841542593069086) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 846766899965755414) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3440975) (lf 855787295105073200) (lf 1646727)) (node (lf 3959808043) (lf 126452763508832) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 7896044228741662457902) (lf 114912724082885) (lf 114912724082885)) (node (lf 2072813) (lf 15235514552) (lf 2072813) (lf 2072813))) (node (node (lf 5435957263) (lf 3416479) (lf 140752388063326) (lf 5435957263)) (node (lf 96218744414351) (lf 95665565057052) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 6443188278) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 990876589812301836) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 139646432673797) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 8053850140) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 1035945568885276758) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 999900281876234254) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 117656670355508) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 1144001175227203614) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229124) (lf 1022435872601735188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 8191291199919214952470) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 120958896783386) (lf 1138821)) (node (lf 1026915284114751620) (lf 918836587491065914) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 1035922479140749356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 103364428587034) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3473755) (lf 118759873773656) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 1135033558861054054) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 1135002771931267118) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 17181728956) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 94560953008133) (lf 999920077514719312) (lf 10134659219)) (node (lf 11879702697) (lf 6442893340) (lf 11879702697) (lf 11879702697)) (node (lf 16443449541) (lf 927843784262795322) (lf 16443449541) (lf 16443449541)) (node (lf 8121147495) (lf 855787292689154060) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 1026907583170199557) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228309039) (lf 7895990176750040891422) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701911) (lf 1144052852273938528) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067261) (lf 990888684977258516) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 106501) (lf 3391803) (lf 855787294299766820) (lf 106501)) (node (lf 1035920284480454790) (lf 963883578881130574) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 963864884700430380) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 140752723410980) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3424615) (lf 140751448506448) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 1035914782559158300) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606508239) (lf 117653784674356) (lf 131406606508239) (lf 131406606508239)) (node (lf 17248886961) (lf 140752723771472) (lf 17248886961) (lf 17248886961))) (node (node (lf 1237015) (lf 102263641554972) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703204) (lf 963882476215304220) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 65427317923927) (lf 1135009369001230394) (lf 65427317923927) (lf 65427317923927)) (node (lf 1693419988264583272) (lf 5682263785514463297550) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 52228882882575) (lf 837764097616855084) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866543) (lf 9371783745845017919518) (lf 140200551866543) (lf 140200551866543)) (node (lf 122609976598687) (lf 1022435872064864268) (lf 122609976598687) (lf 122609976598687)) (node (lf 3326217) (lf 990900779605344276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3260741) (lf 1153025969352065062) (lf 1630343)) (node (lf 12416524453) (lf 117656804851798) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 95661135921198) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 124809335144496) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 3539315) (lf 1044942878306795588) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 1135001672419213340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523155985) (lf 1144016568389681206) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 126450682527749) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1035945568885194780) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 113256140849230) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 8191048001141289992206) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 253981) (lf 927837189676056622) (lf 253981) (lf 253981)) (node (lf 13624729795) (lf 8412679154799943008286) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1022439170734014478) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 855785094336987158) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646725) (lf 3211601) (lf 990896383437815856) (lf 1646725)) (node (lf 11745468587) (lf 8926462048) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 837765196256067630) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 17181376611) (lf 15906676941) (lf 15906676941))) (node (node (lf 663569) (lf 3539325) (lf 8191327250706466537534) (lf 663569)) (node (lf 131404458745999) (lf 102258474123292) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 138546787336246) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 774706006252159006) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 1135032458745249820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 9371972927815693402198) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 990906276760911886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476983971) (lf 6442876935) (lf 11476983971) (lf 11476983971)) (node (lf 15369609413) (lf 783720896652492844) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 140752723279892) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1153043560464629782) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 1153018271965249562) (lf 155653)) (node (lf 29140078338083) (lf 102263507337270) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 94561624293420) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 103364160151574) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646745) (lf 3473751) (lf 990906279042613296) (lf 1646745)) (node (lf 12550791339) (lf 139646433230853) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 927837187193028654) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 107764756799556) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 3473791) (lf 1153043563148984382) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 6442876956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 139646433230902) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 7674638245168773726220) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776339) (lf 837756401035460638) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685099180) (lf 138546787581980) (lf 12685099180) (lf 12685099180)) (node (lf 12765696389844702937114) (lf 139646433230938) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358887647) (lf 828747003763834900) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204359) (lf 3375413) (lf 999920073890840602) (lf 1204359)) (node (lf 30239724199971) (lf 1026922978548154426) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 7600896322462261133356) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1022435873004388378) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3375457) (lf 120959031246910) (lf 11476787339)) (node (lf 97318390292621) (lf 774706000279355420) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 1144009971320422446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 124809335308356) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 95666571690012) (lf 140752254074968) (lf 12013723795)) (node (lf 1466419) (lf 139646432886812) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 8412679170193105797178) (lf 16443482261) (lf 16443482261)) (node (lf 8523800631) (lf 1044938477039058956) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375596059) (lf 1035914784774340638) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 86867861471262) (lf 8523341855) (lf 8523341855)) (node (lf 52232909938767) (lf 1022401787203895308) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 140749837598740) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3350935) (lf 1153018272770555942) (lf 1220741)) (node (lf 3288670247) (lf 1026933973664432206) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 94564443177004) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 1022431475763118118) (lf 614443) (lf 614443))) (node (node (lf 918813498284261508) (lf 3441003) (lf 122060556140638) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 94561490010140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439694991) (lf 139646433181748) (lf 122609439694991) (lf 122609439694991)) (node (lf 1071986469257216176) (lf 124809469722718) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 84023517546408279848181766) (lf 113258757996572) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 963883575726948380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 1026932871938129996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 5682272792713718054926) (lf 1040507) (lf 1040507))) (node (node (lf 122606218076303) (lf 94566926254124) (lf 122606218076303) (lf 122606218076303)) (node (lf 139650796044446) (lf 918821193455861790) (lf 139650796044446) (lf 139650796044446)) (node (lf 139652943757470) (lf 1022398488803180558) (lf 139652943757470) (lf 139652943757470)) (node (lf 3162383) (lf 1153043560330412052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3227975) (lf 882806693846089776) (lf 598033)) (node (lf 8560118009301034123428) (lf 8926462042) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 927853687049044106) (lf 95663954509870) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 12617973859) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 1044949475376562256) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 918829986595848220) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632502292496) (lf 113256140750902) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 8191020978444014092300) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 8926461980) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 125351037190172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 113257751511118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224522429) (lf 7674638246268285353998) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 237593) (lf 1035923580733145134) (lf 237593) (lf 237593)) (node (lf 55530505150531) (lf 86869472395294) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 124806918995988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 1044938477710147606) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 936849887898239002) (lf 548871)) (node (lf 55528894341157) (lf 117656670355510) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1026915279751774252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 124809334931478) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3227993) (lf 140752253747248) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 1035953267547095140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629901) (lf 8486466139891008454702) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 118759873077336) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 8926265351) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 3288719401) (lf 138546787024924) (lf 3288719401) (lf 3288719401)) (node (lf 14832836819) (lf 139646433427510) (lf 14832836819) (lf 14832836819)) (node (lf 8389566517) (lf 855785093665898508) (lf 8389566517) (lf 8389566517))) (node (node (lf 102265185853586) (lf 927828393583034398) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150198956) (lf 774706000950558750) (lf 138551150198956) (lf 138551150198956)) (node (lf 16913244364) (lf 125352379449440) (lf 16913244364) (lf 16913244364)) (node (lf 140204310257855) (lf 1153006176934510612) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3522869) (lf 7010555471708161441828) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 927853682350473292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 837764096744439852) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1022408385884373028) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 140750643200068) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 837756396002066460) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 6442893364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040730801) (lf 124809335324742) (lf 16040730801) (lf 16040730801))) (node (node (lf 7748434236364146507923) (lf 9060122652) (lf 1153049062854688862) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 102260621656092) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070428668052) (lf 102262635184186) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783975) (lf 990900779068473356) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112399) (lf 1134993976442454046) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 1144001175226859550) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909873183) (lf 124806918930444) (lf 52232909873183) (lf 52232909873183)) (node (lf 3547567) (lf 120958896734228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3473729) (lf 972878685722574886) (lf 122887)) (node (lf 7046832169) (lf 117656670388310) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1026915279752134700) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 140752723427366) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3285391) (lf 140753059119208) (lf 1171471)) (node (lf 1433647) (lf 927836086473162780) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 139646433230900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 17181925596) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 6442680325) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 1035941170838618140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 112158239883340) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 7305586271203111387150) (lf 2089211) (lf 2089211))) (node (node (lf 122608365592727) (lf 1144008872278605868) (lf 122608365592727) (lf 122608365592727)) (node (lf 21475344432) (lf 8412643126002923978782) (lf 21475344432) (lf 21475344432)) (node (lf 6510338129) (lf 1022408384407977998) (lf 6510338129) (lf 6510338129)) (node (lf 3293455) (lf 990876590483390486) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3457357) (lf 999900284157935664) (lf 1187975)) (node (lf 3959791659) (lf 125353251864672) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386436) (lf 1144009971319881774) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 124807858815046) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 3219847) (lf 140751985410136) (lf 1140973581)) (node (lf 105015240155279) (lf 95663954444316) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858316945) (lf 1035945568885194806) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056439) (lf 990874390789013516) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 138547391594524) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648939) (lf 139646433181724) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 1026938369496268886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 855785093800116238) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 794641) (lf 102263507337268) (lf 794641) (lf 794641)) (node (lf 11953940561512800755716) (lf 1035914782559698974) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307766132933) (lf 1130511268542185492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277083) (lf 1153025968278323222) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3506477) (lf 855787293628678170) (lf 286739)) (node (lf 774711505958748292) (lf 8926462006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127007486173379) (lf 963864884029079596) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 1022413882771505178) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812062219) (lf 3359067) (lf 107764757495876) (lf 1812062219)) (node (lf 59926403915789) (lf 1144039658604183652) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1135002771931217966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 127555966140515) (lf 2089199) (lf 2089199))) (node (node (lf 3422740499) (lf 86870344319004) (lf 1153043563685855302) (lf 3422740499)) (node (lf 97318524526761) (lf 113254932594716) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836805) (lf 9298077849736501100602) (lf 14832836805) (lf 14832836805)) (node (lf 2007269) (lf 120958628233228) (lf 2007269) (lf 2007269))) (node (node (lf 1946378261) (lf 86870479028254) (lf 1946378261) (lf 1946378261)) (node (lf 4228341807) (lf 783713200205316126) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701915) (lf 1135033558256894048) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 990883187419037716) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3473719) (lf 120958628429860) (lf 1597603)) (node (lf 127005338427555) (lf 1026932874152804428) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 9298077842039919706156) (lf 5973352521) (lf 5973352521)) (node (lf 1007725) (lf 1022425978070679588) (lf 1007725) (lf 1007725))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 972891881070067792) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 86867458637852) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945543) (lf 102261024309300) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248919729) (lf 124809335406672) (lf 17248919729) (lf 17248919729))) (node (node (lf 10182728842672787832836) (lf 9060139036) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824099) (lf 102262634922012) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721043) (lf 102262635233338) (lf 52232775721043) (lf 52232775721043)) (node (lf 66528440295513) (lf 1044956069225103372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696870935) (lf 94566925893676) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216672799) (lf 837756398552432670) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364353055) (lf 1022421578413490188) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227913) (lf 990896381558767636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3178821) (lf 120958896881702) (lf 1171591)) (node (lf 12416524455) (lf 1026938371845161046) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1144008871808598060) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 124807187660848) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723245044590043142) (lf 3424627) (lf 1044939579771912254) (lf 81605370723245044590043142)) (node (lf 34637904994319) (lf 1026915279751708700) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 1026922976333217846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007735) (lf 828740406157099020) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 125353251864604) (lf 1253401) (lf 1253401)) (node (lf 12416516248) (lf 117653784674332) (lf 12416516248) (lf 12416516248)) (node (lf 135804250415303) (lf 963883575995449422) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756268) (lf 828747003361181710) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 999903581552459926) (lf 837765192095219717) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97322144410151951708749891) (lf 9371873817837565493278) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 7305658333195195957270) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3457359) (lf 882808892869345328) (lf 1187973)) (node (lf 3154468875) (lf 126450683084807) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301387) (lf 837765194242801710) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 122058139525214) (lf 1941709) (lf 1941709))) (node (node (lf 139277) (lf 3441021) (lf 8191246185913173721150) (lf 139277)) (node (lf 105015105904783) (lf 1135002771930857500) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 125351037190198) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 8191048000041778364428) (lf 2056419) (lf 2056419))) (node (node (lf 50029859676187) (lf 139646903238684) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 138546787385372) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 117655798022230) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 140749837549582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11208532131) (lf 8926216244) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 8486529181489698734110) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229092) (lf 124809334915092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 8191327228716233981974) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 140750106083354) (lf 1204357)) (node (lf 1026915284316102788) (lf 927843786745823290) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486430125394151096454) (lf 94566053494828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 124807187480602) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3490139) (lf 14765490360) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 1144040758115811430) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784583) (lf 1144009971320225838) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 17181925564) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 94566925828124) (lf 1044956073788506192) (lf 10403094675)) (node (lf 11879702673) (lf 125351036895260) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 927843785873408058) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 936852085981970444) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 1026907585385365534) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 783713203023888414) (lf 4228309023) (lf 4228309023)) (node (lf 53332690001951) (lf 16845865059) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249059068) (lf 1153018271562596372) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 172037) (lf 3440955) (lf 990896382632509476) (lf 172037)) (node (lf 1035923583082487942) (lf 113258623877198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 8486466138791496826924) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 1022413883576811558) (lf 909387) (lf 909387))) (node (node (lf 112709673787531) (lf 3457383) (lf 120960776077400) (lf 112709673787531)) (node (lf 130303739076749) (lf 86869471903772) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 117654187327540) (lf 122609573945487) (lf 122609573945487)) (node (lf 15638077617) (lf 120960775381080) (lf 15638077617) (lf 15638077617))) (node (node (lf 47832446984211) (lf 112159112134684) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387172460461703188) (lf 112156629106716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232775720983) (lf 1144016568390189114) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583256) (lf 828743704826249230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87421577519247) (lf 918828890909671468) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866527) (lf 7896125284738862252062) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699579551) (lf 124809334849548) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 990906277163565076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 139271) (lf 3293509) (lf 7969885243834116915238) (lf 139271)) (node (lf 15637749925) (lf 1135024762768031830) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 963865983540690990) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1044959919931719728) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 3252619) (lf 120959568150598) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 1144008871808172060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 112156226453558) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091))) (node (node (lf 204821) (lf 126452763508764) (lf 204821) (lf 204821)) (node (lf 11585104751532957909034) (lf 117655797940252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135804653068487) (lf 1135020364117262414) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719069) (lf 1153006176531857422) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509813789) (lf 95666437832750) (lf 6509813789) (lf 6509813789)) (node (lf 14161600707) (lf 8486466131094915432478) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1044959917650018318) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 120958628315158) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253521) (lf 3244369) (lf 1153025970023153712) (lf 1253521)) (node (lf 11611234467) (lf 8053850119) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 9297996778346138517550) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 17181728952) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 3359103) (lf 1153040264614051902) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 112155286732828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 125351037239350) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 846767998806310924) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 86870344499230) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 1144039658134208540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384921) (lf 125351037239386) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 990910674807488526) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013854883) (lf 125353251864628) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 6862972516317008347180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 1022401787874983958) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309861) (lf 846766900234190874) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 103366442303514) (lf 548869)) (node (lf 29140078370853) (lf 102258474139655) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 927836086473228332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1022425977131155478) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646761) (lf 3490135) (lf 1153035865627951152) (lf 1646761)) (node (lf 11745452171) (lf 139646903238752) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 9298086850338686091310) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 108864268427334) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 3506559) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 125351036878876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 1135032458745249846) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 990888684440387596) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776331) (lf 837756401169678366) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198956) (lf 139646433427484) (lf 138551150198956) (lf 138551150198956)) (node (lf 12765696388194831515674) (lf 1035953265466703962) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 846761402273316884) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335431) (lf 3391797) (lf 140752253567002) (lf 1335431)) (node (lf 56628540137507) (lf 102263507845178) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899528773) (lf 7896044227642150830124) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 124809334964250) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3408225) (lf 999903583229689918) (lf 13624270987)) (node (lf 103915460059301) (lf 783713199668314140) (lf 103915460059301) (lf 103915460059301)) (node (lf 100948774286038799349235726) (lf 102258474139700) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248936169) (lf 140752723673156) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161207443) (lf 3489890309) (lf 1153043564893814872) (lf 14161207443)) (node (lf 3691421747) (lf 918836583665713180) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691524) (lf 963872582892437562) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798679) (lf 140750105968652) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080563215) (lf 86870345056286) (lf 2080563215) (lf 2080563215)) (node (lf 34638576148527) (lf 837756396002263070) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1022407284762116108) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 855787293226024980) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3375425) (lf 103366442401830) (lf 1351813)) (node (lf 7046766631) (lf 113258624122958) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 94566053789740) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1022435873809694758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 127558114279528) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 94561624227868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439662223) (lf 126450683084852) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153052362329948336) (lf 138003609256030) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 118208171548823) (lf 117656804573212) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578646) (lf 113255738097692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 112158239834188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 6124994650483552600078) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592731) (lf 1026915281966759980) (lf 122608365592731) (lf 122608365592731)) (node (lf 1144019321196232862) (lf 9371864810638310735902) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 139652943691934) (lf 1022399588314824718) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211535) (lf 828747003898052630) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598041) (lf 3260743) (lf 891813893100847152) (lf 598041)) (node (lf 1400875) (lf 138547391594586) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1035923578652377134) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 15235252408) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581174406) (lf 3473785) (lf 140751448539216) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 927837185984806940) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632502259728) (lf 117653784674358) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 1153002877862707212) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 8053293063) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 126450683035676) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002144061571222) (lf 1135020364117311566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 990888684574605326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 237585) (lf 95666438078510) (lf 237585) (lf 237585)) (node (lf 11953832472922519257092) (lf 1134993975838195742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280644) (lf 103364025933844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162395) (lf 140750106050582) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 120958628347930) (lf 155659)) (node (lf 88255274378863047984037892) (lf 8926265398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 837764092583657516) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 1022439171270885398) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3277145) (lf 1153043562209460272) (lf 1812045835)) (node (lf 1417261) (lf 1035953267681312868) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 963865985822670894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 14765490275) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 125353386082309) (lf 999920076709412932) (lf 1812111379)) (node (lf 3288703017) (lf 139646432870428) (lf 3288703017) (lf 3288703017)) (node (lf 14564352197) (lf 7896125300132025040954) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 891813890684928012) (lf 7852564533) (lf 7852564533))) (node (node (lf 102265185853578) (lf 927828393717252126) (lf 102265185853578) (lf 102265185853578)) (node (lf 16912982188) (lf 7895981169550786134046) (lf 16912982188) (lf 16912982188)) (node (lf 1826911) (lf 1135032458745249888) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 846766899831537684) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3359031) (lf 1153018272636338212) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 112159112249420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 9297996777246626889772) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 124806919127076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 3514795) (lf 972886383511928902) (lf 1155085)) (node (lf 97318390243469) (lf 918821190502694940) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 125351036895284) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248919785) (lf 1022439174492110918) (lf 17248919785) (lf 17248919785))) (node (node (lf 1220629) (lf 3624108037) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 102261024309276) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269451923604) (lf 1135009369000984634) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783959) (lf 990906276626694156) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375596047) (lf 1144001175697211422) (lf 6375596047) (lf 6375596047)) (node (lf 69823216705583) (lf 7600896314765679738910) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 103363489062924) (lf 69825364451359) (lf 69825364451359)) (node (lf 3383707) (lf 999902481302142996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3522881) (lf 120958628446246) (lf 188423)) (node (lf 10920940892388331929636) (lf 117656670437462) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663051) (lf 1035922479141093420) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 101166881726512) (lf 1941707) (lf 1941707))) (node (node (lf 43433863667727) (lf 3482023) (lf 882809993186279486) (lf 43433863667727)) (node (lf 26941189349415) (lf 963864884028997660) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 963872580610506806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 1044959923018727518) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 8926265372) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416516248) (lf 113257751363612) (lf 12416516248) (lf 12416516248)) (node (lf 122610110881991) (lf 1135019264605683788) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 990874390923231246) (lf 2056379) (lf 2056379))) (node (node (lf 122608365592719) (lf 95666437521454) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 8486430102297896402974) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 1022413881966198798) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 8191048005539336503318) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3490125) (lf 1044936280431722544) (lf 1253511)) (node (lf 3020251147) (lf 125353386082400) (lf 3020251147) (lf 3020251147)) (node (lf 12249124497688531386380) (lf 7527109347266800336942) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 124808529903696) (lf 7315497005) (lf 7315497005))) (node (node (lf 139279) (lf 3375485) (lf 122060556173406) (lf 139279)) (node (lf 131404458762415) (lf 1026916379263352860) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448521) (lf 117655797940278) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 972878684850667668) (lf 138546786828295) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648923) (lf 125351037239324) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1144031961552732246) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 972878684111962126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10625756948515482959888) (lf 112159112134708) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 13758931139) (lf 86869472444446) (lf 13758931139) (lf 13758931139)) (node (lf 134705812644005) (lf 1022425976996937748) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522845) (lf 990900779739562006) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 936852086921494554) (lf 548883)) (node (lf 8412490009117514285188) (lf 138547391594550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 94564040228908) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 101165405331482) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5033287691) (lf 3391835) (lf 108864269123654) (lf 5033287691)) (node (lf 11068262641749675245580) (lf 1144039658738401380) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 1035923578652721198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 127558584074344) (lf 1958095) (lf 1958095))) (node (node (lf 5570224147) (lf 86863432089607) (lf 8560262142076933308496) (lf 5570224147)) (node (lf 97318524526737) (lf 117653515976732) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443482329) (lf 7896134307331279798330) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 999900281742016524) (lf 2023543) (lf 2023543))) (node (node (lf 1946378253) (lf 86870344859678) (lf 1946378253) (lf 1946378253)) (node (lf 4228341791) (lf 6862972508620426952734) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034719) (lf 138546787582048) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881521099197104318) (lf 828759098391920660) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 1044936279626416164) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 112159112495180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047094345) (lf 927836087681400876) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 124809335046180) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 120960239206480) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 86867861291036) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 112156629106740) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906513073) (lf 1022439175163199568) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268876947) (lf 102258473926661) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 1135009369000722460) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 1135009369001033786) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077785) (lf 140752253452300) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 52228882915351) (lf 94561490010119) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216607263) (lf 837756400163045406) (lf 69823216607263) (lf 69823216607263)) (node (lf 105785658228184424395685918) (lf 1022425976460066828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260681) (lf 8191210134026410508308) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3195205) (lf 990896382766727206) (lf 1237127)) (node (lf 15637749927) (lf 1035945571099918422) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 9298194935630231552044) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 1022431476434206768) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 3473779) (lf 140750240579646) (lf 113810124972175)) (node (lf 34637770711055) (lf 1035922479140667420) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 102262634922038) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7674485122781442850828) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 125351036682247) (lf 1677910037) (lf 1677910037)) (node (lf 12416516248) (lf 117654187327516) (lf 12416516248) (lf 12416516248)) (node (lf 119311441649815) (lf 963883576398102606) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598884980) (lf 846761401870663694) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 999903581552459918) (lf 837765192095219719) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13356277955) (lf 963857187716382750) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 1022435872199081998) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 1153018271696814102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3490127) (lf 120958896963632) (lf 1253509)) (node (lf 3959775267) (lf 126452897726560) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 837765194645454894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 122058139721822) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 3473789) (lf 990906279982137406) (lf 5435957261)) (node (lf 105015105872015) (lf 1144009971319816220) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 126450683035702) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 1153006176397639692) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 139646432673799) (lf 32437539397651) (lf 32437539397651)) (node (lf 102816351084699) (lf 139646433230876) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792317210438467608) (lf 1135024762163822678) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529118) (lf 140750105985038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476967587) (lf 6442876933) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 9371972897029367824414) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 1022439171136667668) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 999920073622405142) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 990896381961420826) (lf 1335429)) (node (lf 1368103) (lf 963872583764852794) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1135001672419295276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 138001327013914) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3539291) (lf 122058408656990) (lf 11476770955)) (node (lf 11068532859376786243596) (lf 138547391594616) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523106831) (lf 9298194936729743179822) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 124809335259198) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 94560953008135) (lf 140752254009424) (lf 12013707411)) (node (lf 11879686313) (lf 126450682740764) (lf 11879686313) (lf 11879686313)) (node (lf 16443449493) (lf 9298086856935755857978) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 972880883000999948) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 1026907583170199559) (lf 2080595991) (lf 2080595991)) (node (lf 8523341879) (lf 8486285987109820284958) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701903) (lf 1022395190134030348) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 103366442254356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3473723) (lf 990900780679086116) (lf 303109)) (node (lf 1035923583015338118) (lf 113258758094926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 963864886311043116) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 124806919143462) (lf 909355) (lf 909355))) (node (node (lf 112711552835723) (lf 3539303) (lf 999917876880851032) (lf 112711552835723)) (node (lf 130304812884109) (lf 1134993975837704220) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 117655797940276) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248690353) (lf 1022439175700070488) (lf 17248690353) (lf 17248690353))) (node (node (lf 47832447049751) (lf 112159246352412) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716796102272647188) (lf 1035940071326973980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 927853679867445324) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264484952) (lf 846758103335731214) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 105014032031895) (lf 927836090164428844) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 918821191845249054) (lf 140200551768223) (lf 140200551768223)) (node (lf 140202699514015) (lf 1022439170599796748) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244301) (lf 999920073488187412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335877) (lf 3342661) (lf 8191327237512327004198) (lf 335877)) (node (lf 12416589993) (lf 8926265434) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 95663954493486) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 140749300326448) (lf 1663147) (lf 1663147))) (node (node (lf 113811198828687) (lf 3375481) (lf 972891881338503248) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 95661001654300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502292552) (lf 112156629106742) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 811059) (lf 846758103201513484) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 126450682527751) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909018) (lf 1135024762163740700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122609976533143) (lf 1144027563506221134) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224719037) (lf 828753600431046670) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 253977) (lf 95666437881902) (lf 253977) (lf 253977)) (node (lf 14161633475) (lf 963857189729648670) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 140752723230734) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 999900282413105174) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384593) (lf 3342673) (lf 990899681972748336) (lf 1384593)) (node (lf 12550774955) (lf 9060679776) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 9371783754641110941742) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 17181376635) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 3383707) (lf 999920076306759742) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 113254932578332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 126450683084854) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 990883186882166796) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 86870478716958) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 126451891093532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311374549144) (lf 126450683084890) (lf 119311374549144) (lf 119311374549144)) (node (lf 115457101795695841518534718) (lf 999920073085534222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013887651) (lf 8926462004) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1022407285433204758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 828759098794573850) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 855785094605422618) (lf 90119)) (node (lf 55528357437477) (lf 112159112134710) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 963864884029063212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1022431474689376278) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7379454317793767374980) (lf 3178841) (lf 990910677089189936) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 139646433230855) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 963865984212058158) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 114361826566224) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 3539327) (lf 7969930296323065118788) (lf 14027202705)) (node (lf 1450033) (lf 126450682724380) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1135033558256894006) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 1153018271025725452) (lf 8121131061) (lf 8121131061))) (node (node (lf 837756402512576650) (lf 918821194328277022) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16912982202) (lf 1144052852273938460) (lf 16912982202) (lf 16912982202)) (node (lf 104576584825607806998102042) (lf 1144039658134208602) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 990876590349172756) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597575) (lf 3424565) (lf 828759099465662500) (lf 1597575)) (node (lf 56628540203047) (lf 1135009369605242938) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 837764095133827116) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 1022439171539320858) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3440993) (lf 140750240546878) (lf 11476885643)) (node (lf 95119232770189) (lf 86864908501020) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 113254932594740) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248936145) (lf 1022431477910601798) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013756563) (lf 8925904924) (lf 140752388325470) (lf 12013756563)) (node (lf 3959857203) (lf 927843783054671900) (lf 3959857203) (lf 3959857203)) (node (lf 990910679371776148) (lf 9298122885732774887482) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798647) (lf 990896381021896716) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 86870479274014) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 86867861487646) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938719) (lf 1022408384273760268) (lf 52232909938719) (lf 52232909938719)) (node (lf 3416479) (lf 936852086518841364) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3408193) (lf 855785095410728998) (lf 1613957)) (node (lf 3288670245) (lf 1135020364721520718) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1135001672419590188) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 124809335062566) (lf 1958125) (lf 1958125))) (node (node (lf 918828891447050372) (lf 3506539) (lf 17181671608) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 837764092583575580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 8053850164) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153052362061512880) (lf 127558584336488) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 118208171532435) (lf 8926216220) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437512780695877238806) (lf 113256140750876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110882003) (lf 1026932871938179148) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007675) (lf 828744804337893390) (lf 1007675) (lf 1007675))) (node (node (lf 105014031999119) (lf 94566926450732) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 927828390697353246) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690018385) (lf 1022401787338113038) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 846761402407534614) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3342663) (lf 936849889374634032) (lf 598057)) (node (lf 3154485291) (lf 139647037456474) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 95665565122606) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 124807321944126) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574514024582) (lf 3539321) (lf 120960776110168) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 963865983540641820) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632368042000) (lf 117654187327542) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007251) (lf 828744804203675660) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 9060679708) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 8053800988) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076770979996205891734) (lf 1144027563506270286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104127525053) (lf 1153018271159943182) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 794653) (lf 1144009971790233646) (lf 794653) (lf 794653)) (node (lf 97926681079912863791333380) (lf 1144001175227154462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 124807187431444) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195163) (lf 990896381692985366) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 999900282681540634) (lf 286731)) (node (lf 88255274414891845003001860) (lf 9060483126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 918828887084285996) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 1044959918186889238) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885787659) (lf 3293529) (lf 1153049059767681072) (lf 2885787659)) (node (lf 24741897609229) (lf 125353252028516) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9298122879135705120814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 15235514556) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 126452897726469) (lf 8191327255104513048646) (lf 5570207763)) (node (lf 3288702993) (lf 102258474139676) (lf 3288702993) (lf 3288702993)) (node (lf 14832787653) (lf 918836585008037946) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 936849886958714892) (lf 16980549861) (lf 16980549861))) (node (node (lf 102264984453258) (lf 963857190736281630) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 774706003769131038) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1144039658134208608) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106334) (lf 7231862348601457147924) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3408183) (lf 103366442385444) (lf 1335443)) (node (lf 96218610196643) (lf 112159112298572) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 918828888426643500) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 103365099675684) (lf 909421) (lf 909421))) (node (node (lf 24740957888523) (lf 3391845) (lf 120959568117830) (lf 24740957888523)) (node (lf 130304007577765) (lf 927828389891653660) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945547) (lf 126450682740788) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906709713) (lf 1044959921408114758) (lf 15906709713) (lf 15906709713))) (node (node (lf 29139004465171) (lf 8925921308) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405347) (lf 1026922976333217820) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269854576788) (lf 1026922976333529146) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577781975) (lf 1153035863212032012) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 1144001175831429150) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 7896044219945569435678) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418639) (lf 124807187365900) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 1044938477575929876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3547567) (lf 1044936279760633894) (lf 319495)) (node (lf 11342766245) (lf 117656804655190) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 94566053838892) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 124806919225392) (lf 1941675) (lf 1941675))) (node (node (lf 81604190059559036492267526) (lf 3359091) (lf 120959031279678) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 94564040146972) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 102260621656118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958547) (lf 140753059471464) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 6442680327) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515688) (lf 1135020364117164060) (lf 1515688) (lf 1515688)) (node (lf 135804653084887) (lf 1144026463994642508) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072701) (lf 8191029986742780477454) (lf 2072701) (lf 2072701))) (node (node (lf 855771350710796430) (lf 95666437537838) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4765294659) (lf 927828392710619166) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 103363623280654) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178773) (lf 1153006177068728342) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3359055) (lf 140749837828144) (lf 1384583)) (node (lf 3154468899) (lf 126450683084805) (lf 3154468899) (lf 3154468899)) (node (lf 12249124496039062568972) (lf 7600896323561772761134) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941733) (lf 124809066774616) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 3391869) (lf 17181671612) (lf 3288473615)) (node (lf 131403519221903) (lf 1035923578652311580) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 1135024762163740726) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 846761401736445964) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 138547525812252) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 126450683084828) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 1026938369496318038) (lf 66526963769431) (lf 66526963769431)) (node (lf 9335178535360133824700) (lf 120958628249614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2617548835) (lf 113258623778868) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1134993975838244894) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1022431474555158548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 8191246163922941165590) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 972880883940524058) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 139646903238710) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 94564442882092) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 124806919045146) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885902347) (lf 3440987) (lf 114361827262544) (lf 2885902347)) (node (lf 11068532859376786292772) (lf 126452763656294) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 95665565466670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958063) (lf 17181409379) (lf 1958063) (lf 1958063))) (node (node (lf 3422773267) (lf 86870478536732) (lf 1153040265822011472) (lf 3422773267)) (node (lf 11879702701) (lf 6040240156) (lf 11879702701) (lf 11879702701)) (node (lf 14832836757) (lf 927843783860142138) (lf 14832836757) (lf 14832836757)) (node (lf 8523817079) (lf 140749837533196) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946329101) (lf 86870479077406) (lf 1946329101) (lf 1946329101)) (node (lf 8523341883) (lf 7527055295275178770462) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001999) (lf 139646433427552) (lf 53332690001999) (lf 53332690001999)) (node (lf 9408965512754617893054) (lf 846773496901402644) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3359035) (lf 140749837729828) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1144026464464650316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 963864884297777196) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1044959919126413348) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 999913478834339920) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1026907583170199580) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 113256140750900) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248886993) (lf 1044959922079203408) (lf 17248886993) (lf 17248886993))) (node (node (lf 83572884127876) (lf 102258473926663) (lf 83572884127876) (lf 83572884127876)) (node (lf 102266595197074) (lf 1144016568389681180) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232775721031) (lf 1144016568389992506) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 1153043559793541132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636696838159) (lf 94566925910060) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911243935) (lf 9297996769550045495326) (lf 105015911243935) (lf 105015911243935)) (node (lf 140202699579599) (lf 1022431474018287628) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293449) (lf 1153025968144105492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3227973) (lf 8191210143922015158310) (lf 1368199)) (node (lf 11879653541) (lf 117656670634070) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 1135001672419835948) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 1022435874480783408) (lf 1859787) (lf 1859787))) (node (node (lf 113811198713999) (lf 3506547) (lf 972885284268736580) (lf 113811198713999)) (node (lf 61026049777679) (lf 94566053412892) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 1135009369000722486) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 990869992742436876) (lf 974931) (lf 974931))) (node (node (lf 204823) (lf 125353386082332) (lf 204823) (lf 204823)) (node (lf 12416516248) (lf 1026938369496236060) (lf 12416516248) (lf 12416516248)) (node (lf 135804250415255) (lf 9371909873022863589454) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598884972) (lf 7010456380421731205134) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 999903581552427150) (lf 918829990421299246) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13624713411) (lf 963857188119035934) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 124809334865934) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 103366442270742) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3178833) (lf 140750106263600) (lf 1384581)) (node (lf 3959775243) (lf 8053850117) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 8486340039101441851438) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 127558584041576) (lf 16980484325) (lf 16980484325))) (node (node (lf 401425) (lf 3506557) (lf 990910678028714046) (lf 401425)) (node (lf 131403384938639) (lf 3624304668) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 8053801014) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 828752500785184780) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 139647037456412) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 125352379449372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987383320) (lf 1144031961552781398) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 990896381156114446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 8926265396) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 1144001175227400222) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 1044959918052671508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 140752253534230) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 1153025968546758682) (lf 1597573)) (node (lf 30239724216359) (lf 102261024309253) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093574) (lf 1144008871808253996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 1022425977399590938) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3162463) (lf 17181409464) (lf 13624254603)) (node (lf 97318390292645) (lf 139646903238776) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 9371981913024715604014) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 1044959920871243838) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 94567060045852) (lf 1153043564356943952) (lf 14161191059)) (node (lf 11879686289) (lf 8053506076) (lf 11879686289) (lf 11879686289)) (node (lf 16443482309) (lf 963872580879171642) (lf 16443482309) (lf 16443482309)) (node (lf 8523800679) (lf 120958896668684) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595983) (lf 1026907585519583262) (lf 2080595983) (lf 2080595983)) (node (lf 4228243487) (lf 837756396002246686) (lf 4228243487) (lf 4228243487)) (node (lf 53332689936415) (lf 1022398488668962828) (lf 53332689936415) (lf 53332689936415)) (node (lf 3195139) (lf 855785094202769428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3506491) (lf 828759099599880230) (lf 565253)) (node (lf 1384489) (lf 113258623926350) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 9298122878036193493036) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 103365233893414) (lf 811083) (lf 811083))) (node (node (lf 112711552868493) (lf 3359083) (lf 1044953873154637912) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 1144001175226662940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439695047) (lf 1144031961552699444) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153052362330144976) (lf 1044959922616074328) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 84022336846697872777953286) (lf 113258623778844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387172460461588500) (lf 112158239719452) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641470487) (lf 963882476886474828) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693419988130267224) (lf 990873291411587086) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 122606218076311) (lf 963864887183458348) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015844126878) (lf 8412634118803669221406) (lf 105015844126878) (lf 105015844126878)) (node (lf 139652943757518) (lf 1044959917515800588) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260685) (lf 1044956069761974292) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3162439) (lf 103366442483760) (lf 204817)) (node (lf 15637815465) (lf 9060483162) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 837765192095285294) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 140749300523056) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 120960239239248) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 95661135872028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 112158239719478) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 729113) (lf 126452897726492) (lf 729113) (lf 729113)) (node (lf 11585104751532957843482) (lf 1144031961552699420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135804653068439) (lf 1026933971449806926) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304224653533) (lf 990883187016384526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 253969) (lf 95666572099630) (lf 253969) (lf 253969)) (node (lf 8338874188302428700867) (lf 9371909846634584522782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1022399588717477908) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 140749837615126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3162451) (lf 1153029268558086192) (lf 1646737)) (node (lf 11611234443) (lf 138547391594592) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 918829987938271278) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 104466221916222) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 3408255) (lf 1044956072580546622) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 117653515960348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12470404365078690807826) (lf 8053850166) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056518695862450) (lf 828759097855049740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 86870344515614) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 1135033558256893980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002698) (lf 8053850202) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358953183) (lf 828744804740546580) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8338730055520019054755) (lf 138547391594548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43435608825923) (lf 783720901215895596) (lf 43435608825923) (lf 43435608825923)) (node (lf 108203214782563847118798918) (lf 1022408384944848918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 846773497304055834) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p39139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc3dac0690f6a223293fd27f0f654a06445927f91b621ea93ec05306092a565498a95010d49ee0808086a26f44dc1e5489b82d6021a0c6c7210b4a13e42c0889b115a20fc482835f0c7a1df20c5c18d0052062a8e7c68d0e42473a93cc26b06bd49de18b92758d2e0c02297c35f24da161a293c5270dce14ba939c66b0ead49c619a833323e5480e3a586a1240549be3a2832d02f2457c2c0926d9082213c44e526b8e961cac34c8790a4d31d1c1d49184a48349043c8488191c62202933c107010d460e3a38177230549964278840a4c720cc45dc8cd1175474632291d11079472e3a383a9239523ee18482dc8eef23ec41b87430eee1b641ad5261a2e623b28c0c7470722472a89dc747072a05e489d835d0c86460292fc4f90b1e15fa92ec74702f216542c1513b872a44ea92dc6fb0cbd49663a6876b0dd20dda8eac5d323a9495e38f86850ee9495607f80e0a4a7100c2ff51eb915647aa928c25d06ad493e27484cca49b111404347e591d21f92925c7b500d1492627c8544a48f1d341dc87948f5b1eb440552458ce61afa921d1cd0ee949063788376a47f1a5c36248c5918a191291ec6930f1d48ee34b82fca4731cb43c748ef8806444a3d3c7a711dd47363a288fb11fe1eb43d388ed112a473431a8756a3c71d14228866923c548de141865ea46b1d3414183b90d421e5c378837ea4671164918c0dd099d48be1fc848ca45b14042b2522b8dd21bf429452298e9a0a0c1dc86a106ee1bc43cb522791fa224a8f5c7450b06160431d91ea8ef71d0c3bd52258d161dea911c6930f2945b647788f1108d21be8b6886ea30b1c8c3bc48ab8e8223ec47f87ad0f4e23b444a91848f531ea445552218242062290fc12102a14876338865ea4371c4429452198ec6440a909d213198d485e2818505006948563a683bb0f2d484e0f38b088ad31d341dd86930f2d158e2b486ef0ac5484634687430e460ec43bb520f8d2a197a906c46108be00d23a8c7430ea24764905c7430e3e1a143bb46038ba6180a904c5db0d36105c3978616a40f11648f252058f321e42901c3b90f21480612a824f0be547fe2ed85df046d22fe3d688bf0c89230632282db118223c440b51418bb21ba48a0918d04aa17ca8fec7a9113547ee33491f98b521d0c8fb875111da1eb444988fb109947de2d484530d161d0c36586cf0eea45ac2bf51f591e222528f9c45d08b600d28b5d16b112947c6231803103110f7605483dd025200d28f7c3810cfe0b028f6c8b9120147ae36b8774a3d317742ef8034a3cf1c842d7877490d7233443551e58d0246928f1c8ff0f4e225447d87ad11da1d44367857ea3c31d0c3bb4fb78bb21c3c33b85f29e533edc0cb8f28a3bf037414183b7060147761418300a3b7176433d91a4a3b3471c47d48b991c622e28ebc27105b50d461a88644a3ab100c30151d39176233444151d1919a23128e7c74504e20eb40bb9165a2ca1df28e6c7450afe1b3c3aa51cb865a0d6a3bac7430ee9472644991c791fa23b28e2c7430efa471416f4819919a20628e2c819119a240a8e1c057046a1a748c647b591961ed28e0c3d5083546fe022824f03e6085a8dec05704a20b9c11a40c180820ac406051bb8fa246e647587f0823f047c08e86fe80bb018402e808d016546de34b80c9018219cc04f82850cbd46d637886fd0ac1151e2a3854f0dfd46ce0218167010d466e305843f233518362ed860d0cbd46c60f98214a35f094412782c0a35b12fc1ec8418a35707e414551a7a34e46a420f841d09660f5424651a9887210ec24651a7897e10828d2c74d04fa197a8d1c16b0896467a8d0c69b08b2197a8ccc2792331466e02b919aa33f015c1298086a33b046c0b38136a33708e4019841c8ab3156c2ac86fea3331a7417f519780b210fc04351958082464e08d8136a3230da40c3518f808203023fcc8eb0ff14636127805703e608e28c5c2e72313015c128823a90bf23a442f47598f5a23b43ac51878e8220dc41f87ad0f5223b444d91858b02160c36786350eb1460e1b091818dbe16128bfc27d058e0b041be809b0206030a8bec7490cee1c3c3b5517b8892021a8bcc6310eb245de47687ad106e233c1ad86410dc118c631886370dc20d6c46988e31075231e43686450f52231a8bac6a309a545ce47e8836a2e31d0c196872306c645543bb516fa2ba173a8b6c8fd114545ae3d388fea2d3135c227846ca2cf104401a429b8cda0a6a8b2d15506bd453e2e8870d0cce453a8b1c1d305d607422f8c5d90be145863ee88db0f8d21363a1868b08a61dd436b857e8f571eac426515f82f20d8a8aed1351145456e2ec83f90bed4566385866b0ea5455e3a19156a2a71d0c8a951578ef21dec365862f0ea5454e8a987ad11da1d5436586d10ef20d748aac8ff107323c441c51538e8620dc47d835d0db21de214dc0b105354546193835aa29f082c2f4514d89ae173a8a5c743112622543d687a711da23fc3a8862f0ee945263a1877911fe1e9c44a84510cda451c36d857ea28f1d0c34682670eee451632288ff06a323c4460434f86a202041a751438e0619a43a95141866608e289fc56f0e3644f6383873aa2771d140bc835ea2730c2434683a107961ddc89bc845226b23f447d51338e221dba898c7a9120910861ec8420a25f165c2278403094544b6138826b17fd) (ReplayFast.packedGroup 6 0x34a115c04f045508b6027822c8453013c11443eb807e0faa099c03b0265101e028840688130144204440580a21012205c05108151de63a187788c03174c30043d391e20f4a406c8f11019228647888ae8f7323f43dc486591fa22d2416c8fd1059005e465801690b3232c42c48039196200a3dfc8cb0f7d207e465881e8f93232c3e44863919621923d0c8db0f41215e46d88569003236c40047dd91b61f723e9c8db0fa5213e46d8862906b213c41a482b909e20aa40ac84f10291fb642787ec910b22b4442486d915a21b244fc8cd1189217647188e0904f238c413484390862172448c843112121f6421887c90cf210c433482191422082402c8a110091fee45087fa8f3f23ac3cf485591d621523f3c8eb0fcd13fe47484fe8f3b23a43ce487f91d2227a3fec8e90ff91b8646c86e090a3235c370480991aa1b823dcc8cf0dc1191646486448f6f230c32244ff90fe13fa1e9c85107a50936404824c80d31ee403447b18f6e01a23d7c7b100d11e8e3d78068802f1e8c00b47a58f4a005a3d0c7a1002d1e7e3cf8016a2cb0eb4346874302ee09c48b248958b5a0ebc0bc835d0dbe1d0c1af86430db218f43be88ff11e222542c352258e8648921adc74706b50d8e3a3836286bb1d1c1ae43618e8e0d823abc7410ead450e3a091428efb1d0c3be45838e8a160a2c3c7450b0d15fe3a2857e8b031d142c045858e8a16122f3c5d10bcd17a62e885e8a61f0164987531180b24c42986c05326194b1e33a92c6a52b015494a52b38e964aca92ac05324a94abe2ed92aea5eb13a497a52eb8ce64baa93bc27924ed488e3a59222a47b1d2c91e52478d42491a91cc74b2471470e12791c28183040c06051338e9244ca900c5d92401470602c91c0a3df09f48f751df8d46477a90fc055243d479e34591e6a35b01648d651b1849e46c28cec0432339466e12a919aa327010c8c9519582ce465211ac057046908de02b82368473015c11c423d80ae08f220ec0590839106e02c841a8833016420c441f80b2107a210c05908411e4e3a587928f231d2c3c847958e961e523c7c74b0f1d1e5e3a587968477015c11d4215808a08521bfc74d06fd031e02080c68187010406141ff8bbe07fa1efc5dd07bd04de021813681c7014c07140e780a6039a30bc5db0c2d052e02a814a829b01540a6415180aa05420a7c055029d039602980e481bf014c06f40e180a60382062c0410189032602080c8829301540a445f38bb217ca30ac5db0c29184e2ed86128c23176c3084213808a084a10dc0450435085e02282168433011410c43fb808e0fea1bbc74d06ed0de63a6837886f71d341bd437d8e9a0df28acc74122b117d62ec85f48bef17642fb476f8e921dba3b6c7490ed91dae3a4876a8ed31d243b4531380a64c4a95fc675257d47fe02b91fe8f3b1e7400b532381f6109c93f532181be4c7e051931d814a197a98dc51321154c6620e85dd07b61bfa055c6ff025602aa98bc65905120a1c37f90eb8a0e142401a50e5a1ca173487540ab8cb2195c05591e8a62b00c40148462a26312bc27a48758e861a2c254877d226221d2989c10109624c32988c4ad261f0f6420d530d814a0382985c05300ae0bfa984c66704160a5a983c0590ac54c16344871f0ef94c0e2ef8659042e0b0a980c44f09ae12a2963c31f258d4bfe80181951e0d4bf67d1819320214bee280852aa5f316742c98d5a9f673c9c0cb8fb29de3064c0cb8ef0a5ef05ac1a644d18d2a134297ac69525e7116426752f19f7a065c79852ef8042008c0c452eda5da07640f08b72a5db2fbc0f38abca5d71a5427486c4a58f1a5427786c49083210442792c68eb31d043ac52e98806444241bc5d30d121c9c11386008eef1d043bb47ad8f5a20da973c7090cc61d4e3a08752a5cb09f416152e386720a5c970c8291023233440852df873a26da96ec83111e54b6e1ce83a1139d4b663f2817ea5af0e743a85047844e411a96ac27123011d563a08754a2a309c48a852d38542197a8e3c6910d81434e27c85a50b011dde3a991c70eed433686690d290e7233443950cd8bc64332968c5a50ee94b3e0c981971ddd1d663ac8836a59b23e43d583ca8a93152437f52c384164b0a965c32706714b2619b86fea58f241c90552c5a4c64af2961c6670ba21c3419285e7067222ce45988cd10514b061359180a57f0104022831704f20b0a95ec32506854aee32a86c4a573206441e52b78482392294dd29b00d14ad617282eb06fd02e6034929b01714ace3498790a563010402286c10caa0b0a957c6910c254ab681b85e321554aae2dd923ca55345cc4224893912623f445185cea54f233445952a58e961d3417583c4a5471a142ff47b391b61ecc034527f89ca49fc03448b19162238c47952a1910e1f6647487d8a53f22ec44c48d191e22344370528983da4a243ee529d91121f4647587d0a5374a143d85299821605026abd2990b1e16442c98d56a5334a646b385a31aed4a662d285a91aa916be6ac85af1ad14a5e6b685971ab9354e2cc859d1aa54a560b28148a37336646c085a51ae91eee8dc87baa5270c9c1968cb0a5230d14480883191c620c2947c70d11a7238c46986e0904b23c4412488b91b6222a946c7ef0f8723a43e1528b91164a2646d87f2a50f21e4942c8eb0f7535ae2c98d6a94db29ac5368086a507)) (q (ReplayFast.packedGroup 6 0x202645d8808824f049c37f549f821604caa4ec6ff293707dc10b54998aaa15f2a4bc5ed042d52561278234a92715540a646af8e261abc2fb54918966157420c548f8136030aa46c0a70311522e04580d1016a522694287c4a90f01ec2be44a7884a10b42535485813203f407054838daa1b74a40d1e128ff45541ad547d813a04140615457a1d6515c2b0814722cd51ee12b8216a88b4834a225479864a0ce29f2c59327c951de0d2815728c604443e387dd0281083e0f7820f045a17842fc862ca49b011c92654758866173407c927e9bd700ec01f8deaa8e70f0406e83c2a8e316949cb50e98e3615bc2c78542a1bb43a42e590dca8df16642d28d7aa8db18bc8f0546b8f7223728c2c729065a4612a34c8b10bc9519e36c835aa8cb044409f546381260342271c5890f35137626e806309c551862198eb6a54b03fc17592a52305517e041808506a9517603e807b06ad516e38c87030e72239446f88bb0f4e17fc3178752a107421c2e69082a8b34d743aa5457a1d61592902c439240935e642e8900855b0ab410a4d6b9af235ac6b7545585d603fc190545381060d3292dc74d05061a8c92d837ca7530df49d48378a8a309f4a269286a89f09f41bd544d8dd20df2a25c30705fd51268ec8754a88f1f443ed54458d36197aa21c09b03115106100829aa87f02840c4543d81fa0322a1dc827067550ae1cd942aa8730c949f354378492492a901c3b90506480c378837ea86b1c0c3aa47bf8f7e1f52a19c32706b950c6141837ea85f1144237542d8e2e1de2a15c13d0e52507aa14d31706ed509e1929400a50f19fc1c0876a816f4a1c05b54258cd21d5aa11c1210295508636b863b0afd507e1928344a7b70e7c13393daa83b241447b9156a83719fc3b554198e2e4fdaa0bc69b0e5e105c308541584161c342f35413876622baa08c32511a54f0e346877aa7834f049e1876aa81f1c64469540d875609c447e540b8c6e1d4aa04c2790589501e13c8300a80b09e432f540382f20d82a00c20b06714ffe35083b90f2d4ff61b686fea7f745ac2c153f9a41a197a9fbc75323b21de29fac17727994e6e34d939aa7e718fc2bf418d82ee06329f8c70b0ea54fbe0b08148a7db089c16d53eba3da20da9f4c72f0c25498e9318342a7cf174c39388d2a7cb22ac3bc50ad8d1e42b29f1c28906f54f861d3832d02f20d8c321925ca7bf1c2c3aa53dd90ba1cea9edc0cd0d1e0b729ecc151243e048c1bc53d78f7223b29ead26d0b054f4e32e82c4a7a304f43949248a79f0cb41ae53cda30e0d729e5c165029d4f2641586e0a78f11642e053c584a608ea9e1c6470c9e44ba9e0c6e30dd21e4432a8376a77f01fc1fd53bd8a52149c38983faa7770c241e553b98a0215829dbc5010a514ed68e485829feb3fd429e9110a7670da40c542b98572197a9d8c7d10f5d4ebe351865ea75b217441d53ab84fa0dda9d4c283078d4e9e8fe89050ef14e5e38b9396a74b1e9c3a953a38146039a9d0c287273f0a2490b539d813a463a9c8c71727214e6e20b84caa7331cac34c878ea72f1c0c9cad14b0afe18d431d93938ea647643ba539187461de29c7c62f0ee94e3689a857f0c761dd29c5c3fd0a854e260158336a70f47f42c053858ada1cda9c1d1d90ea54e0634e8610a6ff0f5420c52b5a666135c95a88f6a6fb06742a2537ba4c20d72428c88510a14de634c872b087a112c308537791a6225c2bf53758a0214929b9c1490acd4dc612a8234a6df23dc3a9536d82ce0d329b5d1f50afd4da61f2884300d14d9e33b870f0ed14d9638285e490cb219446e43f58cf20fd42f8536385060c129b0d1fd10a14cf633b933ca6bf028406f535d8f4e237a9adc12126b3058c0a4535782d615f29aac7050c361ce29a9c85d112d4d461808303050208e29a7c543269b220444b534b848a1eca9a4c167026d4d1e1418376a65f19e49975345823e04da9a1c66b0ea54d063cf87c4a67f1f643d1533d8e1e17c2917c679245d4cee05080e0a673114446553378d4248e299ac6a10f294cce3348752a66319e4389932f87f217c2996d1c90ea923ae26b88eaa6571c0c994c66925564c9e8e48752a64b49841af532382020392990c87311314c1634f9238a60719f42c48768a56b1ea42e752ab89f24a8e228857ea533095c10d527988a615fa939c121029149be2288582a4bf15bc39b52538d3e1e3a920c0ff01c942b6133889ea097412c2fe90aca40b0f5420e51c5878e440a8dbc1c50311469e0289322817300e405c452f8e8e14ba8bfc74d22fd46163a09178a307014c99051718bb24c0a8afc451230545461d3926e831b1d1c0c651418d1a4712319c041236d18c63198630a2731d0c89c51318e4a494a897c74b2481434e02c91a6909b16a442648fd8e8e457a478c3a922e123ae343912e91d311cc89848e38e864c12470c74d2569236e3a3915091b3013494c48d78ba64a8a46ac74b2555233e3a190d2919b1d1c93c48cb8e8a497a464c74124e5231602b91409187058c1a648b58e964812457c743230922b604d919086bf1d1c1af45e58ba21792098c03b026117fe2e985fe841b00f4106420f807a083a1f3c03f07cd0f9601f83e487d300fc1f440b7807202da059c039016502d601c80b4828301340a04143809a050a09fc04d027d033e02580ce81a3012c06840d38096) (q (ReplayFast.packedGroup 6 0x984a29862cab6317642ef9576ab5f17642ed8b6f0c362db2acec34f2b3956b68b98822ab5739b473484691b5556a60ab8140ab4f01440268e04ab4b4db473855a3818656860148136ab3f1bb437c85db0bba159c2b284b30835567673887631cf5566e225862cab33035426755978bb6177c11c55958bb2176c225862d2b27098473855918bb2177c12d8216ab1f12eca42558d8b1e13e42c0558b863e1b12ac4c5db0bba153420e52c58e4e0e6441b82272589561e94280b29257249c49580869243248449180869d833b042e68eb8ab0b11ecac1c44107f5560618e82610d814f9e27c93e6aaff0d3c738556f808655ba1f5c06910860faaabec8ff10720d72ab9c3972ae555ee6dd8197032a37cc35a8e24aaf3041427a557784b2085aabac70d0bc60ce22d7c7711aae16ba706cead1d7a14f47065573873a3342195c3170d8104be097832b067555c60b98d28a34f12748d3556f8236026c8f4556d913a49941ae556b83b22fb2ab4c4530b0548f63cc923caacf0e4467f55658e1e1dbaab1c5a50b263482ab0cd1f0b3234a23dac7b50ae9557e323864f060155760fd8336aab746fcaa895598cf617c2a49c1652925555e08c813690b32164446555584a608e2aa9c11902c20532aa8c1f304254c0e3889302a1d3040c8c74efb89f243a2774cefb06823ba2aa6c217237e096c309554786660a1c1bb54eb8c2e4dc430846c98bee096c2f846b582d2464a355c6b50d56197a19fcaf1067e2bd457594eb0d922b9c39094f30ade544456f551b82de545627c8586aa230e7445794e1a7ba240219fc6c915ce0cfca798aeb15be1ca4aa483bb24462bc43cc856f15e62b76a2c873a8d932bac56e8af5067e53ac28086c911e623b442e913524ae2bbca7094f3282e54c457886190ada1c5c39b539b88b213a49cd46c98d92551c57954dfa9be2372a70cae50d16538256ec33f0d261cb490a95488d930cfc3648af515831e6491c46c995e21c4456e86c907022b0438b8aeb29d619c4a79951b15de495c480882710ba1ce430c95112a29546e3b8951a8d932baca75833f069e427219fcadd15e20cfc57986c911fe1e9caa3d4f30ea91b26aa68af50e2e1b24573858d0eea1a2c57285b92a8e2a92a8ec1c50b894cbe1be81c5078d0cfeaa486c915ce16e45748ae515d6553457a87170d922b9c280858d29e60d6424c868b29c21714481890111fe066c439882710ba47d439c951d0c3215b4997833f15c54cbe22993012546160c04984fd03d605fc06787c90fd50cfe388867129e654ac2c4932f070214a45768ac1025a082c19f554d8d922b9c2dd9549aa922a92364c58d2a922a943648af50b7a2bac5748ae509f253cc93c889710ba2bc4a9bc71b29d91b2639086c90b1a1dd4480885d15d61c84a7994ed15e11b26aa48aa50b1a53cc317863b0d9254dc57a8ae915d65534578554f84164f22aa6c4f90e4215fc44b885d29d954de2c694f30b7a1e645748ae515e653c627c95448d93552455286c915ea0eec2de926b15ca1a1c57746c98b1a2ba4a9b84f90c7653c2363c6c90c8e1b1aaa5c4f9272b1c849ca51318ba644c2aa4c1e115d5551ea098adeaa8b1d4c8e49278aa871a7c2de9214aa831c6c2b7953f8ea654f69ae8736aa7717fc39b83fd0ada1582a9cc417282e54c42b58617252a09540178234aa6f1ca456f4ff99ff24324a9ac163029d54ce2b68564aa63105c3978560a5a31c8496854e1a9c21dd2a97c67b058954b622784a2aa571624899552981360deaa8dcadf15ea0e743a68af115ea1c8c39785db15d653cca8d89011062217439c8619255e1404388821d0dfe0c8c1a151a18bb64682a93c3e10bc95496932890723c1456e389915aaa471e643b554e78cce082ca735521873a4782a8fc72726a95476a79873aaa3753ac3bc48658e6e21942ff55198ce21db2a8bd1e10c7a0d6aa8ad47915bd544e3978610aa23080410585f315d9543e31286910d7d48e63499238aa1b22fc405550b9af24782a84c32711a2237c39c53c9a8f20c949e4550784b6086aa82c3250f71540e93c9501a3fa23dc3ab54ffa3921602a7ec7990ed153ee1c892c125534aa41e554f98f3245f2a7bc26b06b553cea798af0a9eb186499854f38e0e2b72a78c57f23fa24143bc94ef873a2b7aa76c56f0e7553ae2c98ae8a9d309841aa539f8dfa533c9cf837ca9cf179c4508738a9cb14042be48a19142237aa71d13523c153863918adea9bf44d43ba54dd87f214b2a6dc2d5045104960a68123824a048c37f54d9813203f48c780c3290a037ca6bc4590d4652aaa6ac8670f99534e0b285550295125e32386530921123e24b864d091d534624584790cbd533e199828706f953362fe822aa99719ec2f954c982c6094c1a948078bfa08ac2058867100d17ae2f5847d07f5531e0798039009a042c3d787d129815316327865d0925530e017802b031d53060cb8132a97f04340c98132a97b18b42fb866f0c5952ee43387e2a9731a643cb47b18f622086410831099b30e841c9839919b152de2e69124a96b0214040857c802704fc0098228a96710fc20f52f38d3e4bcaa58c6e30dde14a2a57c6a1077a1e52a56c6470ca6124aa55c681280952a642187d6a94f048494a54a588561ecaa51c64d0cba0b02242c475090a197a28cc50d0a321bfaa50c4b701c5) (ReplayFast.packedGroup 6 0x954b3656158e5a5852a3dc64928f5576e0ca95daa2631a1c898550f8cde543aa48c43b292151461c09450855b095c15648d982aa236246bc71f11ad235639688d4916b1a4c45a4ae1867e2b82b12c0992c4957fe07f95feab8f03f4ae354b98e5652e2a95c67d2a554dfe21c937ea62310ec98851c383e6470a8e0c439238146c602291b0ae271a8c06e8304aa4b0ea4a9291caae2309ac1d4835aae1f1caca75570d834a06a47b8570b832e3e72b84c70725954a760ae929cae0f0e4c954961aae0b0c5ca045703a4ca23e43aa462ba2e60d6a1fac62b07e95c062d48582adff18d42c156fd872e05dca92835eadf713e429756f98c5e18dca40489b8b7652e212ec25d11355bde34e8614adeb095c10956f38aae0532b78c8d1105e0d0ab77c10501911abe22486af2c755bb621d84b3083d59c62229670add701340ac87b2add3021403f869706415b9e12285e32dcb07bc10656e381fe038caff931cadc316e42b156df8c16106ab6ec2550c1218b2b6dc10109764cee0e1933aadb31a5436196d78c9a133ab6ac6750d85002e01f88570f66002c1f256d382065a52b68c0ff26bd5b3e32a865d09a55b360828483291d5b2e0cf95faad93191c32a82c0ad8f009c1fd56c58202038ab46c1052d1945ee12f917a814f02a4053865ead871c4cb4846058152118a25ac605096a106ab3ec1052cf95b069008238ad7f1fc40f656bd8a9a1702a4ac1f329295aee25d96b9820213d2b5bc69508b25ad6339865ead670c9cb0d95ad06755ac6334845108d5216642c83e4ad5f1cb495956ad8d420ef43c856aba5ce4d749aa56a98ce6116497a96a785ca5a9607f9182ad47113c23556a1a7e20c949eb569f8876106aa43c0ed0f8e0e84069430380fe521a17dc3030caa0bea369c6d50da61912b4ecbc90b763552ab2c6772ac95a6e327876ead33241c3bd5697842207fab4ac09b231d5a4e381939291e309c44784e37821638daa4fc155293d5a4633785f2ad1f19bc2fa568d88fe0312b45c0e101be12641658806824f04a4093568981165a228adc67922b55a2607580b4ad0f0a9c32f449b89365972b42c48501855a0e01f842d24951eee3dd80b4ad03024cb1755d5832a023401c80f902ae067402687a30f5e57543ec87e5250a04fc0a0818102fe576c05a84f9258249b4951558f8392563ab3fc43b096e1062b3ec47f018559ee2e687b4abab03e42e5804d03521fd692587f503d953a608295d4859305aca7442bf857e193c1644fff83263ffaa4cc165293159e6a5d8408acef17bc10b5675869e417ab39c19d028159c62f7862cacdf19bc2f8485990b215d2430c40910c20fa2b36c60b047159ae21f841cacd3112c2be56678426556410b5665890e030ab31c47f09e9598604680b4acbf1cb42db961cacbb109c202528982ae06749448140ac0f09840434e3782aa581c71b565b811603ac06856598cde1b02b2bc43d08315956090814caca7026407e80c2aca352141db95c6ac9f0464a4949ad935e26b4043564d8d3e1e52b25c4470af9529602894a4ac93006c0118086ac8f07dc19b5645803200840435635837e58d2b21c07b00fe5392b20c3d707f558fe22384b30a9a1062b1ec051079e4da2b1dc2610c5952fe0ad94beac7304a40c75637813a027c32f56358aa2508ab19c5ef07f558c624f81ad01a1554616a80ce849f093caa8562f893a0342b16c1b128c5579601d95e4ac5700ec0ae84332bc958a61e785fd080d589e0e0935eab1719d4ac5542382ca508ab12c0fd231d588e280856a816f10b40788469011602dc2705621896212f432f561f884a0f3c20283e510c32154430561d8d3e1e5ab0dc39311b558661de8234ac2f1c0c3a956158b6e4ffa982c5b72609584e391839d226e4782177c4c1098e197a172c2e505de197ab08c1bf2845583e29e8140853b01ec041867309e90a5614a863705394a2e0f6928b0ae917b62f691beac1b00f40ac804d086e50da94ec133253a15d2986c4c32619582e3b1879aac1300b40715607a88e04cab02c8632496001420256038222044c9b08584ac0313d43398494abff028c17280e2a37707b48dd8132abfb10e4262937ea2f7041c8bd55fb8126033aafcc70f042d57de16082c70206030aafac53d1c1d57ce1e48e52abe33afc2e48eccabdf02848f4547781da51daaf6ce230b9a3882af5d5eb03c22ee2af5c39103c22eaaaf4c397073a07845d24dd381da374a95bc1551c6f042c09f4e2b9c564adc71b55e782be056c6f855e5a496578e3ea8132abc303f404c80dea8f71964163947b0589577e70d81951b5d57760228041058d576e079808d016557661a78e64ab3b0d3cace8e64a8f717642ef947aabaf16241fd55d58906030a715c249048a38aa6f3cde70326386a6bccd792415574e07980f91b6d5746ad78b709bd300ec01f8de8ab9f36bc0cb8de6ab9b008403580c2ab97059c92855c99d6e173475f4dcb809e012c6e555c78132038a724d1af047138ee71d8e5b0486392271dc24b048a38eaac4c43d2b115716ae28eb10b923ad2ae2c5cd0b963af2ae1cdf10b9a37baae0c7df028156fe6f6853d1bbd56f644f883d06c156ee0ab815b1c12555c6f844d989b21ed2adcc1590a7656de0a092a10ae956d6075924aab67464c036956eaaaf0584aab47bb8f7607b2a29c5d90bb6)))) (q (q (ReplayFast.packedGroup 6 0x618685387632145617e11386029f8340940c98fc0b0bb2dd40ec8bf0b0b71a5427486c2b0a31d0cc285725adf25c92c2cc5a5274e233ac2bc0dd25e9615634691e0afd313a4bf4979cb0931a34c2454e3a9c623b27ccc7631f31614e8b59278b09f20ecc275851a9061b844699265309f2404a8b54838c82520ac26c3a118e96116c22984d0b6616b46ac584d9b0616ac6b3584b83ae074c05080e2b0931a2c6415703ae06236ac23c68d074251248f0584597e22f842d48bc8b0871a5c91b58418cd65c62b90c6972e4160fe1c98c9ab07b094419056a9ad524baac1dc74b0d4248dac1cc387213d60de2bf858d273160d67e081971e691e4e2dd87928a5f05dc2975533aa666042beed7dd06fd60ce1b7865eaea713a4ba9583183b22cb2c17c2712e064602c16c6250d8560ae39685bb242960a61848c62af3b19cc274979ca4671a4c2de84e92465609e27497deb04b5a745e485b717ad5a760cd85bd2d39608e274982188b21242c0fd35d2ff1421e87b83c9210d60760e7878703a1606e99f8140b0330ef4c0bc5bd2c396046c0897bcaf5b029cbd65815aeda53aac09c381275560469d697f8aa0b5fe4a8288dcb01f0ee49a355058e3a5412c06c747065a1c74a3597f8b0171a6430854058cfe5674a0248c7918e5a8ac04c4d509a15fee39686a12ff5601e38786770bed60162dd8796b00716f4a5c57fb8b765feac00c047008a17dabffc72d0ac15ff635097fb877a1e5abfcc71d0e755fdeb86839b0f0e3dac0d28fd8afeb07cc16157f3869e426abd5c66b26860c2413397ab11e95fc6096833aa81f174ca0757ef802e1f52bf6c82b11f14eee1cc93baafd71a5c1e357e9ac4a1332bf3c26706125e4abf2d637018d5f8e26a846cafc302c478f83691e4d5f7eb1e83cb0c320c1c36151798e820e44196872922f15f7613e838cafb705dc2c246dd8c821b741ad45398a72234abecc399142d5f5e1c6837aafab0a0c1db837aafa7013c02582deafa349849a1481f8622207c3ef57cf8d1e227abe6c05700b2185abe5c65d0585200e11488030fbd5f2610081fe8fcf1f9c0bf57c788a211b263bc139069130a694681ec8f77023407981950f75308e6128c29282e308a637cc6f18e2505c63b57a58ba65e92be2d26d28654b26018803325915f0e0bb835f872609c41af57c1a5824eb4b1e57bf8e3217fabdec391279d5eee00b87deaf731a44b6a57b78ba61a1c44f57b58d0e22fa1f7c03307de5d6abd9c5852f63190c1af57af8136063abd6c127031d5eae4088298af534aa4b4957698c7e234a8e1c2792ed2501c8e182c0af4f0ef4a5c57a58e4a234abd1c6990e56184a1b1c747112e227446992650c820d8abd0c04500820afabcfc21d0c255e7622c8492af3719343615799af224942a08c71d28215e5e39792aeaf03174cbc05795819a16ac7b85793816219b414c5791810201ec190578f9f56065c78f578d8cda227abc5c3d708c55c36b868fdd035a3d1abc4c4530b0d5e1e1dc978585060dea244c4770912197aa18c3b928615e0e2e987272f03089cb78577f84020cf2805d00b032a3c3abbed00d032a3c4abbdc4510b095de6b1b80c2aeef57dc04d82c6aeeb040c06457738c8e194c246569bad360df2bb8c619040217ca800cf9903264002bb7d00d03263e82bb6c059082a00d2bb5c1052d29443e201910eaed30b14b2982faa80f0b14b299406aecf015402981d6aecb46d494a856aaec70cccb8d837eaec3123c249804723e55d7e31a8584aebb03740ea575b8bee1b2410957599176180ababc31723bd48c63519230aeab0a0c1db837eaea7116433992f52c4a124a8afc4510c8a227c932889922bd4dae96884f90b4a4dac47f57518136031aba7c0a903115d3633a86c4ae970d0c16d881910655d260b1814aae8f035426857458232052aba1c723226a45cc8f0863d23015d0633187090bcd5cfe480883102ae0d12b9ec451276a4b9ab9dc03307b65c3ab9cc5ad02e647aab9bc27d05815cd6b8d94ceae6719c445a86e30ed556f63a395bcae63082cb4995adab5a5c22b97c30904ce4c22b96c39121215cae1cc9090ae5309c4973926123015c9e11392630c3620dab92c75311da45cc1cb8723230218f4b8c57238d2e09e418b867505fa46fc160462b91da18f4315572184f219d432f571f8b5a05e43bd87790c7a18ec36b852eae3b10fc20c571b805600bc0c45529818e0274a9452598cfe09f492c5719a7064782b8bd3f124c2236ab49c32729ed58f638e8738841f0904107560389fa580aa22c5db2889515e2dc9456a8531d34a144859885e2162a43c1ab290d46ee0ad91baac0b1094b1e55eb80a25812a88c7172a2157a6af495eaaa071644a8148078856201aa73c70d29cd51d60af9474a62f1d3498b531980b24c62a92c7232a494a260889288abab1c5cb49556382225752ab0d5632ac1531e0ab94c6a7df04649f754838c72520a8b8c64922e15c461969710ae1f1a64b87568181e25a02b17c0f12c5d58c60789630ac5310c4b14560f82b2583aaddc15f2b75560633a9580a983056ca60548b81d6522aa66c24529995c562d09412a6ab1c649aa43d38baa0f4a44dc72b11355bce0b296f2ace3096cb3856df887e5b7ab3bc25b2ced17ae22485ea896b10fc25a549784b6525ab28c0fd2ca158ce2229632acdb) (q (ReplayFast.packedGroup 6 0x20e43d593cf239605dc1328af306860f2c35180dd043a512a40fc27713ea0ea4196871d1712613c42e888110621a0ca4092f924d223fc48388390f564f3c1a283430796044412181eb03ce2da45798c0b103e56a2605c21d0ade3bec39e83fd0bfa1864b7b8b7e841b07bc1064c05832a45a25c4c27707521c741969481309e1a0c4188c992e860d0c422821d07960c1c5c48d650d4627d4628827907a64bb25fcc4370f652e261d4868b23c223fc41c93cf16e605dc6c04895912a4554b8f49f987520cb438e984f10621a0ca4082771926311cba186a301ba09e41a18845043a512c1e549f584ee0d641468388936b09e434b831705f926c69328907107e47f427c85a50efa18ec2c348758e5e470240dd7ef293d1a0e38e87032e4917c656784a78b264a8a1ffc177279d09de1ff869504ee17c4338957d0e0e1c1438083a9065a1c74c27883129020d3cba1834506862114026821d03c20f2c183824302ae03dc0f38311103a1f4ca4f84a729e62a9c13c83d2894f1264188881b0f86034c18389b118162fe45c487b101ba15c417f8f3b1eda0a0428d975a87ff09dc2f8957d0e0e0ea4196871d309e20c4a4084a72e860d141a18845009a08741e583070486055c07b81e715fa53cc492869704f20ffa253c3a9065a1c74c278831290230144d88bf9136a1a2cba186972a4a47841a1884504ca5cfc10e83cb060e090c07b83ff85fe1ec406584db10e909de2f8957d0e0e0ea4196871d309e20c4a4082770d2a1c741968c0918ba09e418b8b030686076410e8ba307a7037417f42778be255f438386cf07520cb438e984f106252043a48c0918ba27d465b89f92b3a09e4b9083172e861a5c3458b03089a0d0c422952523c208741e5827704ea240c47f973f05fe090c07b88731072032c3d88311279e129c40e81750f420ffc1e945f187520cb438e984f10ba20c413597112a4a4994342890724d20d0c10e85f10b32164c2e481e70e7a18645a9979716c917c61d4832d0e3a613c418957d0e021c141a1821d2e224994483926929f60c1c2c6883f23fa20f4408826b2a4a1a14341863b0ce21b3c42e85f131c65f6c6c486c3282e13a46b78d3f28822d526c4c6190c4a1cf42b68d88afb735f4bed8b6e9b1336246b785012a61638eabe87010e0a19c4135952507520cb438e984f10620d0c10e868329f60c1c2f8971124ca241c9348345107a204442e85a50a761cf430c86c309d22d84a378d4128835104c4545f18d161a14c248d611abe18942f883f707e20abc20c96f6aafb0ea4196871d309e2174418882729021dc41ac98e52c7a0cec19c957d069e1cec1a28343048a042c0aa81ef0ade61841c183c3051a066cc71814089ff15d43da8887000a13fac72d8e531ce63a638e83a9065a6144c27885d10625204ba197f92c7a0d141a188450ade091408a83cb03c256a407b881eb1cf1c741d4832d30a2613c42e883113f227d4ba197f92c7a0d141a18845086e091429a8159079603dc3da58e5ae224994483926907520cb438e984f10ba6394934871d07520cb4c28984f10ba20c4bfc963d068a10dc299815703520454adb58e58b925fe2c71c7e1041b20143fd822b26aa0832bf1c0b12fc555f638e83a9065a6144c27885d1062209ca40963d06760ce439d8345068609140858155086e14d40f78575253a223c44388050fb208ac0a086852af963860bb977ab1bf5e3441e514d8b3a4532c6ec4170ad521d61d4868b0b3a54943218874b1b71a2c2d4877cae4b0cb41d49724b1b33c240ca9004b1af09e417f469daca60bfa157c72f0d3a184a14fc29f055e197a30ac6910c2918469bf8614881f189c3978691081e1842478c68d11e154be13e952eb1ab09f419058d3adf25c62c68c6a32809544e34e9512b19f05dc5f058cd8d221cbc3128610b197476497358c98e9a0df437d96b6b18f1cbc31292aeb18b19d436058c3889255e2c60c75906b562fe10e8342af3f1a64395979eb17b09ecb3b58bb904e0ce2a1fc1c3287d4f660df93d8a7af17449eb92e6b17310441ef58b7844e277ac5ac05500a6073aa1dd43b11e562ce1d89854b1631b8c45a58af844e20ec4188342a7e723cc47688d3244e4fcac56d653058562ae41c87a728160d6ac54c2fb04aa4d42c53c44909e962962018ce2b147463417e578d8e8e09ac227978c8527095411d428f851e0a4c44f58a18d1a233e467916b25a14df6053818e8b6316c49be5481875a1a341389480aafb05c41d7957d23c1627e06e86a32462197418043518ba219941a8589d81960c12bb4d7690b0d5f3e22997ceb13703740eb58998caa0b12c4bc675058551b6a368752aa2f44d48b99516b12b19d416257b58ba65ed2c49c61b282962463428602b11f16945eb5325a64a1d520c8c09b032162363b19096a3870c5c8e15153872e454ac45c70f0be56226b7797750d89621e39686fea9fb19c4a7e58858e2e44e2c41c6930f2d4fb6133830927d9620689a880ab0ff45b49dd587d861253eaba2c1612e8961ee1a2987982721592c3bc4170e5e1a6ca75587587426152c39c697069e5f94789587186fe1bc43cb53db86124f6ac37c67f23de1ae42f948c18ba61a2411388c0b0db19c43b7586b8d2660aac34c625282d619e20b94170d6e1342c32c0dd05f5618e2d88d68a80f09e433a8317280d) (ReplayFast.packedGroup 6 0x49e2438d74111624b9a40dc1770b2255a236ec8a90b9d000e1ac80030f3605ee1a798388007000c383817b0dba079c0ba8cca800705ec36e81e702f61b740ba80031b051b760ba8b7515b6078436e870716191b760f4832d0e3a0e44960883b10620d0c10e834510ba53ec186830f02ea25d44b887472f825fe430c84370ade492c5af87df2f2e56a45c08115281d05ee0ba817b0e0e2c340f38cca84eb1a5c13c8317315905ee0ba817b0006079c6c1400383ce000a0bdc17512e225d45ba8b0d04ea05ec5b5427587220cb438e883b22e6209c418885d108a0cec19c83452ff20f2c0ad810b0266091c2b881eb276105ee0ba8b0d069e2dd44ba89710cfe0a343888391065a1d1c38e97bd25aa460436e817915ea099431e8643157e1a5c18b817b043a21c41e982ff136a2dec5a881cd31ba164484e84f9201a1d8c864417ba30209d4bde817d02f60e4436e832d0e8e1c741a196f1105e13ec412881b002e0cec2b995e290e32bd434b897512e20874abe83d305fe21244388b5101960f2c2c881e903d6090c25484db89b61ec2abec5d10e3a2174469963d26aa13e430c881d97025e5c5af469d8d2e09e418b869d05890c461218311086e5bac40e400383b20e4419687470e3a0ffc0bb883b107e6044418885d23fa55f41a283432c7a055c21b824503ca000c27c853b2ed1000eadb80030f6962b6c5682feb1df042caf258ed8c323db2be8d7d1258163ae228889e90370e44196871d103563a62b797f890375fe4c0888df11ba20e4412882d23020cec95e8345012e07c440d58e789f245e2c72cfb7049e184ac6ec7070dc2234441588df06725dc439c58d18e065fe446f940b90721e9ca059180a6bb4d749734895875e2252c49c6673125610e3a6984287df19e41f75763850e5d8aaa5c5932a955bde33796f6b1231c7cc4847938e5a1e4ac11c673304550163a49404a82b199ca0a57338f325cca92cc38124b155de0fb9576a32f465c043805309a15a8638596a0ad170914b4544ff8c3613fc9aa58b38ce61b02b01c67f226545863129330a01b1d1c1ac90a320d2430c1e181cb039a54740cd8fdb1ede4034b01809301de56a48b080ce9143199c30d941511424d52c57c15b2bc932166478c9d08063212adec5d30d0e56f2c33c32d315e4b528e8c27123a24b52c05c6e32479600622384f4afdf1cacc0557e3ac4a4814c114641912e227446992650c820d82bedc4e9099554ce0fc823ca7171cac9cc980b0b1a4e2a9f0d1f511954f3e33b98008beb18942fa429b8f5a0a6a9bdc07b09e949a606e9174918f113c463523189ae5a8a8ccc0b11e4d223e45285ce90d309c41ad4683a6f61d522f8c72f31b909de18b82fe82eb1c7413b83a902ea49a490598b331a21a0c2c691e10c7618bc196952b0e2219c43b593cf10d216942d685f1111e0ffc0bb984f107e20c442e91fd068a161436784fd302258f4539c4372b6d223e5758ab5111e2d522f8c17524d21c741d4920b31664784317863b0b1a1a0c13b98d12a561c44338876b279e21a42d2832d16de29cc53783ff02ee613cba1883f1062217442291fd068a0d0c1e597db02ae03dc12186cf302217c4b1e486987520cb46be8c9116c235040ec8be1309e5d0c06e8831108a21a41a183cb043a0c1c1e991990cba310cbf19230a79f16342d085930b32079c5b28ab315d22d4c447c0dd30cd1a0e0ba92690b1a0ea438e91e10d1618ec905832d0d0635845a38d590b5e0ffc0bb85010e5e613c41f883123fa0d142c281390d9e54ca341c59303ce2d122f8c4370f6913fe4508682844b0c5cb6a417591fe20e496084ff31a247d413b83a902ea1b3c11283ff03ce310a112cad12a5617c4564417592022174bfc963d086e0cb438e83a910620d1447f8839258208940ec93cf30a263a40ba85352b6d0896196871d07522404418834510ba5fe40ac963d0c320d0c10e88ff10724b0427f98d12afa47d413b891915a254ac2b78ac9159e2b349f084a70b2611442c1979709fa13ec0be822515a913fec68828d04ee54ac47f883923ea0ea427f86cf0e0e223c1ff8b03094e2bea447cb0103ce330227fc32d0e3a0ea44808831068a23fc41c885d09fe0ffcc748b032fde223a27fc90110ba58f4bfc8437065a1c741d48831068a05641a182452afa241c3d588ff10724f3c1e598e930a2044407b853509fd638e13d8234b1a309dc3b89853869e60b63cd909ea81b0f541fd48f18e265562447c8ff1072240442e8831104e0ea438e832d0e0e5a4cb1e834506861cec21b824502b215d4447888711121f643e8949f067a0834478940d02f60502bf7c3a90e3a0cb438397f90a6a6142bddc619065719d434b832aaebb1a5c360573f8d2a1332b92c5b92eb95c7e36792a2aa5b135ca9656f78d2260b2112c141044a5eeaa93c6c3091a1864a93546d91be23743d3913528d94e16389933107f218649c28524a7f31a549fc53f78b264fdaadbc1592b6d55f6027804d0695512e33984f107e61b0c2258526a8831c14196820b2d264be6c5d883aa2ab16e4a984f6d8e0e58f26c4c85d309d302e3a498d097130f040ea49f9888614b24fad8db0b52614a40fc3e10a591a0e38286650bcd0f4e35183d284ef09dc34192ed13ea0ea4196871d1712613c4188683290209dc0cd881f13f2164c93488ff120e))) (q (ReplayFast.packedGroup 6 0x36444608c97076e0d3c78548c184ce0c24460516794f229f40c1818523d21d3422c86952d6e13a414391670995475653d85ad17da16946b985a91ac616343a891d52ea62dc40578751189e352cba897e0a3ab365405787510b161164280994d1b221a1438f94e31192313a53dc16f015e29ec47f91f523aa46bc6b151d5815e29ec47f91f502de1d348f585831b2a1144c698d4b2a560da41b78e9d2d6d29ee4578cfe82773654bfd8d7309f22324476922711525dec6b192331a9502be67f839b17da0e746cb93e7192e02bc3a8834f071a04ec101c799295d04ee53c8a7d07362fb41ce8d9727ce325c5b880af0ea20e3409d9431030a060c8f4816f2ff635cc3948d7f09f21a84141838f189e16342de81c31ac60c04182845321d208742c388991176080c0588d4b0cfa60ec8f982331b2229de34391d484071e6478b413b873a365c1c786f1116902be9f38c9705060e3c3a88c4f14fa29e453d8a772a8e0ddc1bd833519fe0d3c663839d0736365c5f686a124525fec0c293d9038635cc5b880351fae0c047b483cd0276079487496f51e1240bc05798f504064d029f3c39919fd4e563909392a3b713e42d29394a35f114cb804751a7ce36541c091af19fe1d446c5839d29f2365a8d7d3e71b2a0e048d7834f212146be9f38d95070246bca958d4aa35f11941a787511b164f9c6ca838122fa19ec13e997507760edc67f8d97192e46bcaf1868d0d221894a4a961323b64cf4bcb8615060e0fdc1f88419095a63e29f3d3e732e955ae33493f0a35f325c67f8d91044e46bc82253e799fe35fc9f38d970e46331c385875511da44d4c9092111ac65d5c64b53e7998e0c943858741077635fc3aa88f311da489c9f395431ac622a46b985bb31054f9e396872b1ae64f9c6c84751998e1744b9183811b2a1d0433187510f364b9c34988ed244e65cc5f6982b1afe35cc45484f91ac6550c67f87152d4144060b9997f0b06160422984f91ac6597c6b9475196e255acb9183811b2a198c6638d7f0e8217443a883bb24d61e4c6c88d730e4a13e4b508cfe8ea35c8c1c08d950cc6331c9f888ed226a1c3413e874d1b2e60b43a8839d19fd1d466ca8d7f23f2358c3a891011b22162c34091a0b05b0edcc9a5723b2ea65f42f0834f305a65e464b83b72e4565e6cbe8cc732f21c3433f8cff1b2e331ccc099838e221daacc0d2112bc62404100882728f165fe2c685ab2c3a358acbeccff0bc20d3ccba83bb2e565c8c64b5979b2f254acc29597b869e427acbccb7104fa29f453c834f1cca65e4938997106ed65e634991e4b2ef026c01a597597da65ce0ec8b70a74f4e9c2c15971877655aacb7c68d07421df2cb6c72319fd634e2c184510b12352ac60c6df0d9e18f431798c08c571b7c36b86cf072e5be4c69862b0ea556660e980a103ad13ae2759598a52f355c94b596b82de5dea6adc58f0b2e356abedc4592fb546be8d7823ab2d31c6438e8d06b2cf07845db52458d264912cb2c3950e3a0cb4cb1540382f2500c36f8580b2c706741a259618e36100c3438864a4bf1c6c92f595f8d2253aacaec43f083517fe34485feae0b19d4b82595b8c8e132acacc1f5051551a6331946925cd54ee38c953ab2af1afc360810709e9655632e848cb2a741fc2f1902cb07b03fc174983c9abb167c6ae59518c32653e1fe97eeb29b1a6c20b85f10376134a46bc61b11ad652e479885d26a9219630d8864a3af08748eb4d79873a35e4b1e5949a26a48429c6d227271945ae8b59920b2831c5cca0594788ba43a2ca2c3a3073a2aa2ca1c3b507622aa2ca0d2e711da44d41cb8778b27f05d4590593d873a22ba9e1c3a1278564ee8ec877ab26b64d464b59398316523c13e82c4b26f319c1d48c78b26b484467f54678ef61de431e9466b26705bc9da593183c234cac97c5950b4e35ca3fdc62d0d8d0a561848294841f20143fd820ea19b433481c592d8b524892c95c3a919fd64a63319544a4a716f4929587fb0fe4d0aa9cc69b2a71649e028804f3121475e18391d6a5b34b643e759258ce6610ac91c39d214d648634585a90ee9647e87486c4b23b0efcb2f591b8996646621e841ca64f19a436b86cb264e4a8aa0ed1e3283a1de48fe86d7094d645e45288a323ea44d425386d70ef14dbe3df949e915722ac8f593e50ef647f4365862f26dd64563899770ac0f1124b035913a3b24d0ac88c45126d5643e3838738b013173c1fe9808b21b15bc89e590b89f2168caa259098b464ca2c83c453320b1a2c9b559038e2e1dd2c80c5bb158161ee38e88f311da20c442e92272ff249e42b686df30f534c638985f296632cc40f38d30b1ff197c0fe8336b1fb44d4c3a55218e465482c7dc5930b0645ac45758f98d861b1c338879a85c309440fc82e1046963de1d18b3680271f744008012b1eb022c06758f385625b4abb8c707104e2174a3c97711ed963c61c09602a85f114433680b108da10b4a1758dd8792429ac5dc1931f45400606380c92ea25dd4014807b026e4002c56c55309a16046339879b0d815f061138b80aed31164274848cade300a403d8136add71d1499c84f926c1578e13e959d070219c43a691ef2bee0b1cabec6a92c6d55a600b87eb02fd4ec633997550df649c4c2153afa2b2082cc5d88f2a01b169c9944af589d21a54922497585064eba454c4f90b46) (q (ReplayFast.packedGroup 6 0x56c098598f860a6174180598d873a317a6e6c0ed01ee37326e2c19d033e37125dcc39b07222ee2cc4d98933170d3c73d585d8bb6177c1288238a4fb617402b86510cb20edc93e985cb31356743cd595d8e125f42c2ec6fb32b95ec6bd8985cb30f194432486c0b30b010c2ef85dd0142046c01a598186d20e1a9e6c1790b2a4f32cbfc1e7015d65f62ed85df32f3095411c4e0f9bfe383c2fe8e04b2eb2c8c0018b36b2e7390c7535461a8c210dc21a8eb0a8c3518475f5971885610a475f55858bb21774ac24e439d6e17f4721596d8bb6177caaa595db2925d52ca6c76307193a967678ea50bc638e2ca4c183030a47a2997c6590df64cbc1e05935a5d65942c97c44b31f964ae0cb81951bc1640e32886492f131b043628e7b04c25e22c7ec25f2395634e32b85d90c921774aeb849307f5630603f84f1018562762ec85db04c211143165891a57e272ac46c7192d55622e6fd81a51b8d384e7088e130522368ac34c07700e60c82c28ce591c6a0a446dd584f87c214aa5f6c45317d960b623f83fab04b176c2ee855508394b3696692e6afc3196432482c3062e0c748ff57dd8bb61774cae4d878b1e361abe7c5d90bbe0aac12b82149d4738d42f18ea2af93056c07987b324961ef43ea80b32bdf0034a604ea19c663abc2f18ea09d3f0484af74e5b9bb63a7c1698e5aaf6307840f38abeaf1311248e5575d86365d72bc0cb8516f6186c5c057658c9e1954360527b888e49ea8f6d25723da6242bafc703308d205e3359616901b203440b511da23a172c8935723afba0de2b6bc6472dad37e66e081971bf15c76c7e88dca8e3140490d543ba8761d4a888c4f928e13df688c8f7d093a4442b80c06d00e25c042be488f8b22135c44757018e5a14049a0488f911e559e8fa87a725461b3c999524f8d2a01640298459249d55763459902a9f301b4038857ca9c71a6439597cca89b114c9b553e7887a524c2aa8031083123ee13388faa78b1c8c1ce92bca683015402c856aa53f0874be452638c36516a8eac6f12ec946669a080d0a30b623485a515f8186032433a9636a1ab0f2486a5061865a0e44394822720af498c53b476f8cfe1dba6cbc1bd294d365610e989c9b23114c465929f14ed1eb6b0d87ad2e5d35fe3a295030db65f3a6b9d3c520ad0b7e8e0856285b30b7c31e82d8989f1a2462747778d1a1dda3b9d19923fa05dc2288d7331c2160c3b998c09ae709ac3a298e10cda1b6c8af4d63869e429a6a5c67f070209f4a26876e9a67065c78c43ef8e260fba67fc4f92f11331e413984e96e31894c454a7d88761072057c0af1afd29de3928a7693631c9cc3348418e2261b2057c0af1a662dc40bb8a7d1b2e0e5c4d88d73108236443978cc7286620ec9328831120e352cc6d8d63082e1a6c30b821d257a33fa420ccc714fa365c0578d33072e2dc40bb88412865362e2ed872f082e1a6c2f886ff0c2e048caae4d4b94fa65b46cb4c9788c2036c26949b194fa365c8ea91fd015e34cc5b883970b4a1c8427c81770b0e26c4bd84a7d9b1636543388a7c97db16ac2c14a7d9b1636543cc8d8b1b2a29f422893031a9529f66c58d9523aa47f40578d3317da358c53e8d7311aa4f9a5f6c0af1a66331c19391850e8e4c146b984f920c2538c5f685bd24a633fc9cc94af0e2a3644bc08c96a9c735cc27c91d523fa02bc6998179325e161a9f3cbed02f216acc6987110ed129f68ea91fd015e34cc27c85a314fa161a9ecc39320f54ae638894fca30b47548fe80af1a661b3c8c293d91a9546166c58d9522771e649814d8ba2762fb46c580af1a664f9c3aa918511da35cc8b992b8a7cf1c2c663513b815e34cc8ea91fd02f244ec93288f90eaa1d5c367975e8eb31d641b0518589f246129ecd8e116e14ae6bfd92b9192d46160578d3320c2461467f51cb8bb617643164d8b815e34cc6c586370c5e365ca928cfea2af65244764d8b9b2e02bc699992b1b2e02bc69993d90c7a1a14c60868b1b22358c67f832d0e46472cc2892650e1223e44838d8b22ae61a46b985a51afd4f666cb875711da44d4cb691e08eef1ddc9ec86d128fd4f668f086cb0eed4ae696a8cfea3ab20fc5b88d7f015e34cc0bb97bd19fd4666335826b107e23dc0bb87530da20d828b3d1fd120a2274932839728cd440630b861307b25c72830c0af2ace34ca627c3a525aa089c95c82da94fb05dc5b8475184b6085209dc333050e0dfa057c0af32ea29f41db813b069e0a0c1bd875130c20e3253ec751189e325c1848a7d1b2e1a34b098cfea08f58dc0604a7d998e0d3c67f997507761d446278c97061202bc8308a7d0e5636448c4904694fb22d46ca870b30fd04ee09d8d7e88b7116cc924a799ed206947eb413b94f2365c5b8997114f2365c057813b1b2a5ccc53dc34f30c104ee5b88a791b2e05bc3a88c4f0e9e29ec6a5813b3106163446488ed244e1604880858309f2114cc12413b8ea2313c33595010e5a35cc27c8cff0e5636443a780af0ea2313c45485810b0a358c2c685a70c862fb409d88c9192e4bd447a8309044e032c40c82d894f711940578751189e2dc4ba8858b233129e63a28751189e29ec2c685ad0b5216945f68d631ae62dc48ea91671a965d4433680b108a21c442808a7914fa060c0c291e9015e4f641b8836d1e314f6667f80af0ea2313c3a686ff0e5e) (ReplayFast.packedGroup 6 0x39a4ac28e211bde00ec3da44e79cd256146e996532ba5001673480b92b0a384405c8e692b0a51846ea8ddb151a00142bb815f1c52390c486806910fa561429084e71bdd391607f933a9c8739a4ac28521090e37bc6f6849d2ca6370a714c0b91cd25614a308dd5151a15dc0af803b00d221f43da84e71c4137de0cb8df3abde02d2534c1952cc1243601e80391be515decb68e40800b057c7349585008e17646fb8e291c42137c43d887d0fa6222c2bb890d000a14846f6803b297e01a470f804b2b4e3a7c6e84005909e529400284070c3629a2710c53102be39a4ac28ea700a214dc29e8eb51c0e058cb088e211c2614846f74e138326384a714ce692b0a38460748dd32ba60264b324df782be15d4443885f1bee03e407b8dd31d4e395420599991c8537de2ba888d250257ac7534a8d9cd202e4ac285d90bb617748e08439240a12641fd85310a4211942438a8d2ba637da546c0b91cd217642ee843907f6121c29095852b8a1734ae18a8d1b6d37de0af8575250222446db8def0072065c4a780689bb7057c73480b92b0a17642ed85dd1d6e572407c8ddb238210e4902849907f614c423292809bb7057c73480b92b0a57247088dbf1bb63adc07c94611d5e014401c87b30fe607b40cd87af0fa2375429087b51bee14c4afa94c102c604240a54e119d5e014473480b92b0a3adc07c95c902be51842908df700761ed43d795f50fa265dca5f8e289bab39a405c8e111baa671cac294610bb217742908e6f1cda36ac6f185cd01f2121c01d83fb087239ac02887b50f5e14f43e88e01297e65dc70b4e3d8fa252fa709c10d2bc9384632c85d90c92176c2ef823f1cee092c12482451c9e38b471e82152f9e39226eacdd51ced376e73481970a4237da6eac0b91cd237540cb85211bc53756ae88e6f1cd202e4ac28dc98b9a39b2546ce690bb648142ae94c71c0d02e605c86f90dca14a454681951c4a46747384a8d951a36ea05cd59301721adc76440b99baa057c2ec85dd1cd2564c22083fb08ca1be43728529151a176c2ef8ebd1b5202e411c823f1b7639646ed959f240a65c4ad38e11330a37226edca8d2b2617642ee8e6908820fec6ea86e5017236ec2ed918d338a177c11c823f010208f475e8da902be119437c8529008e0464c1681490112036405a8e451bb502e675e8a8d1b7638ec5468da91baa057c2ec85dd1cd2564c22083fb08ca1be43728529008e176c2ef80391d9a567c90299711c821ebc05c9285051a02d4b448089011a46c48f4811b0432384a8d8c0531bad3af6c2e8a8d1d7a36ecc2e8dd502be17642ee8e692b2611041fd84650df21b9429485db007203cc766959f240a65c472087af250a02d4b44808d1bae66147124ecd81e600e40af8e69008e60b404480b5250a3b1c72384373325376e6ed929a9d7b17642ef823f042e38aa708c0390bb202e43d9828d05221ef48d896611c2139162ec85dd08820fec2ed8051009666ac6e84ddb886e39146ed4dc9807217643d980b90f7a0a34148968923623722722c5d90bba39a422083fb08ca176ccb88437238212cc24c95a51d9937567228dd49caf09849264e459cd262747374dd58df21b947349593088214a42ec85dd07f611945468db901e637549428ebd00723afc72b99711c8a56eccc94dd5816a5a240468dd5330a388a72bd593151a36e475e99711d7e3aa402880f3007217642ee8e6908820fec23286f90dca14a4cd08dd5330a66647118e57011a092caab99cab34303cc01c85db0bbe5a243de8239047e094cce394a49d7b17642ee8e6908820fec23285db238266ec25984991baa3af4ad2c1ad2915564e73485d90bba1924546865709260fec04295a5336137ce6d295b11b552a3637c86e52b2614a2487ce25032637ca486c0490bb2243c30d861f121a01a2487c0490bb2176c546890f0c4601a2c16c0553341564eac999d31cd204dc014982d008e194432c85d90c92177c36199d501820ab487483f32bed675601480230ca2192436190e902060c7404359d38df21b942948135269239c2940c43309be4a042ba55939cd21114ac991cab3a3067cb4059cf80de472ace6c19d337d36a607b80f31b51672ece587af250a02d46dd5971b2e23aa421b8eaeb397057c0ab8e08b39314f43da4e4180a2013c72059c782be39bace2c03d00723692ce1c23f23fe38aa6e9c0f91ba557d675f95f51d5d670658a8175165166fe08895b6ace359c416159bd872e2cc28d9c261236566ee25b91c0b373192432886bf31fa1b12cdbcaf702ea2be2cdac93912ce05d449959b389321674c2259ab89d247025a4cb4b33562d22c77c15531dd1f2e40287cab3631be42ec85dd0dca66be1fd84430a5166ae30d8b4cb05b17642ee84413059354e7618eab0a82382a2d7cd530b5d3ab6cd58eb5093a3ab2a34c70928d1383670699af0a6e14ec70259af9d52150470453bf8bb2177404d8487277e5992cbbc055024265dacd6c7630b1566ae24f84a11d4d66a6a4480b2b04b10f4c1259a78dda1be4cd2c05500b2159acd1c2c30719592e0b4964ab34304648f4599f8392159accec4832ddd6616029998494fb176c2ee8a7cb33730e40588d3eb2ef177c2ee804132ed666612882e923fd39a61a78e68b32f0bacb134131821a04c2ccac16324a1664e02782450f5d664604c80c08263))))) (q (q (q (ReplayFast.packedGroup 6 0x13e4a814ddda4ba190ca014683865a0e6c38198ab0d0620bccb24ddb8dfa14b26ead4050705374e37186ef0a59373637186ef0e5a15f4295494d83c207644a64dc9aada16026e3c5910b3e26426e1cedd032a3e126dfc597221d36f65118da1144d0836120820c938b198c33589c49b731c0caa04db7811603accd498f490cb1c144324db3808201146d08a9312e6082c0588ef6917f174445f880b261136966d28a5d0b3a28ea516ca2f0b2628b26d3ca0113ee164c4f94da58b2616a451f4da18e1e4f3a51ec05700a6197432983048b6736842d685b3147936864c685a91325367621c940c9b0b060c19a97549aa7040421d84b72c12106a546c039009656d2486c07d010256848c748e187460e5463e489b8e921d341c347338b262caa175cb330e262cbc175871116690bae39982eb166d21f6151939c8fff16dca98473396661c4459a87010e262cbc331875311e62174399963d161d1cce5968b330ffe15bc5948711166a2be43898b2f0e02198c3a988f310ba4d5459888310d261b8c30c87330c26087443d8aab11362c3c1c792bc90f7078459647ff8e222cd45998713165e1c04331875311e62174bfc8b0e85d72be438b87010dc65aac9738b3111e620c442e87390c324abc10e93c5161d0ab6241858a82fb0ac41c64063896636a202fc6ed0df2159c21d959e80b7018c074800501e603b443d805b2ba6367435d99991b7e369c02f8db5079e17f40be8da10ffe368c088819d055a0bac20494bb2b510bae02f8db5000a0f8432b85410a7a36f46dc84bb088e145cb0042ad80b603cc0be8da100c6574c0768d9d10f666646d386bb1b7e017c6da85fd0ffe368c0ce82ad000a0f3c02980e91b3e0bac29e8db9088e09746d547ff800a017c6da83cf330a5b6c6cf8dbd03521504175d67911b105f6079805b10f6574c35d8dbf01da3674ccc8da700be36d42fe82ad00a63a7c0be42ad800a17642ed8045055a2a2a0bec05b01e605f46d742ad8bc636920bec05b01e621ec0768d9d3332369cae986bb1b7e017c6da85fd000a17642ed97cf1b4a178c0be81c703be2fca0becda30dda19442ec85db1b6606845f981c91219016e43d80f900b6374ccc88e8880b721ec076805b0d7a377202fc4b71b51016e02d96cd00a65b6ccbb8041013247a4084805f1c163b0c0d4887c80bf1bb443d809901d2361492a405b80a6010404c91e910f6666435d85df0bb20ab402d80e90dda1bec02f82eb24aa038c16588e1151a36a46a98109000a176c6fd8dfd1bfe381470781ef079e5334598817d0ffd36a62ed85dd2d3d354eac78d529b0b038c6a9d7fd33112a3643d86bb0d7a3b3a175c87b0132017c25d86ed01d21944546890d038e0bac06f4a8da9d2382a486c797331105f6002803f0bb2176c0f785e30f3e05f46c2405f90f60264029804123d2177c2ec82ad021253a402f4061879e101202fc87b3332017c03080e91c6a391c71281ef033a21f407182cb05d63a741a08803900604fa43ec13900be018c0028499097612dc6a98eab02820f3c3ef8863080921ee07b80f91b9a36a472a809929d23962002ce69000a144cabf47cda50a1f446f943fb8bb6177c11f82391c7502e6213924a800b39a4002844531fa39a4002989d1cde39a405c8005088a17642ee83fb090e1484aeb86590c921f34ae791cb04b6668a3e6c0050c321f34a348e69017256142ec8dc916d91f3673480b92b0a17642ee8005088a575c6e48b7289cf03fcccb4005800a3754ad8996d1c55137e0ca9288800b39a405c8521000a37c4af38dd509be15dc73480b92b0a3ac407c94611c26388c27393bf1b71139e0028e6901725614a3095e71be23ac407c8dd509be15dc01d87af0fa23afc75494a50fe6139c0cb94c7298207b4704810903364d6226fc4e71cd202e4ac280051d6203e4a3085d90bb617748e0843909320fec2908465090e579c6f884df1b7224340cb887b129e1eca273c0051cd202e4ac294610bb657142738db90f9a48142ae85211c12531cae147cd9baa139c48680051b7239a405c95851d6203e4a3085771d521f342328e690172561429095e72b861ebc0cb9285016a0034af247cd9cd202e4ac295c51d6203e42ec85dd07f6148404195e72b861ebc0348197298e384c94288672bca3824af6800d002a584405a853109ae5972273ce69017256140028eb101f23754a3085d90bba148424395e72b860fec03f84390aee384ca4795ec800b39a405c95851c2200142e68dd51cd202e4ac29461151a15dc0af85d90bba139c01d87af00d24a143e888670f9a0fec03f8e211c2657b443e948f1b6d21f675394c1298e00547038409299265ca3e6ce69017256142e68465090e37dc6db44e7800a39a405c95850a42570a0a5c7af250a29a2002cdd51cd202e4ac29461151a15dc6ed815f0bb21774002846507f6148404184e7029624343d987b50fe614c43e68ded1b3e56fc29b8df52c2264ac0f6819b2a691f362bb815f121a4a0c3da80831c2614c43e695af032e36d429e85371b4258446de47cd9b4664acad7414b817239a4ac294611baa2a342ee85d9000a119429084e71bde0fec041807f0aee057c9df9653018600a404487cd0076384c3d987b51c3e371c3e385310a7a58bc6fd819b02951f366f68de11b861274ce887cd10fa13926f7c57702be) (ReplayFast.packedGroup 6 0x1c141a98043008e0f8c51f87732666444452685010a561b8c00d994b14e1006e03a801b082e45549b9477386a6010c02384510e2e29fc388852b09ee140452685a50afe47f44828779073a28321f1c043008e114434591fb26d629fc4bc8a4c80bb11444d58665138a17441a98743059600dc2c98773125e24fc2b6856f0ae215cc4bf868b09ae557448188ff10d621cc44f91f522d25a8c25184a9011e129c2c1819501e60f8c02896cb09fa1f1c3e287a10f664a14134805c92ff010c0238a47147225e638892fa927f0064380801f125e118c1a989ab138a164c3b980410036260c523897f0e22264449f8979031e02c450d81771dde1d8c77a49798ce20114023807700f225e4c2186fb23963a943b19346930745348ae955c92f30d4c2c9838f076e645c8a681e1131524be3b983530b2626ac4e287050e2e01d4021804700f225e4497838f0ef2260c481890111fe0edc953882710ba47d425384f7137a186430d89b70a5615f4a0b81e1134126de38889b9284e2852497c9790ee611444d589c50e0a0d4c38b892f130626dc30c873906a6164c4e2871713561dc403a8043008e01e447288df11ba4a9c8fa938d282a160c27b816f137214ac2be97252bd126de4c1897906a626ac4e285930ee61c1438b89c1094e4e348fe88dd120a495c4f894ed136d27061a989c50e2e26ac27b84f9136e2704500925713e128064818901254e21744de49f1b37a0d4a4e0c9c513560d4c30d99bc930725e41a989ab138a164c3b987170ef2240c48088ff254e21748fa8839094e4ce427b86df137a186430d89b7130526f63828043008e505439b856d0a5626e638889fe936f0d4ca0b8a1d02ea282a4c1d4f7166124be1a98593138a1c5c4c1892f0ef1260e14183530b2611444d589c50e0a1c5c0218047120223fc42e91f5094e160c27b816f06fe1ba4295856d0e7524be1a9839d03ce24ba4bcc353138a164c38b92bf12f247f4482877925be0d4a4bcc3530b264afc48d8451094e160c27b816f02e605dc4bc89b9076e27c23b9c3530b2626ac33289c50e0a1c5c9fb973d071e05bc3b992bf138a0d4c4db8175140226e24bfd2bf13791dce4d583530b265cf40b789c5272e1b7c8f191fb0ee625fc4c58983143605d45044983938a450c479882711ea4a9c4d583532eaa1ba44e089ef2aea453a4bfc3530b26504c504477393560d4c2c9973d02de19944e287170e0a4fdc1c791e3272e1dcc515898302ea22544bf4a2b871e28024c1c3531306504c5014a018e9e1c04141837f0dd2162c4c8477393565cf40b784f706a6478c92b89c50e0a4ca44f88a0102ea1dcc4974a0186a62cc450e91550ada544450149f181ba01d4021804700f25d54374852b0afa16e40ea49c5b2fe258a4d5c9ab129a29aa4d5c94d1355270638b8043008e1c0c8a188f311da2174913873724be15b429584f70a02129c52549ab83ce254a4d2c39d079521c62ce955c8e030d4c3b887010f361c04022915b00ea011c03b8871134a2a441aa92ac934b0d4c4d28717008a456c02080470e0626ac53586633046280451f85a90d1657524d5c353134a1c0c38b804522b626ac4e092bf14022714521859d13e1280633183531b4a28ec4f8c68b2725270638183530e2e270433193f723f20e7450449c186a6290c4e091f8935701040239822934b01040238995b04625ee3808a9d008a456c4bd8a8e90e30d4c380804522b6010402392bf304621c45478a9d12f7291433191f914c521c6022915b0e020104023982312f627144388a6123f2290a438c04522b62714381875310e2369447691352aba26f410589ee92f729fc54889c9148e1674aae8903254e50544ff470180ea010c02380790e2226521a9c70106a61c444bd43538e020d4c51b89a512f725ec550499180ea010c02380791321269603a8043008e01e44cac5891323149ca72852c86a71c04c48807500ee26445508a0106a636ca4c8c70112f728043808a9f129a2a4c3829891142e0c949d7494d808a011c3898986922717449474701929a1c044bd9819122525ee03a8043008e01e46e6470180ea010c022804700f2296c4d5897b0a0215f4293870114ae291453188a923fa23dc9738a8f22b6162a380ca5b13561c0c4bd85010dde25340228701147e28e451d858f265628ac8ad89908e0325ec377894d0e021634bfe8dc713291c0652d89ab0e0625ec28080450e02293452e8a652656456c517470194b626ac380897b008e1c0c377894d008a26444c3c66f0bed25ee3808a5b1356253403a8043008a011c03c852b0ada15f4bfd89a5131626543818dc7256a261c8ad897a8e03296c4d5894d0dc61c04389897b2ff65ff42c68a651322295c5228a8f13e2298a532ca4d14ba28fc53589f189f264a24c8c97b2ffa1634bfd899114c2290c52894f113834afc4e24991a5ce23cc42e89912a6e28e24c8c66300ea01e42be8077257e0d5c4c889c129e226fa4c8c045132227cc525820b0ade40c24c8c6632a8a27c436f93ae92f726444c5899512f6266c6e386632a8a1b7c95f93af12f1296e4a68a5b122726540f3891294b71c4403a8043008e01e4bfd83bd0afa14ac37788b49357253400f8079135629fc5238a9d2ff6106452d856f0e36299445488971102217477d840315325fbc30c873c93e327dc4f789f11bc3)) (q (ReplayFast.packedGroup 6 0x7e078849d01a500762aa94930062107200dc03f08d210b49b44019a5aa49848a14009924e010c00d801900ea01cc03b807906ae00244f38aa1006e186400e8a950eee4b9c4e588ed0cea45ccb0d8a29003e0c1cbec92cc808313e42c240378086006c5508a9f0e16010454985f5006d0106021801b15421c2c97388f310ba58f450b40378036010c54f8aa115361c64a2c8738803f010402292e4803b0114023968e801301dc03a8357128e2714385807700f200742f0866325ce23d447992a7104e217400f86190c5a1ce4a0a97410bca1cfc36c871b041210bc19d82370d721adc0ae80370f7e065c00447bf808200dc77f8f0f01ee173448587b4801303ccbe48007001202cc3df94c0846f010401b8f172732065ca6397c91fbe0144484855d2161007e00e92e711e621749aa892114e2079c4ad401d808a011c4a6968f129a1a4c00c8075003a007c03b807914d6254c490823715161c644b1841d0afa29442b7904b217d258e00c89e13056288c508839330cd254e4b18a6a929b01d4039807700f2254c4a68a6c92a700644a9894d13c1254e385861912a62534528945924bd254e30c869312a660ac4a68a231422586c9d68f6c92a7254c2fa896383c2266a4a9c07700f225343164947808625ac0f38a7e927f0c9c97c961a8eef0064022828d0612082cc349026808719c402199830f321dda49dc3911361248600c801d00ee08d4bd1491b8ed219fc1c1404380861ddc00c801d003e01e448d86990e5653ac3cc88b5247a0efc92985bb0831246e021807700ea0d5c3bb8da10e9e01e431686710f321a4c36083071242246c6de8a2513d6280c598861b2589246e48d970713d1248603c8da100ee18b400c89e113ca278c30d90ca92370e4495492d4917f09c462740438eee1e6403b807506ae00641c0986900f2368445f862d21960104022804312363c5c14890368087010c0208045008e3e5477f9063204e065c2f18952917f006400e838130d21ddc3a48073003e01e42ed86990e564e6493594eb06ce19c4362865f2c7e23a402180470a4d1f0638694008f5b1c6cb754777803625cc0f38a848e03089c53b429b8ce21a4c36042978cce22fa107c20b05365a4a04ac3272901006e00d87ad13fe1eb46d089fb0eee0e843468921127e1c5cc3a8903103223ec2e88667228e0254338826706120b6c48387ab10221eb4146801930d201d4039804300ee01e44d28299052e03b41078f97032e24aa107c043008a011c03b8079128e1c0483f995308ce423c05a820f0f811c062268041008e1d8c24a893b08ce1c024a3c1971f323e6a49fc9fd0f5b2484146801930d21ddc18483a104ce1a3400d8743008a621449f871f153a1d246d08671151e2a5c33387ad0416176c34888bf144a40a4815844d06ce197a49fc7771242621400d987512062044b978a9d1b422a3a490c777003624844a38671127e25e4bd095dd060e09f44b149799242006c3bb89470086011c4d989c70e2e61d4480885d227a15b44e1856f12f226fa49fc777127e26cc4e383270e2e520249fc9212f4224fc18397070eed251e4e497a10cea0c1caee827d13fe5c1c5134921803624844e48a9d0cea1ddc00d8041008a1c5c4a38a2704fa0b0c1d09875060e44da4a3c7170eee006ca40832713fd248648d89210ec61d744c84927924e079c4fb492187021ddc4908307128e258e5128717074244dcc2a49478eee1a341389525127e0c9ca408717142524fe3bb82710d1a251a490c07700ea0d5c33887770d1a010402282c32562099430c8921127e251e49389fd0e2e5bf44f9493f8eee010419394810d961c5c4b196b3125f065c78b49218eee006c5128dbd0e2e1c14b8e87389237246c0f389c28eef006403a807300ee01e449081e713b91dce1d68776803724fc497868d0ee6006c33497190e2e1c8c509493f8e121c2c49f492f8ee6006c3348019139a1c2c49789db27ee2772497c0190e2e27923b9c01925b5006e00c89470ee6006c4eb89ed13760e844a68a330cc600644eb868d00820114b8b8a1904fa0b0c1839613140d006e0208047304624bc4a6801b0cc60e8400c897e925f24bc3178663127e1c2c0208047304601d4039807700f225345218a6d0b3a51243bd492f8082011cc11892f13de47e44f9492f8e1625ec9c1892e92f71c5c4bd477784e21dda4bfc9d923f2276a4a3c771003225344a389cd13f61a341d08da732764b9a4a3c94d00321c2c4a389e12686082c479882728f2273a4a3d15911da44d4908894692f7010402389951469251e3358019128e28d44eb868d145a57524a3d15911da44d40208047304625ec5048da52ab924fe4a689fa8beb19bc2fa492f80320104023985523c2275c345982313b117d602280470be91e8611393c48ee719cc33a89ba8e03011c83e876320e5179e2c99167094d0f8e8ac88b1229d0d4e02698ee80370e74508401980321c0449d81e7145d006600c801b03ce251a02ec87123b2450a00dca5d003326ac33289c50e0a0d4c38b85d10e021d0c00c801f08a2017400d856d07c636942318a3f0d1655748fd8903120229fc34b8671113e21743a482650e6e197c30d85db14e10f8e03a80791356271402e801b0afa15b4332870506a61c5c1f1873711ca4a9c2f392bf1386082c4fb43e38c32186ca0b8a708037) (q (ReplayFast.packedGroup 6 0x37fcc318be09bff16b4c474dfda96e447a47ec32d04d623f26fdc3b115c135b639496ea97cf3c840cb8fac91671f04459914e97bf178c5694bd597aa16842cd85951ad92f565ea8be70b1e2f7a5eac5990b262f526fbc5cb0b92445a6fac03f007a00e477c4df39be660fc69b4df3b09a0eb41d48c629be346240ff4def8e460d0a6e4c4f91b91355e2c7817708a25bea2d7cd570b5d37b60cb8f0a978f00c4019833693bb27742c985a1178d3736b229649031d371e7e681a51eb116be2d792971b0536f617993130cbd36ce41b8ad49b4f18d4367857e9b4b1c5cc874d339a663e92455c619321d0ebe1d785a102f222aa625d21f1fd52b4e62581e715a53686193835a989f16dc5604c2984961ed25dcc6ff0a4a2a861f08004953f44f49d69432953b0cd40c1837895371a24c2f4a99a40208d2403c39d0e460cb440396f911da1d5a4f5c45113d52a5e334950126712a56312966e952716642d28d8093f327e42944a9184f65a5a547c27931c52a2e33886930f321afa542d6372d0929fe38b85930ee929c61be94cf0df60cd45194a6f832a5f1a31cc63b0c724dda401c8af0b264e1a009c593115e1de43bd91fd2841003e01d815b01ee1e8a006c24300261f1c067800d001e200a536c1110a7659ca535c0eb18522732534c43b096e5ae2533c54d0b7d0d7636f835c915f164c482942d115e079c58f4a6595ae2c24b498b328fcf1f9c3e24a6382ee4c92530c17714b529763a486912439296e1af926500e623e4367875494af58dc0624a518e2214aa304c609231929363a298ea949704dc017821287bf284c1ef4a49807200f401f803b1f223b642438f8e948f3cac77e85fd1e65291631a857e94871a1496848b1873a27d22f4c66325ce22c42f4495994de079c4ac45e9807a00fc38485e8836704440d9817e80130024c164a3f801249ea51dc00924f928e60049948946f00249d84a358012465a519c00927f128c60049814945f0024bb6425d80120972516c00922f528ae00493a0945300249cf4a2780125112512c00928ad288e0049428943b002498b4a1b801245c2055c00901550f7600483dc943300249384a178012483250ac00923e5284e0049216942300248f44a0d8012467a505c00923452826004917e806b002401a40878012021a503c1593391280e57083091591280634997ea93ff64dc1d883ad19a9207e37c881f000927f63a5988693f7002437b8335066609f49fc49f78ba21c3419288d093e757e43b549f18012111c93349ef82b214f424e928093db163ca7849eb873a63ea05cc051017100de21980368f9b03cc3e6420f84d6083a4f4c6fd23a9279e382996093cb164ca0e49e38e3a0d124f0c70b275d09d633a82748d3b19d434e49c18e1227024dec695137915ae2dc856a92eb1d344ba49dd8ee266ca4edc39d17712766329910089d7116427549d78b4e4f424d9c70f1365256e080895a80c310940304131832604c200ec43d00390a6e3cc829a939f03b4b65445b8bba116a283c5073171273607598f4939719cca9349c98e0e54124e3c7412d412716215968a9387029c8db49c18e824f5a4dfc74527e516c639085b0937b1164bf449bb8e4e5c9a4dcc72f2a7126de3859702936761bc94349b18e0e5042403c39d2e851eee01f960487ff0914403401b87220ffa008d6310b964a344b5400b833e1eea003c46900161ef405a80070022006a05cc0f9017126ae234892682ab06e40aa810b0a821014ae040378b8e00da4d0d1572665238e1c095648b6719f48d041db80a601642d984d10b86076c47181e7122d238e0f081da876b25bc49e914312cd076e4d585b303b6014c02c84d10b1a297c5188695099a26bc53a8451132e26c44ef83b511c623fc8fa89a10b0526c64d78a750e3e1a142288997147a0e3c3be890111fe20c48fa85830afe1b7ccb18a0e935f1cbcbe649aba49e16ca4d0c17312a1076e4d78a8903b625da4cdc15f0e7516ce2e289a10b66266c4cb8a5f1482114c4d59225120223fc42e91f51362016402a81a51fde12747f849b194be265c02c805300aa3d3c0ce85870d9e1b5c27c8a4f0ac615b439d80ae9357014c02a81ab034e3d3a4cdc5b3133607844c649a18b8a2a245338a490b22266e02c80531ef9111622283f90c59265699c932111d5264618b9624887f2bd4975825f09d21a5422c84cb2d5210fc8e544c98992130c32f47d1812603b40d187cf0fa21f0c3f287f128c606042c8896a931715449e54983a4821324b52497f8c52471a4bdd31301ca038427a80a30d2e5ad24bcc499336661142c88be690c70024b0342e581fe4d7c070845905c9052e01c814a880b1f2443180d1002210124b9c3cf084a0fa24b5c1ad03d9258eb3e94e90a4d256e25b80e0915b04840de88ac92a7100c77d494d81ba1a8c1db93628ad70024351872f082e185c9348c970466483487581470ad5251ea6294ad091e0b0c2f796d4924f03cc5344921885a10d4882490b82ca152c2be490990ba20c438e8f6d06861864bcf47bf85a60b4482a47779eca3d7c1678f768beb002437b9271246d08de19287c082bb3ec40cb8f24828300b4018818e80f30404a504077807a50da03ac159028101ce41f926523fa23e42c280478c6a1d5a022cf6905a24112021c3ff24da5dea01bc15d0a7606e42ba92a111b1) (ReplayFast.packedGroup 6 0x43127e7c2b12ee93d467a88f5b034a3f3a9c4d953211d4106016802b2cae5c3a7a8c19f033a3d426fecdfd20051efe7098f9a8eef1efc3bb904120f14e1ebeb8388a7073e6c0c99002a41b483428a850b0a2640a437f520d903e48329bbd377154619ac55e537795762ad45588db915794dce248858aa6df11649174f019e023e5a9b4c4590cfa124a780c1971e014d8e0de9422818b026c0625117a22e07427dfcf1f032a4062799cfbf032e3cca9afd59900694d3e3e696bea677192432b848ca643192432b84949dff285477f83de9f93551c54e8fc8a63b0a2401a53178cb2663a820c2d520814afe3a58127257e5eb27e9c6fb0df23f4a984d4a30582133c13c962699d71c6c38e871919d54be6a5184cea5a705c480c4f4b809a3d2a8f9c3c921453e1e15992d29de347cc813824920d93b867788f87032a3b827d7c05b000a39ae3dd8e6a9f073bb40cb8f829f03079c0ec8bb29b473c8c0cb8fae9b3f64ac6cf81931b453bae77581971f011efe3df8776a5cb05aca2f857c9e5756247444e2b832e3caa128c2511c554b7e8c99723070d265e0ec81e7132d4b6e09392cf86d24df215ac2a3056a197a964c6490cb20b1295fc3bb03114ac608d818e9f4f3e9c0c99014a55b19349e952a1810e59249779215031d191e3239898a5370eec0eb52978e965eb215cc43d083d0a9615282b8a41b146424750c582d24d1279fd4b90d42628a39fc4891ba51cf61548489241918363a597a32fde431430646cb8e7a1b2c39f4ed79e7e065c76b528f814a039a945d65503ad4a260fa821893b7276c5d2839717554a0e38994caa4fb3f5c848834120893ade67d8cd1182e3adc68042bb85765a1a93dc64d2f9549c6388852c87bf0f7c01a5269acce1c4c10b526782ca5952709c15b1c25495633b975a9dbf00ec01f80391dbd47a6b33949b23d13d2e0288f4aa4a7055c7ed4f0381ee3c0a76cc03b007a00e476c524d921220ea920c459099924862138920903f1b9440f5237abc216f4ae34ddb8dd2376a90ec64f32a93f4e0958a109e8b177496448f1849e23c48df4f43809a3d125e8c1ad1e852f3e26784d108be10725e6c04d1fa52f2e5e88bcd179e62345e54f6381ee3d8a90bd4b90d424d427eecfdd03463f127bfc15b1efd48361f08005056e0af415485f32c82197a8f9c24b048e475481a51e98bbe1bfa8eac23f2ab63fc2862c3d908310fae01e85e308620faa7e9c051009e3f4a7a2c04f00963d12819d033049243128e3c05704a2021a8dbcf6b034e3d1a6fec19d1fa937de6fb8dfc9fd73fac2b351b1885a0fa27abd0031e0e26ac83f4f499e923d5c0d581a71e85468e5c78bef17662fa4cae8ba6a33f14b44fc96c7010d3c0e07980f91e0545d650b91749dab03cc07c80ed1da93dfe0ab8f7ea32f014c07e80869ec703b407c8f629da303cc0768ed0a2ff3dfc0d28f3aa2f70a1498e82fea2e311fcb1941b5822206d4adc515d8e5e46328abd11b0b9a44828aac19f2cb5453e1488ad29e97012c7a54bdf85222f7a88fd9a92cb50f6e1ed852ca22f5ff40714a07809a281a887c0892b0d44162ae8150a20319ccbb44cbf8b32163c5b54cb9997232fa875c57d0a6242fe46c9447293d41f621e9498a0e705942be504f807e4da26aec5951ab9412e3a585c2a0571e1c3cd50298c92195c2485021893a5a04a6a80609fe33fc41258243209d3fc681f824520d93fbe828824320dd25cea5489729fd706fc2b0440b8a7a583ca5d840a9f9b094411a4fc9a7c600d24ebc56f13ad27a619a89e89f5b1cbc2b34f998b264fec53f4f95844e37ba0acc34502b21cea6e1d2cf1b853d5e7e481a51ead3d260d0819f033a3d22006c2d100193b960ca81931dc93d3e0cf819d03463d3a0aac4a102a93e467c88ba303ce2a9a7c8c1e103b22c0a7c7cd611a32320c49d8ce29f0b4dbc0594f7d9ece12748404007885a001a453c4d70b22173c45388a510ba47d4b8f873a912716442b7889311513d96209995e95cb2d2c41b8ae49ebf164c5a94f599646000c5c24f0f820a457a77fc3ed00693be616583be9def19ac133874108a61a3c77b889f113223d493c86cf26853bde36d86cd2a892a961c88b1e87572a941d583a715bd2a9655283a515513bbe27c934f11513b7639588b49d9f15bc4e44ecd947625d275fca1523c93af6aa1869f0dda481a2fac6fb0be93ade19389e085bb0a64a4582dc9d6b4fac9084eb18a0215e42954ea98236510a51fc053147d3a961538e9f83ea084a74ec433337d3a2632b8651099939be08284412cc539b60af928a8bdf17bcabb85010dfd218e080805302d6218a734c2e92dc5396609097489cab0e5492e81792f8939269ea94329c87055c0af85449c6b1ca45914e0f8056383a715c1fb047138a6324876899871dc461b8cc29c47020c09b89f89987330c6214c4996aa16945b04c41990e16946484c379882164c2cc8c36988331242c78c409c4300bc09b4e1f839e074c06e85be9c1317348104e05864e382251ad747146937fe0938e0482e305c455a98cf176505c60b89571165905c60b8817916c12f565ea8dff17e235dc2d38d829c2343042e690b89c1f00a419b4e09864a3342653d417194d381e0fb82189c0b4e240c74cc38b4a30e265cccc30b26166465c4cc39982169465d4cbf9996330c2c78cbe9bff)))) (q (q (ReplayFast.packedGroup 6 0x523a047c091011e227a4acc039148e2562abed57d21d158fea0c8b32ac636304abc54898cd65222b17c65f2c6e6562b13c70729bd564e59a9593170543d687b85cd21e950663819418a9bf1c5ca6f8738ac231c843918ce6ac130e841cf8abeac0f13e42f3560590825772a35d46b321907d68c681f505f60a2a86fd0e70b9a437a279c4f309e2021a9bdc08326f5295e3538a56ac03448c2e49126abf313a4b5b979d0caa0a8cba655ef8f36449a52bc6b1020a295aaf6c74d04fa19d44b58a71038a4eaaaf5d0b52bd3173485d55e78b1a5d4c2d755e58d4e1212aeec79b21dd5586ab08d36a63f4c7c69a55d5956e2aec30d8ab89a27347426b8d12ab5b0404c0055418d4e5502907c675241d50cead694329c67193432986c487d700141f587bb1c65389e713819f1bb1574eb1280c72dde027c26755d18b1656ecb1292f4ab934bc4b4a865aab8734a40018cf0ab833f0c0cb8f36ab7f19cc13c86970586120cba655bb8b16144cc1155b9855255e423a865eab6b34dc0018d02ab5f59b4ad055a5aca6026ca104fbd9f7a2d9aad0d1bf319a46327c9c4850d893bf677e81971f2533ee6c78d2f02ea33eaacfd48512f6123aac9d93f170d4c7e98f8d98ab1f02fc2798496a883353c0588c52841f51040ba8cdd182e32ac1078cfaab0f05d45d3558596ea3bce58c817516593b8e7798f89032a3b8a779c19703263bca3fdc6910ff51526c568548aaef1a9cbb9521d8cf25d6a24ac6730cba0a2490e849509e6463a3fdd5050ff555c624986a70cbd362638b8397064e362489e497b820225eaab6cbef17d262345f5555b8d265d32aa0c6b10cbd54e693d82c304fe0f7a8f9d1f320d154de34b98a90d813f167e281a51ea5549e22584470d85510669b8ccb18a6340ca208d8e9e9b3d340d381a51eed3d367f381ab1e993f2e7e581a7033a40727e5cfcb03423f9a117c2fb0d2e08cc1179350aa4b111cb5d55058896111c3635501800a10c42128eaea9c31c5c38394e12e2953de5988ca50e3244f2a78c629282d4c7e0ba8d00a22f1d2cc0e931f222d125e3398496a9db4994b4c54e580a6016426854dd8666532619a836b1465531e037806b064152ee18e831f010d1e4e1dd87929b4f1d5c6d3875491631c8c45854b78cda2302a56c6952f36132a315c1d706d20742023c62b072e164c009916711fe15fc3d38046a95352b436154a18ce6616aa4dc39310d1125e24b86c4a93347dc3aa88ed244e44d4426548b87c20f8aa44c66315a55206b449489139951be22e80e284a31a841418251060951862bc857b2c890b8e17182ed0cbd515e5179622a86f2d445a68b2702ea2c4a008c09300214f463e189cc925f24bc7d14f4fa7a23e6a6e3c85f08112f467a78dc703522f42813c8d9080a1f7a7f8c2491fe246fc81353cf8222515a5e9c5a1286d16ae09094428b3f167c5a385ab16c1167e2ca859f168916862d08b750b5a2d822d0c5950b422daa4fdcabb157e2aac0ba8aa892f325e4c2289dd17a525ae37d89fa81eb03b44b5400781ea001a008c0f90021219638c88649a771ba469d48fd83064f3a26fc0f309bd0e9e1d388fca8bf02a40c74a6d82be29b2a2bc1572ce51f360cb87cc9947028c6514f2b9e564efa98bc651262d2dc63388b7094bb176c52e544784825b926c5c6952fb5141e22f8506862300f418849478b72362a33dc67b128d052e079814a9bbb16546ee543b8e1650ea460c399118128c63978a30a88b01f411c543795662afc2c98ab49abb61144ee8d5ca8530e641c98ba491c30e7c470510dac6e4432a13c39531ed50860eb9767024200d2a0ed3032ca538a63728e28a82b2b5c56381751589504e3969804a82316e43969817038e588aa06c1cf0aa20752a01c1c52803637483751d58e920e048ea454989a215249dfc6570ca2133a8ead3bf031d3bc68ea8ef0a7fb16e426853fb8e9a4ff29d0c74d06da28e437f51aba3564e845a8859316894e862c8859d16d546ae5ba8b470b522d8288cc09b2d2a0e040c7510da742463a811d02324f6656a7dcc65d03fe285a69dc6f70df6431261bccc3186e314a4b8c71329b924b64b8892d02ea24d2685d1191e6211a48864ca385e246aa4ffc9ff194634ec1d28d0a994727fc6514e2b9c563ee29fcd9b512ed361e83583c9214935ae6b5946f1b0e363a9f9d4852bc2594cb12845918150be61f0800505f20bcc2445023a4f60b0c32a84caa03317742ed86570ca2646a762cec327d63b14a6c4f5f82b604ca18ad6f303a10c4e18a8313010d32fe02a81d1122d31266248b75197e2d7a624cc49197e3d7a7decb1702ea2caa7d5cfab0326406232dd02303263ef2325d33b218a192c32d848ca7d73cc40ca90229f77591c19b81fd05813cb67dd81971e5943669d0976a9e6b3cd40ca90249f174bdc84f4f839b7a460a77ac369213d3b967728ef51f15246e48d8711070d246e48d83869e4743642348f2295cb2b945894ed181ee3b4276dcf83032a064c76d53e3824a07429ebcd9d2c8213326e9d9af1ba54f4e7ea81a720f54f460cb8f06a79f06141998034a77f567409353b1817a3f4c9d053af8326406a9d0c6810552197a9cfd39f211d37166e2988a8e7f1bb4a68873e9deb065c77a539fa08617f484053978d0209ec1614a8f951e525416152df826e047496f53938a3a) (q (ReplayFast.packedGroup 6 0x139614198d48827057406983db0f36104c9f195bb21dd104e3cd94f914721d34181948f2d2a0a8cb5b85bf0b5e43c20aec0d3030a060ca7c8a3907b6057427287110ce244cc28985171e025a7434a91df2a4e104c0e2837317ce0b1461b83091881104e3a69547006a28cc81a841306ea1cc498c44e58f3654149ab909e82bb0c0ca5a948f2a561e6c7c540d387b60c0c057815d0ce2660c899952b0a2e523cb4e8695153e1af406981c51bb1034e0ae867107b644cccc18a9f0d720c0ca95948f0a2e368c35e969d0932066c6998df30596037476a92e5212e10d427288770f86034c7b44a9f87b6057433891330a2e0c0ca95948f2d3a1a54388874902de02bc2b695270afa05ac685838f038a2f9cab08e65153e5eb2685c15d0ce20f6c8998517060654aca478c979e020f2469943db860653e4a5a96ef0e921c443388c971472060c1c0836f06d2446497286b51a160c84756876922a61af435c84991466253406e965d1daa3cb479982331db210d493383db1efe3d2c819927e9d5b19c4a7c8a39296a0c0c1c0832106de060c38887490a161d8c9fd93e31466253411987309a175bbc64b92e506d20dbca7c8a3923e619c43a483030b121d8ca82857d02ca48fc34a86c50cbe12c4474862a992f5bbc3388711015e4fd4b498c97038a3ab43b486bd0d5237642d78d0b2d12146c2474dd98e9240649be811b2d1256d46ec95c29d5b325c0e296ef27ea5a4c05787632b6a570cae08dd9aac216940018ce6992f0504a6196ef27ea5a4c3388711060653e479487690d7a325cbce976102365c0a64bc6710e221da435c86a90d7a530cb4987491a16325c0e18f2b014e4df4b1c811b0a5a27e47d993d71be65a4418b96f4992f0504a6186710e92325c80c8df326fa046c7d94d0b82821d242df85af2cae5a2428d811b1a16063c9be8d3d01423ab46ec4f29adde4fd428b87631e525a2e18b8382992f0374a10989b20fa325a794d6931e514fd6b7786710e221d240b78303015e15b4b7c838f038a0704b7d876927ea1a5497a9527291e15f40b4881f2d124b6cab08a9f8e2a2a7c65c53f5adde19c438896fb0ed20c0cb7c81c50e9216bcb8990e322a65a24154968b27ea1cfab89c3032dde5be40e285af0ce21c44b7d8769015e523cc0096890a36342cb3956fb86065bbc28b85890ec6523ca82857d02d624bab7cd6ef0ce21d2418194c302825becb7c90e3103e5c0c34a979d08b24432b81c6710e221da43a485bf0b5e454cb44809b05525a2ca10873f2dfb1a5cae356f9adde19c438896fb0ed20c0ca4796fd0d2a549c2be81692df15bf6181948f296a16fc2d7968926da361ab7dd6ef0ec65722794cdf31e5148fe2df9801247e612ab7cc0af1f6655ccada56efa96a05743cd83692b9263cc9f195bb306a5b969b690c6ab9354149ab9400a9ff16fc2d7865aa64b16fc2d78ee282bb05743cd838721dd1fee3fd86c4a2a716fc2d795c8a1c7592c28d816921c612320aec3030a2e1e6c8a99695071205728a9c79b0a2e05bc057858b070e3a6474d815d08f25c84992915329fd4f8e2df93e2ad3b16fc2d78be6a63f5b940ba931f2d3a33c2b72cd211a6a444469443158e22145c2c487631b86594c18a816503a153fea148d771b32360ca1a84f929fd5a768888ce6a64b5584620839323725584620870326494f562de858d2dca5a746b48d2119ce114c0bb93d500355b96b6596e4a0e341c45aa8b4716322cb4575906116dd41c68388d212dcb34646688d2916621ca48365071ad9635a46ba907119cd5b2eb6384f902ee1604b4bc89d24ca0d7e1af9696ad8f33c46488d7d20c23562b5fc58916c2644459d56b5876e2baa9d7c697062e5d327d8d3af1f615ace390871f1ae15aae77087631b855aa67ce819320095a9669f97e7190d5a666b487212d315a861c0944ea557348468792ab1a515a7e63a8c91031a321a8e7d2431981454e8a991ce8edf0e043b74f1fa8825d4478f56999a82310c648996f31025f9a8e7cd291a42628463a5153a2a635d46c091cf19314da62c49368ad2f5ef4631532584e24c929f1c5af2b810c563a485890186594c014959d062a4f8ab49d8f3020654aca474ee3a7d6145c77155c1ab82145c893568b81364754b4a5689a5e21d8c5f35687a75e3ec428b90eead0b58946e1528ba5160752b40c6fd2d014fd634b83c0a1c759a4b2c5071865a4fd2326c64d0ca61afa791cf2321c541b62018eeea07340e48385035942e0f7a7f8cff1206a091c83654299b0605dc69b43dbb23248141ed52a58ce24a92814c6e50df2613c0024ff184963fc25cac00507c240a25c9d429172a0e445c9568194560dfa9e8ce37293e0e649e887ceacfb1b9437d86f9177158ce1ea9632a29f173484b50cd800a0f849904f2f8b9a3cba81cd0cd2072453c78c56598c9a194c36153bd8a4e11049de48e191c2276aa54c6732951560e27486952cb2560a88dc4370866446a52bd72114ad59e632786550d85435686a9076a23f022c88f4c419882326a946d28d28c53536c888d4cace7343c6a7817519b95616ac280aeaccb5fb43a956638e3635dab30c1052cc25bba7bdcad70ade2b327bccf791ef559869ce84849ef317347bc565d849e3a7cb8956099f761bfa1d5c3ab2c115926ce08b5aac1358245704a478e421c8c58a4091820a) (ReplayFast.packedGroup 6 0x346405884031e19094612884f90b02225c44e888124ca150c00d98a50a1509466ac8c431a8233c46be866d089e0cb4ade407381a60c0ca5a825100e60eec1518693151e5f5c327828305121394071952720e6073a151c0d300e60eec128813b0e960c0ca7c827d06fe1bc437d83351a761a4c75f858b22be3b82039c25101a60c0c057856d08860e3c1de82a307120a9c03985bd2ba25d4c0648fbe854f1a4c3a583030bb64de42be81691b864e7420942a381a6110c34982510e9619d430685bd0c460a8cadd8ee12c9605a480c966927261e0435f42a386060a8c21e84471b1640648af42a3a9f252d42be816502d2074406d96531fa65adc27482a3054e5b548ad862c8c47034c30685bd0ada02bc3498c3704a21d2c9bc857d02ca05a40e886232b763b82311c6752ca6468427482a32dee5b5430c8a9e8c1b034c221856d015e19d434994b525ee0ef41c782510e960c0c03985db26f218342be902b02d23b9484f915f0cea0ac488695b91c6501ce61b907115425b1c0bb80728c1b0c0c2ed93990e564de4839911688870944069874b06062a3c3068389171215f422384431ad6163431186331b86145c7df4d6b83a60754aa996848c670324319933b0a2e379a5c4c16502d25a140e74a8f8b7a58740e986e30dde059483e95530afa362c2c589f88c1b02bc06986750d2609443a594b50ada30dc306858d0c4609e418b89b52a4e565cb9091ad151e46341c382c0951f1c6c39593810c3218941ed8d351b0234046c684f90ba21c14c0646238ada02bc61b825101a6183c83896cb0c45183e18193790afa05940e7904101c5183633a86930606074c0ea879702ca5bcc2be80292a4e0c5c07144138192463cb3094d1091219cc04f848c84a3034ca7c860f077628e40c186930826070c2de8a8f0c1a2e2414191dd04a2342e1c683769713034c20985bd0c1e0eeca7c81c31472060c547860d057252d497b818506060c845c48d0b1dfd2e262c591f28c1b1a4ca5a830324d64de42be816917120a0c8ee86b90d6618325c4d69524ce2e24685c38d2a8d2e26395926b046a5c3c4ec97a317124dfc35686b709212a3e34994b525ee499c18194f90cea09f493b91a50d6a2a3c11d8b891d7e2864aa38a9103fe0aaca93862d2daa11cc8f94b89a91e162c7d98efd1dae3bac16a834118c52a3e33a86930e9649ac395937913b2183411a86b900662a3c30294d123e52a7e38d83db1b0234046648d8d0e8a13e42e889c8930f237c39fc7a72869104e069860f077653e4a5a92f724ce0c0cc4184130e7e5744c4d832123e51cfea5a94f90606034c30792670776620c209984b071a48a222fcb891b01104e37786f10dc60eeca5c8693030628e43a5867504fa469435a873f0826612c11d8ebd142e117cadd8a911ba51cfe39f948e8c1f034c18194b52986050430781c5077a4d8c0e09619130e4de4b878a9f0afa595cb4a838902d25744bc749878ada02bc61b8141298605bc1819919130e362c268948f0b16592c9788eeb0a8238aa4c3cc3700e6261a61bcd751a426344673407395425b1c0398b898b463592550cd290b463462039c35f2d8e13e40394a9f8cea1a4c0a094c30e96176c9cc872b2e1e5e8c05392bf2cae1adc35c9497070e4c22307c0d30d260504a61874b060652d42b692f70c1e16340e185bd2cae261c93b93172d2a0e2454f8239060a193c9be811b2f1e1454bd6877f213d2a7e349926b0e564de49c0857d0d5a05a494b85152f1d261eb8790710c465b2c1c88ce68c4733441cc8c748c1f52d497b926701a60504a6183032b3252e4c41818f04726464371811b0c1e5a541c4978f1a66084c28989870c465c2c77446239d6e32aa307d599031e046c4da984b1b16523c2c583872f1d142ebde8cfc882719d418b82791e7e0b0a1b1cce7190e22fc6b84315992233c445f8d7c81a702bc2b680d316ea312458187072a222c62069c30301a60d8c20987490ce2660c899952b0a2e0c546e185bf01861a54ace963688270d8c069860e86c7034c18194f9296a142c20987490ce20304992836307020c8451d94dd2ea90d8e069850b082603041c193250e9202bc0ae856d062e56741508df32d6e0d8cb4f868d23c2240442e913d196632e48b28cc086c705746bb8d371b06353c665942909f26384383832706c5030633887491f9e030415885892606027c35e957d15421232209c413060653e4a5a8fcf05620e2451b83208a17034c18186230e9a142c3388381153e4c9434a95270afa05940b48ee11b3e5aac3628b8906ce197cb1088e903a12a7e338830329f22a7a285c6230e9a034c209879b32065724a82836706ca15f40b48fc10a2a142c2c5848b0dfe3e4c34887308c47034c1c386710c464c9434a95270afa05a45f3d6ab1dc92e260e784bb03a5188e1c386710e920c0ca7c8623153f03248c7939d0b1200ac01490e3103e28cca7f4623870e19c43a483032b3a0aa431185892d6e438ca7f4623aca6457c34a86970b7e2e22307c79b2d0d104e3cd8ee50a2e3cd21edc7032a7a50d20aec7172cc5034e18194f9296a02bc1ed80d30e9a28e40c1815d08261c44338998322665a4c35e86b90a16144c28b8da3267a3b7cb4e849909ca28cc93392f72a8e0ccc7bf81c503821bfc5f384d11daa1cc46b5860f0c4618847a1927f212d))) (q (ReplayFast.packedGroup 6 0x16bc51b816f07c6169461c8d550d1602bcaae890111fe209c8fa85870dbe32ec38394df0c324cc43e08d6e8b4b13e42c391fd120a479cc9e8ce287c735a46608c431ab21c848f38901104e2174057990f0c324cc46bd823719e1002e0c6825101a6118403983e30b4a002c369d24f09d219c43a68711260654ac2c4862326d25d4c4de96b72afa434c515836b2942181c5dc400b88ca612436998490016321c184961319cd002ec24872109f24dac54992d1119e190c31a84531016240c4808c83103222041d0830911f6390c00582988da730e4a268c348b4b32445c48c4288c30e04a9540d384a219c40c6874d01a6118451d86972fca19c42d283b71476610c51e8d8505061d3440689df333620542df91df129a28cc18382330da5277e3388a3b3086113439084f926d64e342bf863d0d16202c8fe8905327a305c4ef91df060e5e4c66e49df8b7e34f40588814901b19c42d283b71476610c51e8d8505061d346218d41016220542df91df129a28cc18382331019205679b8f310ec63c822d2c3b71476610c51e8d8505061d342d791df129a28cc1838233101a1694369cce70da635c2406ccf11afa1b4e342961288c30f8cb4c8461187234fc64396a504ce19b4228868d07422054369914888c31c8427c846111fe47d49518c2f227231fa230d93d30ea318a1f1ccc31712310216bc4f911524a8c69e40d384a219c40c6838101a60edc8e140d3831a0944057827d07020d3cace86710e9a0f8c907844d08c257dc100949501a6427482284c92bda3da45278a5f13be0b5c9b540d382ba32e4620870730ea2404413947901a50f8e2d785bf213909460c6880d071a35ac1288a3b1b0a0edcc929547147a2852128cd6b101a063454f82511aea3264390913884a319cc54f874d1a9a232414388ed244e09441f18a93197635a4643870b23d60654bd543e387c634da128c8c911da19ac2d79849152609446b48ef71aa935ae406838d0b165812406c80d0cea063413e87430e9a35ac6a68d75199232648dc8d810e4265bc34683a109f223fc9b589f5089a359490785d91a0227dc6c64d6b8cea09f43a68a3b1b0a0edc34b83172e4226d49858a1503e60b0c3cd8f929a9b35346b58d69190e47349e14d6b8e422a4c476875727be18bc8e74d4d8b5e32e462091a10e165accc23480d831a368c6a68d7519323604390868d101935366a68d6b11d9368e2c597570b5e16fcaf74d6ba26a489c6b58a931ad234fc643996f0dae4a8a6b5ccb918821c2cb0898469a9b50949ef8cb49a6f32ec6ba86730b1a4bd4b128cc53046522c6b74cc587f23312549c721226a1dd43468c9109f24e321f1c6730b1a2a4c2d785a519724bd427484592c4a12441f083f907c635ea54fcc51188630e454f8c08998b1c4cbad4c3788b23b325c4d885015d2a7e38591da901b16949218d4c89a75f9c40693ec8887183462e418d89a6063469095611a52110ca958a9f070634846948d370e925674b9094d7089a641468c4a9f815e13e469b872118ea37ccc3a890111fe241c42e91f50f5632ccc8783cb0c3215fc18394a108a63462221c18d2ac24aac8fe89051a6e64f4668418d888602bc0ba8cf119ce55cc0c646418e8e1902547cc91190e320c0bb8cfe91b713e4c7046338ce64bd4bf18d8a8c471bb4b3e460f9956317449d8cc48c1b4b5446d8caa8a1719a43318d0f22c234ba269c443263e02ba221d5b5015d094662e8c870e164e52069cce70b4a33c2039c56d015e034c0398b550e3609441dd8b61062a01cc5aa80d304a22d8427c8745015e1c6c2b684430b1a16f45a384d320da2dba269c07329f2034c1288b610ada1d145aa84f9088616f45a384530b1a02bc5b9870307764ca459d8b192ff2237c8fa858702de28dc3074443815e0eeca5c8b1916de174c4e48b0284a302bc0398b550e36034c2b68b2d04a21c44a7e87990b122d8459d8b1909f2114418a83bd15d64b5441f893b23fa60dc5b743158f323b749118b6f0b1a16f48368b4684a301cc59680af0ada09445b942a7a9ea2db2151d8e716310946c688b1880e7034c3a58303296a01cc388825107761a4c33894fd0f3222d476e85130b124a1c91186f10dda16f4c008a8b0d8a112c31684e52eb60dfc32f80330c090946039871101a61d2c18194b50ada094434994fd0a2e162415383bd25ee0a8c9ea85db22be3b6a151c7990d261d2c151923c854f01cc06987990e2253f42c485170d2609443a58303116a0a8e376915f1dc90946039871101a61d2c18180af02de1a4c33894fd0f32660c2c4948f29860504128838f038a0ef40e0923d27321bb405382a30516197c2268315054e339c1b1cc87127635c218acd2919a231d46878c2716621d14a5b42a786be20fc8fe804118860c541848c9085471e649cc9919247a1bb4338869302de1d2c15184d109a61134153830705561aec7db850b08860d8a285ccd118ea32cc5988d2f1c0a26ea221c31509f25a5c2c242a7853649ec30c820108860a9ca198cba8887334463a8cb3258a2cc2153d433198232d465584f900850a8ec0086051f0e1b12128c0d300e61e64a5a871129fa050497b867133060c0c2c4948f0d2605bc3a5856d116a3b7491187150dda64642c685bd30021814362865f1f0e09941288d2119ce666c1c88f0a84a309446878c271662) (q (ReplayFast.packedGroup 6 0x2bc38186e3025e1d5447988ed10ba489c236850b9ae2339c9aa8d6f0cde142a236c74108da13e43ac88a91ac2174c4d88cb688bf35f46788d5908be32442018687044e5d6441e446f815e1c0c3aa88ed22e61fb403982970dc61bbc005812f08de16f42d2480f81ba48cc1de858b24ee0e2487690cf21ce14cc1c88cf131c23372237c0af0e0604bc3aa88ed244e45cc23787ed9a4235a400d8ce688df1c0c236846f09f21d648bc81b48c1b22ec67e8ce319ba174c3438a772f1a08744da8c168b4b0e1c1a79099213a14ec29b8fd7212a555c902852a852f002c14b80af0e061a4c90a858d2a8604bc2378d7119ce1d54479885d26aa35bc33787130a175dc465d446f8e0611b43aa88f311da217491388a90eb20b5c6b0963d26aa1692236c7031afa33c46ac840328b6186c6bd87550cde1c4c4798363aee2330214bc00b025e02bc3818ceb052e605cc0c838f06c650d447a88f311da22ec418885d0c1a2cc46688c750e76089c34483490a7a180a14bc00b015e1c0c14b850b1a410a5e005812f015e1c0c23797fd0b1a1fb4236829688df1c0c3aa880f08de06d2407d6cb0fd90a5e1c3829688db4cb423642979afa356414b840328b662342c590db0c3235ec902880b8e2659ba3f6cd291a32118627c932d24f10a5e6be8d590806516c30d8619052d0d8e6908d6914c2321a0f1c3631a4104be00580af025e35d438d872b199234040f195431b0208146b2874509f2118444b927888c30c944898d8d088719bcc8a41e380160d3c0978d01015e34d41c3972d077a1182097c00b0e56110c34992150b1a550c057819b0e061d5438188f311da209c418885d244e1fb43ac871d2c7a5fe430c84372f4608740f18cbb064a04bcadb834683c713e452281e28fdb217441888271ad23304678871b064a643c89e880d0c320804bf797a326fe0874b4783471af614d44e0475999ce22a467146d3864a2422306d173244e117c0bb835d86ba5eca285c75508df1c0c47988ed1062489c8b9835f2ffa16342368d6919e20e448bc832d31a214d44f1435f88be05dc1af444380161cac057870308de605cc0c838f08861d52237c00b015e1c0c23787550e061cac47988ed244e45cc285817708da1634bfe835e8a17142c660446d82ee5bfc236450b99e20e44369446f9a4234a4285846e888723cc47691730c1a1b4c2218cb28da73814484460d99a2183463146398cf233122d2d4f51abd140e39482270732415a0f1c4f90afe22a431f8cb703c6338a237d90b1a3111b63a988ed244e05dc2c185810c861b7c3ac4251840a0942230cd3519923264680815d25260e9492692d488bf324496a8cf0852f4cc46bd420588be35d20dacaa11a41057669a8c991b2624ec680400b80162c0c0da815d00162d545ba807318920812126c45708aa55a2102cb610ce21d244a880af0e0e0814568988515d628ec1418d853086113412686850d162dbc5a3894d0466289a126c4f90e421dd4b5f890111fe209c8fa858702de5d5419197f12455081627c87210e86081458c83250c710816390877511fe13e43a18b1913ee2db4b5f88e2836b002cac24199902e02ba0c6d33116d905760058b7316061c2c0058b7516aa476c5b0400b801606340da8199151201cc0ae8461146e326c629830904ce360c3a28ccb0cfa4c0c2c486d32bce16fc6b384530d1e0a5c6c78cc507f24cc401785270d724d24835415d801606340da8ccb033205bc230800b18a635dc6c184f9031a06d40cc80730b121b4caf38d67015e114c0ae8587112e209c42e990f0c324cc46c782371a0506d60058d99036a314c3358199331235dc0c6874d1996360c9f888ed244e22a46b396b7050e340c33988f31aee360c27c8d9919961d043948325122633146c741e38e52271a0dac00b199606640c6827d00163664cc48d770e9a1c2c6c184f91a061ca419296b70b5e26fc9ef4199801606342d2881518a651046a78d7700e6332c0cc8d830e8a13e40da97d5015e326c681834f2fce398c4d8880e836b002c039818d1aee169440a8c532882332c0cc867133122a243a681e3036a0a0c6c283b70d2e04ecc44834f146616bc2df8f14836b353c6c184511aee13e4629866d2882326cbf3880b1026489c436977b0afe50bc236858d0b5e135434a95d30d8a5e449288f111db606d4aab8ee683c7510433899890e9a1d8cc39944118a6326c18490011e0a5e6478941999a9e19b43389989150e2a0c0b781851b0613e4228977b113222748fe886b10221fb4a17846d08de5f9c0cc84d507c2326c0f281e3025a0edc34b98430e22149c29586fd0a064d1c2318763093225348ef86bf24fe08741838619040a093240ac00b031a16943388d4f1aee2a243a6838104fa02bccc1815d2bc6340c6c182010e8a13e440a8a7119960d3c2d785bf0e0e39cc9e448158402360c68180af02de5dec44b88271996203638394788b4b002c0c685a50b16353c1c68f1f18a63664665838d2ad65f5447a8c9b10225f9a2d2c00b1aee06346a780731b0613e42c58d990cea19a45448ccb0e1655ac99488f311da16bc418922712d65dec0b797231a060e3c3948325138e0d1429d8eba87c728ec1db9925147a28da128cd751b0233fc6b240d39ad249bc69f400b831a1d3412880d308c2002c51d8283076e6494b5b844d147a) (ReplayFast.packedGroup 6 0xe1c1c68693077609f4c38400d9ed23f5c0069044938f0e1c1c6972302761bec19a8ebe8a73430c85d85c7216914ce299853893831a5ca0349bf83ce0102281c7270a05246e42e913e8a071a2428149138c86232a484c67d186d23ee48d951891a709ac3a397b4919f1734870486da4be36e446f863527c1212e30c83fd2fde2cc2419c4531f31205610096c2875b0eb4a76886890270eecaa186f13025203e96a926128691d6627c858f137d1cd62b786db8e0e5fe236bc4e9249e1a5413e920714722e5415898c88dab49640e294508c830e3483b463f81ba49da307c16f2fa9183606396f10191180e01586388b4b3e840cb8f128b0f0d3ca004543ae163c221a4c4510cda174c1338689069114d634a962525ea574a297c5d30d122932285c3990795140e1138399064a5d2a269c7030e1632f2267c70330fd12ae13384530e8a12ac36b86db228a636a255c4530e8a49e44fa88990daa42b2237c3990d124fb2236d16b235d117e343840310e622ec2558d9514ed0d8eb1e8a7313c50d7e4649435284a30c21a4d50d2fcd010e0bb8042862b3c940ca901a85af3c6469981952562404a153c6ef0a550a8e0e8811b28bd010e1c8804281a70e44069429787426632069c70301a5081638b985483c70c1cc62415d94ee22dc8fa88a8825f46a420f40d3865a04bcc684073a3fa23dca1a400b801601045aa80d30b7a057459683bb2c9a1e640208b550016034c0ae8b2d16c213e43a283bb015e600c5b78b1900e62dcc381829715d60e64bc183251605057658c85bd02ba1e649cc94af16de24ec575415d96320cb45b980af31a21c0c1c8812fa2f2502c29a882f13c5034e0208b5500162d1c0698b610e8a13e422985a3015e05745b785d3163204bc581415d877602bc38d8b6109f21d1476e8b730e064cac59d916116da174497388f311da234c91383230b0e05bcb9140d380822d1c5aa800b165a1d1c0f18b6f0e4a034c057815d16322d8419684f911520c5444c88971176503c39a913082bb02bc3928b730e062d8427c85a326522cec58185d30e8e6234153815c83c7002c0208b550e56078c3cc96ad16322bac5b092d524da22a20f1c04116e601045aa80af16c21c0c15140d3877a2bac8308b188083002c02080d307761a4c3cc8671116a3b743ca9259015e1bb42c685bd03c60a0c901983b038654dc1828319047200cc981860483c74c0c0f18d711aaa339c6438c39069234fc34384d283c7078c3a284f905ae226444b881106be174c10289b1196a3174bf38c08840b318c60b97e704090d7e64a8d492fce31320f1cd591afa33c464881e319810d266738399190d078e1928502836b0f6430240d38082002c3cc80d30b7a59349cc94af015e0e3c0da8d2119a22cc463a8d2909f21d1465987071c0a5e0a0dac35f107620fc8fe81b5069213e40f18ce6869305dc3a387990b0a638431f82051362183a102d30319b906d66be8cf112763242069c00b00821e640698d211a3234a40da84f908a64c0c9558899112e21cc45d82051662100c34391310946186426a8a8a840b209c33880af0e22334469487450d261d2c2ed872b2f5a0d3c65987071c0a26c419d81931c2904be4d888971151034e00580410f3204bc1028ce71ad2006c0bb930303c620fca5791fd0b1a034a102c00b008202bc09787990e9608141de94af2d5a1634376834909f205dc2c08899113a499400d93030c190d266ac8d7d19e21a1c98185d31a82094462198df2581094618b9277136a5c84b29918d24f50816675835f08be20fc8fe88a91f1d04be3cc8edd27320ef42c6835f107e47f4981812f1ad205dc069412f9dba0e3c3cc93990b1a1a4c057835f107e47f454782710e2220ec418872b0e961c6c097832d06860874bd186170c4e1064b9d8f44825f33c40978ce282bb1c1ca84412f88a613e42974041801601cc349812f008235d46c9815d0776360405782050b7a550c3768251052f550c37786e30b7a0eecb26923301ba477c2c586bd0a4a481426842519a02364c3928c9904a20e643448227052e226444b88bb1062180c2a08348852f089c1cc84f90e4a0a5c419884b257a4eec4098c50852f089c344839909f21d142e98725103222ec9f6860318a214dc4e48812840b340400583bb1b0235d43928693040a359422984030d0e0a5c64c828306c6226443988bb0956365430143639aca36044548d74852f140c1928cc884a334046c98c990732089c6b990a482bb010469a812f1b2635d400580731b0205dc680832d015e09442de801b107e05748fe880e84a335d46c084f90e4a08146b282510806226444b86411176220489887350a85010614b80af0e061b8c097875511e621742858073052e002c057870308de11b42de83bb2c9a1d5447c87ab11da489c47a881111e604bc349836309f216942e98759246a03748ef816f0d7a010422684ce8eb313e442e80af0e061bb43a086930eb25fe44d888130c661bbc371858b29621494aa992051fea14ec29b8fec902709f4903987132d632d23acc0af0e061a4c6318759182e5eacbf380ad19ba1fb6c1192051b151d66376827d240e61c4cb58cdc8b4b16f41dd86ed0d26169464a9235246605bcbbd8d488b4b33f41cc93bb189a481c1a7858b21450d8e42e80af0dc635f467893551af619bc1b1446d852e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c3a4959d23aa0e04154872f29860504bd78c432b4a051c07e96b730961a5c65e848532f263e211cc09b0e9207041b494c30706324461c959d0e5e1a5cc6b823932f201f4b6a8475291d154e1a7976e85f3289c662864b2aae11746628a270eba1d240068515137e07440e996252ca6352cace846507820be49ba81690af2465c11f9557069e4dd48628553215e42a492981e50f75117622e890d838a233e00688ce88bb11744df85b9198a289c3ae8749001a145448683832c4a27bca06947093df0d9440f8547276d243633887491a96567446783c10d2e5c84b1b84770a0214b222eca27198a1174325d193023601ec88c445d937e3314513800d0a2a1174aab85b90eba1d240e796252ca6571cace82a90d2e28ec244937488bb555c2dc875d069e1d240e68a4d07061834486836706ca192c082845d28c2463a325d55713de146c2a7864a93df14047b184651772156c85a95eb1ede42ec7ed89ef215d29363ae86710e92352cace83c10d2e5c84b1b8a3b26ea11de23b978a9477153c8624a27998a19c4006913293ff09f4c4a48cf869e47ca3dad3712f7208f2323c6a709c70414542445d8d4e017c2428f0e85bf19cc3a6845d051255c20aad4c5092628641bf40c78d4e5982006c9bf09c6031c00689ff0ec61d6c32381551382140433887492d9a5d44ae696532db2567464184d12c6629442a4855312d637fa0aac64713fe1d8c4e089bf09c627fc280875b0ec619c43a4800d018e1454b669751291e567403e87b52e6e055439796f7293905564ff86710ec6138c0639751137e145400687b52e6e567414696532d9a3d8c323834f231a289c0aa98131476144c7ce803b02b6424c8c2904520be424421682cf04861ec20aacf630a021d6c3b18749037a0dc416f86ff14a2154c46780671f3a3f5c84e8f6902aa4252467cf7f213a3e748c2905f1ed242542e5803b234d1ed6ace9653013619c40a08c431872181434b8a728c8f26fc27189ff0a020d3c3b186710e92003406385312aae145c8c9811b0a4229142b1806d00f6054c376872f291e191c24c86950a0e4df40538035050e0bbc32f8ed12622317484c9093230a3c2423492808c8f031c271919300f6523c4df89ff0a020034522872f0dda054c04080830a2e555c2b18521069e1d6c3b186710e9214c49bd8c7f261e106c7818239005a0504c21864701c6084cbad8f431bea18b47f88c41119e1ed484c49c1869e150a006c4e3335a031c0e28c7d192e26fc271858b0ce21d2438899ad018e0714b66975119921a94006872f149a5bdcaa38293aa9a578a006ccc9018e071427199ad2ea227040e196cd1ec606fc1a78c7d1efe066c149800c9993138c06399ad2ea2070cb668f63037e162c1a78c7d1efe19c40e2819b0d861a44b64918d001931f64df84e30b1619c43a48711335a031c0e281c3037e16e40cd919302361484041808100f6054c9bd948f18fa1a948e5937d014e191caa391dd2eb628c43164c7d9e060d3c33886c30d2e1a4411d800c98d74dec02f9344818f33f4063876313ff138c2c540c79992138c2c5834f137e1d6c06386ad0d4a594c0e885b913fe5aa2539d405234a0f024ffc7490a425674bbc807f00fa01ec9a281370e5e4c54671865e818f031c27196531992074214bc29713fe3364635800318f9031e4df84e30b1614043ad86710e9233fc0a395570396157c5398de70dfe383c7dd80c699ff26fc2dc84e30b1619c43a48cff0d4e0414c00805f2ef133fe2719653039e162c1a786710a2a59e436186510d2e0f04a67837d0de25aa43ad87490c1a14849a295e3010249a250ec4870ce601fc03e806b23965344671872f143a5eb2006d05f24fa003267ec5150f360d3c3b198d899c73a94a5e4a1d86ea2872665d533047a177caa04cc9aaae3302662c5150f35330eb55879a89c714542714cc1869e5aa216fc51305bd32f617d89b52c49233e86e85c9119d29266f48a491bd60aea65dc74d306532e60028de30f76065c6da450985520af432f412b8a120cd409546e78dc61b9c2b24cb7a23610d48904cb5b33e1582659d01d032a3c9a64dc67f0cfa5d4264ac81f0a8d32463ae91d50705152e0a396f30a964e84bd74c4383ae07540a397ae9883310c62091150862441a621c4331885321e76981971e75320eb6492f895272a4c80b4c7f806600bc20d8083026d318e397945698bb425c84e85c72131314ec10946f09210a2e071828b05dd31366f882c2988710b421a910a988310bc21b910898730504a6183c1284130de80981931f4930d61ce872325225482617c5cd21b93026219842d21ad2e260af815b1f512a860578ccb195605d46594a9f9c3a06546d84a93832a3c72547c11f2c112a2e70381f724392a1e78d819520292a0eace8646852f0e5c14b4a778b9a3a72539d6a12a525aaa28ac7990a2a26fcc35834f070e426a28ac9bf0b7661ac39698830b161404522851525ea07045394515937e162c33985010b761a4c396988330d61d2c28a89bf0b761cb42808a4530d629ce1a783872d5114560de81412c46159421e8515149a106a530c5911ded29362ed97ac948b555c28b85649477140452891c1236928de21987b4944f013c0258f5c93ef3cf40c98f548c8f09f433f8647255a197a4fac521092121f6081887d29a111d623a90d893bf) (ReplayFast.packedGroup 6 0x59ca373c00d02fa08e4b4982ef85660bbc158867f33050bbe1c180b71f6108e611c800d28020714159d011032a3c5a150c3b7050649d211cc00d280600340be82390daa02dc97e4239801a500c006890d07060aa40be959d0cfe26fc2dc85bb0e9208e40e5940084730bbc0e783c10d2e0cac7c998c32e9905f60be95570dcd075607c968282fb1b9c0be89bf03aa243444d8387071a18ac18b831f05620a84159890f08ea660411c490f85660ac428b864b0ac61cbc6a9852118a6162a0bec17d0dcf00340ea8553a5fa24bcc79909e82fb05f400690c682fb26fc280800d03aa145c2c585230ce6154c3a6890d071a05f418b82b105420aac0c2818306da464c73d855900da3eb46268efe8aa70034c1c445b84fa4e720eac90d001a0754cc0940085df594c97596fd1f2508e6bb38a392aae1ad48c985530c561b9c2b1808300f61cbc11c82ef0836612c22d858a83ab24341c68387001a05f497e800d137e555c0e9862b076e243c79a864b0a2e1cbc2b18d5303aa162a487d9352ca505f60069011032a3c5c86382ad3176003485c9011137e14c40cd95571fbe05f48608e111d392436006909e8877140421d84410ac21b8c75848cf9e5e0654704451d87f21c4c295423b847608f40408e2088bb1d2428e85171c5228ea1ecc2bd2c6e14241ec803482fb00344df854f0a2e3b240be41d588ba075236bc0a501c514563389982892f600427a844114a105560aa823488bb193c95d440d8d2a5b5c36242e3a0ce41947fe8f612042418a107c4a128c5075636386752ce2125a0bececb27263f020aac97f047902de981860c801b0d3c0be80b703aa003435a85a4801b26fc28a817d02aa02dc22e889b001a1acc354879b0eba51c408d82390c464b3a0eac00d02fa14540ea40b7816e555c10782e2816f083c05b851705c714543cd8763138102de28a879b0ec6083c4e08155137e158c28a879b0ec61d24107817d001a1acc35e86a92326046c32585210106020403d86f10dda1cbc9be84e506ee197c0e083b7261e5e4424c828d212e3da484980b71e1107963a4959d10e90756b49879a82fb075423a81d502aa003428a817d2aae5dba0eac1e50a2a330c0aa800d0a2a26fc0be8055028a1b5c0ea82e32c4a594ca5d840d1b151b5e28a800d03ca1acc35486d70e9a21d4b058de690eb040c43a46d783ca003435986a90a2a0f0418b838321d2379c3cd87492c6d05f68b181d302fa0742325c5011489079600681552aae458c0e98515137e07440be85170d721af4298879b0ec62a1c6178521188242647eb99cd200905f617196252ca61b5c1e04155869e192c0aa81e50b49055600686bd0c9626fc0aa85b91c8a3b540df81e502fa1acc35c86a90a2a46748c9811b0d6a1e6c38893750106020403d87492266634c9be838106da0dbc1908559060a56848198fdb216a3c4c85d90af196e00e42e68a0682ab07943258ee103ca192c0be89bf0b72003435986bd0d521454aab8fbf316a073c0aa879b2bfe226caab86b30d721aa43ae88cf070604ec1bf96f50de21bf469d8fb70ace367429248cf862e5674b714155913643340aa968b2dc507961a7864b02fa26fc00685150f361d8c0f285430b72391435c879b0eb61d8c3a486b30d52145c8c9811b0a0254ac290808100da01ec4678321262e4df40c29547268e610c01a86f107b23faa467c74928f64df4aa396672bc5079628a879b0c965aac28b9557137e1454006879b0ec61d24325817d0b721acc35e86a9150e073caff88cf307a577c54996e30cbe49f406c955702be003435486b3137e16e432585150d721e6c3a48763119e60f428b86bd2a56148499e92991bea118c1ec81e50b9a24347918cdc921b092481741e5979a003435c86bd188226fc29881e52cf5233eb82947b2dc5192e0068cc52d2633143a4820f001a26fc2dc82e302fa1acc35481cf2aae3eac487904685c72644ae3420f801a1aa428a879b0b121d24081959d22bd05f61a7817d038a5df410787632055083e0be81cb038a00344df85b90d661ae428a8dc30a2e40ac3a4875b041e0b8cbea932f268a14042c4852101025e44aac91e92bc50b8e6e183c105ce5e5caef934505c61404041930f0acd083e0be81c5001a1af44df86b91b86145c54381cd1daa072c298819b0de2156c7a5820f2faa533c1be827d2f225bd409b81090a422484549815f0b9a15d4adb888d1fc601dc7e8420f839a072c4df855b1e9605f40e2800d0d7a1ae46e1851720562a1c3ad8ed5071e145429883c1062e0c64549815f0b121484b3785cd043602bc5508cfb041e287c51b8209205d05f600686b30d7a1aa40be864b1136411c7e7800507c24cea325c17d001a1acc899902a82fb0034325876302f9192e0068103038a1acc354851520561d2432597d5265e21d643e97788c97040c1e083170b120322323c1f92fe9154e9c9922c88bb21043cd42f98ce21d24323400d801a233a11cd7672aae046c35a81d72b32140450885630aca063c378836f05de152a006c2f908ba08e466286710e92003428a89bf038206f4899875d0c560e0c1e0959d0d2e635c13c97ad22ba0b0a2a5c5011772149443a856288eb0d3cbbe445d921a0be611c834f001a5df211cccc5001a14544df8a270eba117417c855304725d9c23a83832c4a18ac2a5947088eb)) (q (ReplayFast.packedGroup 6 0xa949ce40ef801a131c051807f0706264407795570c1a1cf4339874b2c6e5984c8f40ef9f560a6ccce858b0e9619cc43e86c4814700340f281fd0f32264403f83831b86555c051813700520f0c07789db05ad028e03f8383132207940068fbf03fa0a8c5438dc30a4254ac3cc85c5098e19c454f806d00f604d41e2930d0992460c26280a305020f7a1e2c3831b86059c7df8517152617340068dc32aae05c44bf86ae8547003403f83831322370c7df852103ca07f43cc85c52aae2a7c35e86b709da13bc4749541267a4a241e180ef13b640e20fec07f0706226a0f2c07f070600344c88dc31f7e145c5499557153e131c2c5855b0ce6148c29085110b8a170439689fd023e4d14545808300f6456c18a902b01de079454385cd2345079647498fe81df24bc490407f93220034077807f01e3386c0f3817080ff0f14006850903fa1e642e280f10b8614043a4867f098e58dc9f9955701de580ca9587110a42145c0f294e92ef21b5415196d500fe517467183c306022384848450983fa19fc0779982878b03bc00681fd0a1219fc3a487992e0a17141e2827f80560084014827f14650f1600683c511c20b5a44dc991062907f6078955701de264400681fd0e7a1d2c44d87830efe0d3c84d867510ea148c2888a8e913707f4006899101de406c877968702e2162c24190e48e7b1e6c2e185c51d36406c7f2853109325364a3b8f7483fb03c40778991153e3efc284879b0efe07f2078c0ef1322379c07880ef132200342638dc30cfe1d24a9582a52ef103c60778991001a3eac6e1828d0536162c3a58483090e11e4a6c8fa713ee012c0788fb120561e0c61b82b50576292446796d505a61cf45c48c090f62091c7fd81931f191cf616496a88a1326440778314874b51f417c43378cea1a4cbbc81052b150a96a2e96a885371e6c7d840ef870e0a6c3ae87632b3a226c4c8800d0f32170c2e28501074a555c51d8525054a0cdc27480ee854b00342e2838705361d8c33f959d11362644a6c84c904f20f144708cb281df00341c3829b0f3217142e182a3098e1d8cace889b051a1af435b84412d7612bcb9082a5078a238466580ee874b00341c3829b0f32170c28084c70eba1d8cace889b13223b844fc92710a521cf4164976e866f0f0c93b8f4911c243d40578bb300062e9a14dc999070e19fcace889b001a0a6c19b850885370e1c4d48589053626a44cc9557070e19fcace889b132200341d2955b063a0c5c4c1936d0a423d440f386af801a05c45de8eed201611a480443a5853626a44cc85172aae0e1c33f959d11360034263974d2b160c7418b918326da0f141d2429b870e26a42c489ef0d2626a44cc8517070e1d94ace889b001a28442578f87070e19fc4d489990a4227bc349889b2b3a00343b28517142212bc152920f04f612cc14d8a070f161cac35794009423555c30285c10f1631aa503d345023e01b4a9c49ef9352266428b9557070e567444d800d0a42144426385c30b8a0a8c257920f18160a947c39765078a1abc47090a693330e1c33f959d113600344cc89911dc926a61c3889b1322003479a867f2b3a266615885098552131c284974d2c6e3e4c2579630932300340c5497f9f8e06947aa451987c2001428c8302925f069c0d08fc692433f840ce9012921f120cabc490d83f2055247dc711192a51c228cc54f0a31233e7ff8f9690b301ec9a246eb84b659bc10c46e7acf2181cb9f45e9933217a44d446d580fa0204ad1438b8eee57ac5cd4337856202dc1c541fda8f6162c34085110a46047c37f9647066e07f416346058b825abc2e243a583163d2486088cf02e22ecc5cd8ba7074a407a2adc2390b15131e34986950b890a9e37182a6857f0afcc5e82c4862340a4a6842ef857a412c28493c72ef10a8e20b8fac8473608c290979c843700340c5966121be4b4a0ebc6950dd61bb42ad94d92482457a0becfc9030a00d20a0c7172a161cea077c77720f2415481d90ff1fce3ddc87b80ef062100361a782ef001a26fc1518141047205f49819751125e14043a495570d6a464c08d85f10ac61594040806d08221bc437686052b32075cc4d818f006a131c260823b050e197c0ff86770435181628a845d86d20e0a151c00d137e18140a0823902fa0a8c22e892f2da6500222ed5570a0202dc981845c854708e40e995570545181617781bd028208e40be800d137e14049819751125e117629886b52326158c2b2808302a64dec3978df7083647041e68f1721724304855846910b10f062e390b88547003497e4141854608e4bb3800d02fa496433f9983260650047e785530566555c0a094c302364d7a151c17d0cfe0034151838133050a8e0be959d0e9200344df845d260a51cc1e08c0b29ae09e4351800d137e05f411c87490a021c444a382a325fa154c49794c305fe5114a4742a3aaae0a8a22ec9bf001a23541e0800d02fa56743a4930305de0504302972085df0034177955725f90bbe11c817d001a0744a0e82b2847308e44df817d001a0bbc22e85530386071436a85b90a02464c98187110106020403d937b2f2219c43b599b909ca610c34b93fb0c0a1934182872f006665e222ec00d02fa08e417786d5056602dc2a942ef8dce00340be89bf0b7616e411c82ef0aa611748c988fb260614849bd8f171c2242e485580af08d2) (q (ReplayFast.packedGroup 6 0x55fc05b4129b31602da093c6510c921e6cbc440b780be01fc09380bf016e04a41a7823503ae5aa211ad44f0f0e5142094c0b7017e049c02f81291982075ea95860c825301fc09380b7299e02fc02f874d001a513c13e945129b20f1c50085c305f2501418b98d731f256bca5140b7817e017c03f874d070204a40eb80b70eba1d843c1877f2c6e08d20ebc129017e01fc1c0812700be1d340eb87610ec61e0cb1b918f28ba5dba0ebc127069e4bf2094c07f017e0e0402f800d03ae02dc09441d787021d343ae87610ec6075c2e289bd2d6e0dac2ac85c283af1d340eb412980be01fc05f838105ae00343a682e502521712172c76703ad0b5e0938fc083af131cbf240bf824e017c03f874d001a536405f81d705ae5e1c172999d05de555c28b860d062a1e0c3bf94d1054a01ec22d4315869e003487280a7015e2fbc5c78ba7099e2e6a177c1d7024e3302172c2d703ae02fc093805f00fe1d34a27827d0f1a53442c542d783ae614a15ec6a50d5a58da0ebc05f071a0ac415e80bf00fe075c23c91e50f061e342c342bd80be0e343cd82b10b0e01fc02f800d017e075c1c6847914024792151c1ab03423d6a0ebc58b017f049c02f807f0e9a02fc7d595dd03ae0a8c81587830efe19ccb91944f2c6e1ba411ac859231d075e03f805f024e02fcaee8fab0c1a513c3c390ee817f049c02f807f0e9a0034a6c838d04fa0adc15e81d7017e0a8c815879b0f065c8c4e3848905de1ba402a89af04690a8e1a790c683af017c1c682bd056e0ac403f827d024e1d3400694d92b9a075c815879b0f0649d409d9723234a58dcbbc86e9066a01ec1ec803502925c3c1eb82358bee0b5a0ebcfc10daa5b9209ac54d2e7d04a63398695208e4baa093c00d00fe017c09a8235288604a419a8ea92e365b3464d874d098e21d436286c30f321d6c3b185c50b86049c2a381d7143a5d44504967714a108d609a8841026a19c402f807f0e9a0dbcc7983812ea208d434987991f2508d602f807f026a0e043a6836f2ea25adc00685c4826b003402f813528860484b8d858b08f2122c03f874d098e6494a688cbb10fa47949ce837300fa5174b3a823524fa079cc148c16826b5fcc02f82a300fe0dbc3a6800d026a0b943cd869309123aa429342e580be63cc03f83690b0d04d603f874d06de017cc798369071a0af42c381350f361a4c36182c923e50b5e0f3800d015e3d34ab642a380be523c03d919328ba02441c682bd31e601fc1b4836f001a026c3a694d924ea0b5c910971b0f6a0a8a16bc07d06d20db43a685192c860c0c29687130ff61e6c349965f23e232ea09ad5e50121017e02f8135032b0d3c70b81951b550ace38b975e854b148c9a242398cbe1324947413580be01fc3a682390d2604d43cc87870efe5c8c09d86e9066a0d3cbbe8edb31b24d141c6806d1d7e66b211cc05f00fe1d340068239299e370c7df93a90dd21bc419a934500da148418a879b0ce217142e18507263a29c214dc66f2eb508e609a805f0f361d8c23a41fd83fa1c743918bf683fb2ea438b8baa83cb549c839413580be0d3c15940ef8d2a197c25786c4814f3f140cf819d1e8d017e053805f2b9e4674732405f81de01fc3a6800d014e07f437683690ec622d42e181352aae464c35a808300be66e209ac07f0e9a029c0fe80ef0ec637e2077c00d00fe1d3405381fd25de00141f086ed0df61b942c598230b8203bc51180f1a0563a62077c00d00fe1d3405381fd000a0f842c59823172a36a4b6d84650cb219241b4838d0c0a1af41618ed1143656c4040823f232649cc7bf8cb8814f03bc14d81350ebe03c4006807f0e9a131c053413581de03c428a40ef81e20a6c006807f0e9a162c077879b0f0619cc053c0a7054a0622077c29b01e2003403f82d70b161d34302823925d65adcadd84e908b207941ba80ef02690b5e03f829b0b1603c4006874d098e19cc4e182a582362702078c07f01e20a6c3b1876706d20dbc006971b25de1d342638605197628cc257811b0d8a0d3c2a940f185360e342c5868100fe0da41b6836f001a5c6c977874d098e5adc65d8ebf01e2029c2e286050b820f74090811b0efe27f4906851d054a0c7417286b9062e0d3c11a97a303ce0034057956d190e45fc0d58dec854b5964a4b82c285370a6c420800d05365e3c8c9807b0102046cba786b5233a01fc3a695dd0d260a9416b83c5287e5234aa0838a878b1d3427286b30cbd0e2eaa3800d2f1e555c8ee823505450b5e349948d225d0a9614d978f233a40ac84f429b80fe0da414d82a5054f62c4a7e42a5853619c403f836906de00343a692ef2e36131c2e285c3197612642648a17095e12fc29881090242046c76a8e2b1e9a3b5c7968427080a1f7cad48eea85473d341c5429b80fe00343a6838d0cea0a6c34980a70312046c1a785a485370e3433a807f06de00343a6879b306a046c8c9806d2e3628cc2e24281800a021c8ff81531b96086e3dd83eb1d5d07f6abd862283cb5b44a1f8335268d04d62e285c309d2608cb9f851f0ab103c62408473197503be935869f0b6e11642668791240a0a9a051c4af2a8101fe006899100fe0e0c07880ef0e9201fc0518383001a19c4263952b2fc903be051807f0706264400684c701de1e6c3bf874b026a18349c986732c6e086c8c7852310b104d67d5858b29a2) (ReplayFast.packedGroup 6 0x389411f80091c1601340ab933f279d00262988007000a1544c1280091d863aac04c961f0942375a05bc0070156207c0b48153088e02dc0eb8007015602f476381952b6239c20ebc1050daa021a0cac007000a0f84751850882a702ac0038eb3017a3b1c00285d90bb6054c1c595891d56065426b84691b76594c02f8e891691065600283cf000e3acc763843100b6194432483e50d86215442b88790f7a138424c849d1bae3914b298e25135636ea0a9c0071d663b1c00286510c921b0c0a984691b763f3c7474153815e17642ed8d470c36352205ec0072b2902ae37980070c4501fe08581a52375001eace800700fe0b9402c80550dda1be42ec85db268253e47068a59149e294c52a861b2be101fe02f80070bb2176c4b7896712ae257c03f870325ce1c6430d856d2a7901fecd382e500b201542ec85db128a259c4ab895f0c3657d2003c07f000e02acae58e6480ff001c05595cb02a6001c05595cb1cf61d8c1c680070156572c73d87630cae01fa003d59d03ae001c05e83d90cb2192416284c8800f02ac3248651017a001ccc386c30a2e075c02d800507c21bb437284890f36671c3cb95570c960e1c778998114fa48549ff858b0ab6119499187bb032a3aba05ec1d7017a640a0ebc0ab0a2e0ab432886490d86001cae280ab2ade1bb41b9864b001502f635b81e4815702f405581d702a656740f240ab817a02acace81e503af576405e86510c920ac4cce81d7329a1afa0ebd92f205102f632c864903ae081c10d82c50179086e0eb86510c92567427642078dda001cc8187630f36620c0eb82070996192432886c3055a17642ed8387330248549ff8d9f0b16528473b93232baa167c7134207b2061d8c324865103ae1b0c15686593345075e28c99030ec61adc0f281d70bb2177c1ba41d7b2061d8c1c686ed000e640c3b1879b31061adc02d86510cae1bcca299981070e0f7c4ef93ff0b1640a4af0997d2762372cc1285071c2e384c6f140b7869e054a003c0072bb102ae8148063820e018a003c0ab000e572c05b81538d7a39ea03fc2b100fd001eace800680c7111c12e4007871a02dc0558007020e018cbe78317063a670c0a9858b2db61194278805b0501054e00380ab2f9e017c18b99c3016e0bbc18e828d00c654041ee8005007e40a44f8815302ca05ac02d8fd31b56443c3d740b7800e194432480b70ec61afa05bc007015602dc0f286510cb21924c7986bf20564e1a05bc0ab05620792003c0ab0d72001c35d992f0c921b943b58ec1015e17642ed805f16da2dbcc468b72800f02ac35d86b9325e00141f0805f1d8240a4ae5800701821624ad58b3a800f02acc97805f0d76176435c8ec12052572cce38b6d0c320c1c00280b716e6198c97388f5254e2044ba081d715a2081c10d8299000e3ae210dc26704d62bac59692033311075ebe786bb0d720ac4bf08404817b3994ad884c88157567405540b7aade0792055d903015640ac25f40ab8156145c3248651015602dc36180633206017c002902b017a671c0eb84e507be016ccd684650435075e00283e10dda1be437985d90dca47a404092de817b40ac8ce8474816f640c05586b7017a1964815879b016e4e1a05ec00507c2195c32499ad2ade124205bc0b72b22194432c86fb0c920b0cad980bd06fe65f417e9237039e0b5a05bc26126d902aeace80b7015619442ec86490bbe1b0c0eb8219055a4b220ebc6490ca21b0c32c82c1333a132205bc0ab205217642ed844b2c763992055d0292b12133400285db330e0fac05599ad2c6a119402d81d7016e463471d8e6a816f075c1ef8fae815740a426683eb2b12540402f8005007e1bb432886f90df61bcc32486e50a3e1b0c05b84cf00b6075cad38fd301560224a9283fb08ca1ebc94280b51b55147e32886590c920e3416184ed855a1b0a1f5c05f330e562432886590c9205ac265857720561e6ca9386c3016e15f4cb6805b2cbe16ec71d82fd0b164c8c23a846503160cfc27683eb1cb51336814844b239617642ed963b047e562426699028a33514c73241958bb2176c5e881d1032a5752202c0051d72370420280068a1319642ec8649058661445694507800a10942168ea689db056c0ab8dde89cb00141f085d900a23a844aa44cf856e6672266c4cd335a11947d744cd82b6378a1eec3dd33323902264c4c91ca5132e00283e10dda1be437985d90dca09648f444c9800a17646d78e3117be3a5225fd5f31d01122e2e083bb0b7d122632c86492b62668a23ac6590df60dfc1c344059c72090472543df9c9e091c71643dd80a2012c6e843d9ab6239921c5cec30b963aca1bac2b70ea10dce37686f906e60024ba280990ac24efcbee4373ab8a1bb432886570df2176c2ee85652cd6132c706948517a22f5a15dc2bb2c5d0db6081887d22bd0c56016966a862319c4a9140bd801202f42c540b78ca2192405b42ef85626672172c071339d0b5e32c865105fa062c6e28b931ccd079600283e10cae19249b941d782ae3802094c4c30d2a12ecb5386c4824f07149d940f18c9e243205bc55103c901fe2c5868113e9017e05b86590df601fc02f83772b3a03c202fc0b72b3a0e3405b86510cb21bec2ec86490bb6017c03f874d0562049c09487872e4656cccbb81d72d9a162c361831108ca514cac495271efe18b411f8fae83af)))) (q (q (ReplayFast.packedGroup 6 0x410c0f7803d1e0e41ec5198f6703764bfc00e85f982be056c84483ff9f36145c845401d833608fc03e8085010228341308259205a410c0f7803d20f628cc7b381bb2006072484680f3211e00743f987bd03da249c2e485cb08ca4224842980114d2126406e964d0c2a42049cf83ff0b32327a00ec04f10021ecca52822b086e42042fc801d211128ce0799043009e423c04582d52aa21f1c40094db04560d042fc939f1faa0074844815f17f1289e25d85529447145c7cd4a1d81da4a3407a4a1b81e603b4783943d1ecd00460ad819300212846b298f66941312cc9bf418781f203b48428a3f1ecd03a60748fd5035242346fe93d3024e41da074c19b01d242340d681a3035e3d9c801907b02424d640508ef5030d281e73093ef097e3d3a074c0e903364d6483740e9940e42240cd80290212046409093832006067c0d08f6720f603a450884bb098a421484085cd00a22824a9a814f1f36422403d80df05ea3fbcb154a09a11210cc08c8f9b02122822508c1212006067c7b3811927063e6c0848029140e42240cd80e100f6040484285cd0866053c504c5312539281e0cd898b140d03a607480f901c212ec8424a0782ca066c84681a324e6400a4fec15702b63f549f78f9a93f312fc7b345239cc2041423f852293ef578498984f1287927d6a74999d121e09fe33a827e93e33c5c0ca8f7292f335744bc49ef8b9a42f24efc5cb0b9242ca33dd15b266254ac9818589056e0aac35b867a93b7602c18849c78ce214224e1cb3f19be271c4e188ff1072006c6a249c78b2635124e1d93d19bd270639193f6935746fcc6b49a98ce6116434a92eb099a0ad48744999994e32ba4c8c111068204fa091c1232529260e029805514f125fe9d6990e92f701549834975b08a61dc5ea4151824605424b5c5010e22151a3c9c79300152556b9792e10f8124be2dd800a924311342ac490d8e8e4742470c3972aba240442e890310e61a2c38b88cf11c1234e229866b11a623b49a148e98c4a4abc127969091c3050439c84371cd9233e07680f90951226e6198c31181e034c610487d8772312c9014257acba093c12b986490eb1c2cb0983cb0c5e4e9442348598b7e440a37ccd3f03ce2ce2073d3a30df2039a360c691255e475c360481f8d221894c7247cb95e21b94570800315bd1b965748af115d6207c573856f0f962b7c3948ae1065a53cc27c86e526062b8cb7593390ba2174c44b8aed15de2204312938a8dcb207c37247cb8f96207eaa485bb0e5a620caa488d52a920e3c2dd872d15c22b7c19694f30f322bc457987fba8166344280882f0ada61e44f147cb8f321b923ddc7cb13991ed65238e3516bd1e361ce8b168f070cb462c441db006597c20e476b8ed63d040cf8f888ed706b40d18f3888fb11f4238840a8ec31c0ca9f475f966e0e44591475b8d2a2f3a3a8c403001112ae34584aa884319d4210473d8cd2198c6a146ff89e24c4c93b46fb8e3a507a37cc0a508151bce584800315ed1bb65848af7073a50b219bc693066e6222375c3812e6a19fc13e94512eee27cc03e825732711b965798ae715c253cc56f98e715d1132628097fe82530da41b784c9280100160028128874b00141d2427f800a09fa051c00501450db6002836c817f001405f44e3800a138a15ec00505790a9600282a4866f001419b4239800a08e21e2c005078903be00280ee8dab0014539428b800a0a2a16fc00505bd0be600282f8818f00140634413800a104a128c00504a11b1e00292a48d6b001452b46af800a57e2356c0052af90ad600282b48d570014aa046a5800a483a15dc0050575197e00294c88cb30014acf4657800a55c2328c0052725192e002910c8c9300149fd4623800a5de22fec0051f0517de0028f868bdf0014bf24125800a04922efc00525b5177600290c48bb7001475f45d9800a45ea2d6c0051b7916960028e688b4700142f74577800a25d22acc00532490a7e002829e8aa700144bd4547800a27f2291c00522bd147e0028a328a3300149034509800a610a283c00529ad13c6002972089db0014b7144e5800a5ada266c0052c6d132e0029620899300143554123800a048a25fc00529b1125600294aa890b00142424489800a460a08fc005023d11de00291e488eb00142ac443b800a151a210c0052349102e002865e880b001437f417382e62fb21d4c3a916410fee1e7840887d719bcbb843e5874253ba1efc3a91bf50f7638b8723163d089634b822487b306ac7ec43adafbe2c820bed54702f90e2e39c8c290e750dd638c861f0e710dce4f199bf2ff10c7e2d687170e06452cb9c40ab8cea09f405542ef81a62be2172c39b13c50b8608d943e85af00143a693448563088430042ad872e2c3a109c6eb042505567e6815485331a341d6412f884204ba140d5830d8d08d618b95be843709f424a40f185c203c2103c381046907963748a8a83af111c21d419581d6447a0acc31f2b1d054e33a896a813f027c23b40bdac8a4a8205bc71d02b102ae3a68a7080b7014c65f40498852102a004c5a31ddd001e77980ae800b002437980070c4653e429882e500b2540402a805b00ae01240038005007e382c7238eab1d8e055c12283cf0bfa371c3d140098156001c002803f07c2016c40f8169017a3b1c21880b708ca4cec99084472c960414ab78531010e) (q (ReplayFast.packedGroup 6 0x422404c8fd502ae01340cd8111124e11945349081085214f4b0784df0fbe1724925908d039a12ec86a98a7211e01dc122902d056e410a0a5c143003a4a1407a908901323f5400b8f670336052c8018f5714ee0964298853d211a57f4840414b81ea422421985cd02863c1c07980991faa005c7b3819b0386423429d800d1cd9050e07a9089028642142e6814a8287005c7b3814301ea422404c8fd50a7a42040ea8a688297059c0a1c0171ece594c07a908901323f540cd8143200629dc0ea90848287050c3f188910fbe03d484480991faa055c02680171ece070c845908d029617240338574828702647ea819b11b24f3c8378f9b232a400a00ec0991faa066c3ed81b3003a23649e782291f3500763ed818720f602647ea81430682410c00e87f101ea42240ab80171ece066c73085310a7614f48469081098a571c17882f7079a421407c85cd008207b21e6c48514d1050e07a908901323f540ab80171ece066c1e78a39028506ce3ed9401030f03d484480991faa005c7b381c1039a400c536908c803b1fc478380f3003a003407a908901323f540ab80171ece066c0f694010b920734846401d9e0e03cc3ed87f101ea422404c8fd502ae005c7b3801d03360d4c0f685c9211a070c0e6900320f60f3c046839126da06cc1ff87e881330264aab8f9a8133005c7b3812d079a03e407990851e0e02644b1801d02ca061a1e6c3cd002e3d9c0dd90030326056c0e4908d038e00740cd81ed280217242e58163211228fc84243cd802e3d9c0dd90031c7a1fc2111d0bf1fa9005e00b80f5803a02d697b906e802f005c801908b01ea4214b668f07016a42340e2907b037e3f54006819b280246749e88f9a81eb422400680ed0336173421981671cd902d6844815f001a172407a87f3111602d4219821e816b0034844815f0b9203d43f9888b0fe24a143f787c3002e400c84580ed0336397c72e90852d9a3c1c04580b5016629acb2d866d04ce1a3c463842f043f15d40b3c531001504c62e4815f093e10cc2ba8887111621fca4385b4802f059c215809302de066c7cd938302b6043400b8fd507ce1f3c3e887e5211a05fc0e593d8802f3e6c086816f2706024c076819b07fe1f1c3f480d102fe005c71e87da802f10ac138868f02de032c09c81cf071e04340ad803b012603b4025819b279e0f3c394832d2e0e04c43ea974b0a62126410f82232496005c2118401079a1064840442b939e1f1c3e983e702cf059c83742b7849e0a3415b95db1e0d0d369b6906e82cf059c00e834c87ff1f4c1f3d4bf1f350f3e0ab9464850300343e542598a76171c74e41d58906422a0a5c483090e42140ea907e8193014411f924b0852109484480c58a2641fa00ec08100fa02148378a0d04b20984821902d211e07bc00e814b018a4214064908105021194845848720fe4e241e783e710b6214c402885f299a58a416584992b8e3df2140d08504c2052c12c902d00fa02140408a0d2086422c11f807d291e400c140815f02b6288c844428181f200f402787a30f86674450840c9a0de031484280f904c200740a58259205a00f403e808501022834821804f047e0a043d787f921160ffca479003019214843df40c9a11e40b483f96e7051a03221ffd06f04b2098400e908b211e0ffc243995287ff41bc130801d02960964816803d00fa02140408a0d2086013c062908501f208fc14087af0ff2511c981828d0c810a060ab815f02b63f54844964f1f35031600e8085018a243c84540c5a0de0074116819b09320964130907f029640b401e807d010a02045069043009e423c11f92eb0d2a56040628a1b287a400c7b394630f8e213c3d9962902ae057c8408fd520fa4222116ce6f0d2a148a0a5d08f086a10c4215908520fe420473783d5050100768378259205a00f403e808501022834821804f04c2423c783801d0bf20d4c116908d039607140e68fd520063d9c0a58435086e10c42159085211241fc840854d1411052e079823f00fa02143d1956302961f0c842846522aa126427a43539e9e467497f422da0de3c1c0798259205a00f403e808501022834821804f04c2423c11f819b147642241168431263641fa116c19b047e41bc130908f00fa02140408a0d2086013c12c902d007a3c1c0798a3b211200742fc838f24961ebc3ea87eb250a422c1169003037a145c7ea83531f3508b6783808d2bb6145c7cd810d02625ea40bf401d9e0e03cc12c902d007a01f40428081141a410c0f7804f04c2423c11f819b20f628cc7b3801d146e3f540e481bb211a400c97f8a3b21122914116815b07fd291621a84310856421483f9081096e0f542aa9656845b28cc7b380f32086013c3d1814b0fea1ff423285cb073208b48428a69273d28ee0af84370b921fd251bc19b047e01f40428081141a098412c902d208607bc01e8f0720f628cc7b380f3211e055c1a08a37211258343ef8143132228e629d90030386423251bc15720f63c1c0798261211e01f40428081141a410c12c823f146e3e6c7a790ea946f40b401e804f0a3641fc218924b0fbe2644114d19d2005007683d8f0701e60964816803d00fa02140408a0d208607bc0278261211e08fc0cd801d1faa055c1a082290ffa20143d187e1086e10c495b908920fe146c7cd401d833608fc03e8085010228341308259205a) (ReplayFast.packedGroup 6 0x6e5f08ab500be02bc33a80a117e21a4c3a5923d0f1e1e5c5f7838f0e0650d447988ed11f2209c42e91730f562e9c00d97df17661af413e84e305860804a3c8ba281632fbc55a805f015e1c0c3aa88f90f5623cc42e80a117e21a4c911838f174e58f41e5861903c5028605080af0162561c5d940b1974602c45f780af0e0e1d54479885d0e2e1dc43cd82b3321e5eec5cd40b1815e02c45d1870704fa1d3438b8675070226cc10080b511be23fcc8798750c322e6c34b83172812138cb6a40b5904a51e45d340b197d202bc3b88ab5174e02c45f7871131e24a1c1c08589073a017c5de95e32e6a080427f8beb016a46fc34e40b5878e25d41a790a4816302c45cd98cb242102c63a780af0ee24b9c479885d17463db430c879b065502865c780af01622fbc381934311e6209c0508be9174e08dc5d140a1971e02c45f780af0e064d0c4769135014202d45cd40a18cde2e3c0588bef015e1c0c3b8934311e6217447a886b0cd602845d98509089a1e6c05c864d10164cc426a83e108d62ef205cc6192c7a2e9a058c0af01422ecc3a68b8f0ce21c4405c988517360a0c34b80b1177a4c0c2c4933107f20fd48ad84e50cb21ae412782fe81632e3c55a874d08ca02c42f780c50ee22ad45d3834f073a3c5c785960b08ba5df2062c34f1e1102e65f48b8f0e0a174438b87431746539c3108ba7046e553c1ce8823105644d441688e7285a507c89e853f022a56da05ad211174d0286ac380ae81335dc44794079815e2fbc40b88f3104e08dc2218be880e71c4c01a83f1053501860058ab4806f25cc099401d809e4d2a00bc2f503e64dc200ad08b002a422428b8f9b003a421403c8f0701e600dc00b89fd01d2144c83f842d08d24d3c3e685cb10f2423403985c10932138200ec01d20060054844801700c2529c7ea4061802a4224030909f01d2111c01b908b0a2e3e6c03fc16b21d5018600a90892116145c7cd8447006e03a4875908b00c200dc00b80e9003a400c5568481002a422422380791e0e398403d816b28020da404c8f670142154c25e85ad01bd018600a9089003a400c84585171f36111c03c8f0701e600e400b89fd01d239840308f6700a6028408080df2db6256c98984f1211a420403f8fd502161504ad487df0192021c0b5909f02520e0a03fc017003a400c00a94a72111018684580791e0e007480180152112005c074807f1faa58d4a11812129a6423429890810942596c3e3884f00c2031203fc0791e0e022c00a90892116145c7cd84d501e600dc0748e5f1cba144c03f949f217e3e1483f87cf0cda119c3e180d1139a165c85686dc81333be4a404079802e398425f908b1ece00dc00e9003002a422407480172d9a421455a85cb211a01e400b84992d7a3df203cc01d20065b3484280152112005c0748037156a172c846851320fe10b4b1a8fd50316145c7cd80ed155e01e4298854d204e420203cc5c306061a7ca4785192d2900de00e9003002a422400b80e91cc2422c28b8f4f00be5b3425f908d210a3d9c24f85cb081a2f2200ec0171cc2007407980ed00f1007684580152112145c0b780152112005c4fe80e91cc23e6c9c1803b021a52fc8dd87cf0faa1f94845801d211a1f442e58f67210a014c08084470aa612dc84080371e0e02340c0858f019242fc04381651fa900de24189f6803b05bc9c18f9b021a03a48dd94bf0f9e1f0c3f287d50076005c730801d210a01cc01b808d012601e64fc8f06806f0054844801713fa00dc7b385c1098a420405c823f016901ce00a908901d214c42a88222806f005484480e9002e6744068908109325af200ec58d002a422407480171cc2135422385cf144e22947b391f51072024c06889cf02fe060493c83930dbe21a200ad077003a005c07480371e0e00e40798015156a24549f78abb0ade15c47ea8073279e400c8ce906e80e7005c4fe87df249608fc1a640159f36007400a858d01d2005c55a8915157615bc2b88ab10a0242fc7ea855f00f23d7ca5f810f2006062c3248ab30e2216040398abc80f300dc78380f30072005c4fe87d5249608fc461906e806f00dc00e80e9002e2ad42e69085211653a4014934920dd00de00e856d01d2005c7308ab5157617342b7908521162ac411684cf13ea4bec224871327122ada00ec05f002b005c84680150a6214ec7ea9745003a4e0c7a78e5920ee22b4a00401d802e42342e480e91569005684685c90ada005c4fe80e917ae0054840856308520074736857501f203cc0768887210a3c1c7b3885f045a521483f849900c1005684685c901d2005c1fe8ab501d242342e4801717ae15b44fe8e5f1cba422c00e8fd5006e02bc28885210aca41fc38a872d0e5e10bc5f88beb0aea56dc44480150226045442a83e911ae1c144044037a116005c7308f9b27063d3c25f96cd1ece00dc842401da11603a400b8a0727de3d9c9c18f4f02425b340c89077210a0da4098907a802f39840cd80171ece02647ea804d02ae03d484481431e0e00e4079814b210a007480180a10386422c84685c90a76061c5348079090211cc23d869720fe102c21782f11cda15d41a9888d1fde492a0c3c0f5211202647ea80171ece007480181c3211a14ec2e481431e0e03cc0cd90810ac610a40208e6c803b005c7b3814b210a04040a18f0701e600e400e928501ea))) (q (ReplayFast.packedGroup 6 0x1a7c69886c319e60c1c966416b85961cac95794950b7a52e41c793990d6213a4698873d02a35c5c654414ba5ce23d445d86630d12186c29794692c3e5efa0a1c0d5015e1c0c668827107262c645318cf0827b0c9c3c1413188b21a042054129960e2c7439a8b5882472d9cac68b5a81df0e6458840d581de0352089c3090a0503be75e83bb01dd035606a869f3056002a06ac0d5050216f49149757071903562c582cb077616f434f834f2c9a550c37898030e96035413e93ab30e21a940c1811323e60aac35e94e51f71044e8c491f281ab0b2c1dd95430de216f434f964d300660ac06a95331a1503561a782cb209a428c16a82cf1ede41a406a86bd064252d429c40f58b1e4caa077c5bd30061a7cc15863281d320f4481946681c315b49ba40dfa022068c864407983ce01e2050c0df0b12028438884c701c217144b583110f325abc5e38e0f08c637541df40e18b6e028402f800703c227ea06fc0a12572017c4fd92b901420f0c06f85511f95037e38893b727de017c95c80a113f64ae405083c31f95032607385d901c10286050871129fa028438883110142028e4b5876306ca5aba050c7490b8a02840518335066603243b1838106ca1d9c06f8577147a285a06fc36b0666197ca6380ee8193028c19983350b8a5ec4064869b30ee26bc14180b081930284051805f000e0ccc19a86f10b1217142c6994507ba03243e580f501be1de40748901160e2c2457b8b0510ba547a07acc0b142e015c34e40e9869e03a40f08aba81d3271c2578a17229e24cca70891681bf140438886772eb6496c28999a5142d03261ee9945000e0d3c2c485010e220b2c1e396a106f60a2406280df01920a6c03985133349037eb958b1e819365141ee868d0efa240442e8831120622ec1a780c903c22aa2064c0b52baa507c0ce9006818b2b0c580914915f502d641b8f6d160d028e05085c50a021c443a4840508761cbc2af93a90e921d8c3b3805f069e001c70884b9095e12ec2bb840b078e54cc1d587cb1e92416455482271571028628087110e92352c050840508761cbc02f969b016a028c1bf8671078e17142bb84af069e57aa051cd4b00be02d42e2864f06ce0a0c3b4953307561f2c87a86bd09761dda050c8410142008406240a18b8a1d24050952b06d61392050c6f11a96171428080a101462104062c333066a17141b580b081471c44037806b00da0b5c8cf40a186660cd438887490cee4d9cab2975b07e20dac01a80a303b5001e0508b2d16060c9c0038061072a002c5aa8b6102e2169c6e440b581422b440038061165a2d5458c813d065a4b0441d883105ca02ba050c0b516ea001c0058b5500c2028458c839b027a21f458c8711018a2cec003800b01421bac568866d16c2114405a8b750e8a01843a486e511822dbc9cc869924d61cac2e081510e9219c418880050bbe0d3c05340c581424c0a05ac0a1016a4c0c59d40b5800e2d8400587710b8602840038451015e2d5403085a700164e4447f91f52a2a06747fc40078142001c00d80b516ea0e8c9818b3b16c22f4c22880af0e2e4e449d3890110622c0c58c819d283d02d60509305168e4c0c59d844f12d61c44396800700362d842cf831125660d941c78b0302e23924596400781422354050871116ea001c9438ad1015e2c641ce8007069e6214b5a90a681431e645ba800701921e645ba80a1001603143e58b19242223fc8fa890110ba20c44818819016a54ac59d8b6108a20ec43468531033602bc06f816f0b0a1b3c36f84fd06c6050206fcb1912a202aca678ad130ee11bc5b740c98f322dd4050800b018a1f2c58c921111fe47d4480885d106202d4a958b3b16c211441d887230a62066c5a391ab015e22c42c191f70e721cec36f843706e50316050879916ea02d40628b6f0e3e03245a380df2faa05bc2368b6081bf1e64ac240c98142002c3cc8b75016a254400380dd0b720edc6c2954702fa10448ba40c58142002c298819b0f322dd405a89510ad62d1c05787172a562cec5b091ab089e64848fb88ff11c247d4596860f235d02e644c8903109902d6050800b016a02e4c358b74817302d40508b1907022b441ce872322722bac1db8a7a816b1d743b194fd2b0902863cc80af16ea3bcc00d895101422d842d080b5145254ac59d8b75015e4e4448088ff106221748fa92a30d9e1b7c27c8b5516324ea417297f90de204e42b6834f0aca159c05384c50b8902d65ba80af112a2cb41c08b0315a202d41d19391033a240441886fb163102863cc801b015e062c0b78b6116ea168438b80a131e22b4405ac0af16ea1c5c4a7894b16060e8c9c898850e0e240447f8907067e21748fa87ab138e077c0ee873b321e0f2c22684372a2a0e2a050c5891676114405093a681631d24338851e81430ecc58c409997a24fbc3b5407983b2006a021c1230aae4f2a00dc01b171e2e9c02180791745010e04c8bb301422fc4021801b171e2ad43cc93032732491c5f08bbd17d62e6c3a2834881332e9c0508bf1008602bc00d8b8f156a4b0441f926523fa23e440b8bef0f324c0c91c8be1177a236c5eb404380be2ad200dc0a117e22ad40578be100361cb45d38bd709f202645d980d300862fbc89d8bbc813302845f8801b174e1cac37180af0cea02c43cc8bef286a2e8c04c956c8163006c37192870161) (q (ReplayFast.packedGroup 6 0x374c329217045e5554a5a90a0836700642de81812c9a600cb2f814301aa0c1c34f874b061206cc69a8d2718f634e42b780dd0602619490b989f045e197414281f52aaa52d435a903105223c420d9c5bd2c3a1c5409e832d25820e4441d883106860874c328c990323079c3e54019827a00640ea8019061206040a180d5060e0644c018b310b7a5874371965f0d3e31c469280dd0602557c17d92172d9e48041fe92631a4506462de961d0dc6600cb2f813d0d3e064463c80dd242e0204945419196621c0c40b88f310ba58f49aa97f90c3215bc63a8d2f01ba0c04aaf85f3050a07d200cc1812cbe050c06a813d030e00646158c25184e1c0c0bbc56f02ed061e44d86f8803304f41c8832d0b7a0604b0e87152cbe0c1c0c380190e06034ca058bfd105e0374c5f82fa830f0604b2f8c3d015e2a5c62241818286035409e838f077a06040c881db113606cc19680d3225a061c1ad41b3827a14c461587030366450a0edc19103020ef41c7814301aa16f409e849903b630ac6128bfb18421c7438191430e5a23cc418885d2ff258f42b686190a02308c2b2822718ed076e0c88181077a04f40ed86f9187a00645fe41db832206041de838f0b7a04f439681c3030e4b520e1c32d17fe1c0c3fd419183020ef40a180d5027a0c24186830f0322070c0ead2c124ca23e446441c3827a12646368c7913aa274c38e8703102e23d447988ed18ea21ac42e92272ff258f44cd84370c3217342e4806918de31cc42193552d624a8c27d83e883230c240c083bd0286035409e8531032231e43818817036723cc42e97f90ade002a0c8d2c1030f499447c835e83030ef41c7814301aa04f40c0830918f63204650832d258209ac336871d107620fc932883110ba47f41a189e30272061c6478c9301aa31ec46d87ca830f087406a8c7b0e8e16f439685012412324c2b28c9d08a215b42e986450bf61b2a0c0c3bd071e050c06a813d185a300462b8c33065a4b5438e883b107e24ec41891fd18aa0d0c10e8c472412314499c8c3e82ef607c99941438b7a04f434f879927321e5498294af0776002c0f387cb06122b1c49d8ad4827b16f40a194af027a05dc3cc8d0082ef16f40a194af0f3216f40a180dd2ff604f46848cef2466338467c81718ade163c99c8897244e220445198091df5052e2de8202828704f42de869f0e96050c0a5845909d219cc97a8d8b02d61e6406a8d071a0205c4b2f872d038e05dc24884930a02144c2b2417798d21a2468483fd0576456c2808d050aca15b4432417198d2341c3448d091b160ff433984590fda33bc15d856f10ca456c682416ba5ea116434f874b15ea1e54975930504be515415a87ec829716f40a587150e5a05ac3cc869f0f2a0e3c1dd819b001605c40f38b0f16222c5c58a87cb0ade4ce49a6817682e333546338ced19be33dc58f82711aad05ae09e8c6902961cb438a816b0b7a04f46778ce11a12035466b819b1a0205c42b7888119f205de99c858f113a4494893924924ca145cbe18e371f8505ae09e872d19de33843c08171110204f43968cef1a02035466b87150b7a066c0bb883f23fa05aa0bbcd0919de34042b7839319f2163cbe190fd21f2492428b8e371f6905c66808ce1112e05ae99c8cf88297050c2de813d0d3e485491e8d0119ae31a468499691a0e33843a382710ba61a240a58d050e0a186c332816b0f6e114467c416b917221742ff925f0e6e0ff4677856d277105464bf961a829731a46848cd70e2632c4b0d8707127e20ec100885d11565a420a1c69f0e56050c33786250c26525469841438b7a4e643cc813d028633846808d090e5634142e8870519f2052c20794f1082e505c28096230ac21adc0b28a348297600c1dd813d19ae33bc94987ac828716f49cc8799027a34046848d8b27360ff4677814311023bec67c41438b7a4e643cc813d300631a41dd8cd71076586c658413d827a16f43a780d5001a0d3c0a19819077a037491986e30e2a49dc1c28257163e052c0a888f3199a329448d8cd082a31d04381814b11e621740a8816b19ce32ac89e8e63213a0c9c299416b91e62174413816b001a2bda0b5d709321e082c89f86192d2233a20a8cc03182e6434609414b8e064d0c8a18c0e828700343a781430f9504f6bfd874f0286035462f85bd2ff6319c381965f071e1404630943511ea23cc47688f91176209c42e922722e61eac1ae965f071e2744396813d18b20d6cb84863d079605c419d80f7048e3194709861d2a75050e06a814302a2597c1c7814b199e26dc654414b82963354a1a8cd50e06597c1c785010e821d2c47988f910ba1eac1e580f7061605c40068b3102d662342a3871319a505c6a0b87ff0c3215b4365416b994a21744138a050dd20c8c4a3833b166253dca07857109fa62ba0a5d65f071e26dc13885010a62126452d8177163e50d4476917306b60c8c36c85470e2632b40a58caf13321ffc30c856d07b505460a180d502a2079c587415182a20e4c52d89b702ee2bda0a8c14301aa05ac67b8ccf19ca33d467583930ade0f6c30c861b19e64cc466d866902a105ae0a18ce519ee1c0c0b586190c4a497c9ae8cf282d716f467b80d5199e52e41c7872b255e08740b581710cc219d4b6b9617182a032c47a830910320b620b8c5bd01aa0b2c667816b0e564abca4a94b9071e) (ReplayFast.packedGroup 6 0x3fcc1a0905c814f077c0f1802700da01ac02c805700a60154037807102e23d244d689a3130218540538691135e1c8c4d38619133e263c33180bc82e300940ef81e3004e01b4035805900ae014c02a806f00e20e3c02f8bd103fa26b44d189a70c2a1a444d787030c32263ca36925e80b729d4c5b8a0e804f07d4b80897b29c601640298055045207445e880270036268c4d3856f1b7e263402d8171132508a6036806b00460084029805500de01c40c4929b1b990106020801a8447079c01241df804a077c0f38a8083eb017c01241df804a265c035806d00de077c0388dcd03c70094029805500be07420efc025001a4bbc0ef806d0046009409b806b00425a848c78be683bf01bc03683570046009409b806b0ce21d2450092ef1db65aa4bb795cd08f2192a013c05300aa009a0edc0a10b8506468b78774831f016402a90f31fd214f487c41878e426162053c05900ae029a05ec56f0ec1029e312861480b7493c4c4402783a22f444c74025831e0e3c0c3896f0e9201b40358059004a01bc03880a7126602f433f802722fa506c4f9876d12ae1b8c4b3892b03220c943e589bb32be257a013c0bd030e25bc02b80530f324fe413e80270d2e09da013c933030e25bc05380bd0f324fe413e897712a219fc0c7874900d6008401387cb078e1a340cd952b018624f4afb8949058a11444f5936b0d520a7c0b7894508c616e402d419184f20b0416382ed06d902f605e8977123e029c0c7806d00de259c9fc8355310a260c49183b7122d02f6499818f00da01ac029805500de01c41aa81910f0e1e143c097f7017a016a0c8c0a7030e14544b740a7814e064449c893327f2063ca7183bd12be24ec3e54191831e061c4b783bb076e0e044bb87cb123e62144b340a7831e008c0109191122e01b4029805500de0d5c053418f8322008c010818f00a601547a498b5122d06460c889172ece62d40b7894912ce076c4bb871703be11b44a141df80ae25342dc87cb314225120eec68b1065076ea7185bb0b7a257c4a889451286070e39281b38ade1d420c8c05300aa06447a441878386014c02a818703b6245a0c3c18712ee25440e1805300aa06cc0e8976712be05bc1c7871f27ca25220edd2ef17a1070e3a789510b1a061c4bb81b312be495c47f87a7076a493c4a19499129106ce0c389770d22259c4d78703128a552c4a4419183364bba0c3c1b30e9e06440c3894500a6015494d89671266034c49c41b38e9e25440c894e312be061c4a287250b7a25244a1840312ce15bc0044191922e4bbc02980550321061e011802100a601540c38917031206467a48f5120562f420c3c0230042066cc3585bb031e016a0c0c66b0ee61f2a0b6c59124f105aea5893b70a4e15843898d9c82cf1c9c54d41519fba06a40ce900e81af505c225920904aa1cbc34d97cd0a0217c40b2808702a21344ba380d71371054628085f102ca505c397869b2f9a112c904825509de021a0a5c019077a18fa098c0f101aa05ea078c5bd003204f43cc8813273252bc00687cb01e22df449d8b3281e31d2c34f813d003216f43cc89db10264e6498294af247a1c54078800d0f96036c33a92c70c461e541c7834f051a04c4183918b000e41441e582271092217409441318336126436284b113e103c600687cb069e1a942fb80f12eca18640989051044e2c1c0a88b308263484c9628b7c81b716f406d87990295036e00c869f0e9604c40b382a901b5059e2de834f1b16493c97a801908b21a7c23b867530465e7421c83d5083a071c1c3855b2b7605b4a5d82bf2941036e2de84e9069e11940cd84990ee2427484b818109ba21dc43f81670b6900662de819b0d3e12643a5877100321194275923325ea13a433984e51b16036c0b5879901aa328c145995900660d3c1c29045205e013c120803d0302061c9cd800a830f425c84e818128ea137484c8877323221fc29885b4830342742e5909682d700642de814ba73205aa00cc0190296060200cc191030e16f40c08019027a1a7c3cc93990f2a0eec4df8b31002a462cbc8925120a2089c3e54191827a0e440c3801900160f2c423883925aa06420c3cc4f0303061c39697fb027a06041c885bd003206cc954839125824b540e141b3830e4c14bfd8181003204f40d98417282e1adca0893fc836753ec0d941d5917e2df20d9cc01117e31520c3c1b3027a06041c8832d01aa00640ea94fb030e076c1e58c01108e20e4a4d41d5836604f40c080af225a460493288f903ce07544648b8283ab060409e80d5036644b48c0926511f2061ca128c56836716f434f9819077a52bc39581e28303035409e818103aa07740ef8c250366002a0efc5bd027a03540c081d503ba077c38180190d3e61fc0ed838f2c9a600c0f18c71036631d20f1c0dd2516020c040875b0d7a4d420efcd0d0366343a0eec18103aa1c0c09e80d50032597cbfd838f03b631b4c3f8c2083b70f2c8b6914283ab06043a080d5003204f46158d111a5619ac22881d5260a597cbfd838f18f20d7c46088f5166220649048417282e087435b82d901964ff20eac0d51a4a2a5c00541b38e0615bcbfc88df0f4e205c8a181868303035469a81e71669050ea5a8303064100660c098032cbe050c06a8307027a00640d98c2d18ae30fc62a8c51072215bc0ea893b180107562de98032cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa4bb88901022f2f4cc9e407393d62aca02cd3df154d00860108059157a04745518073022e0e3c3c38abb102e23b48b9822d0dca4ffc5558aa904d60cb41ad422d823a2a8c02c8abd1576205c47c87ab0612142c5544117845a58742db81171572016455e811d154619ac00d8ab30eae23cc4408ab115764ddcca88efa822f08b4b0e85b715622acc02c8abd023a2a8c335875711e613e43a081172f4a1c0c55d4117845a58742db8ab100b22af408e8aa30cd6006c55987570b1a23b491388cb08ae115427c8581022e0cb45544117822e244448a956906522a9a116c01b00b22af408e8aa30cd61d044888915155e08b455c98830b1a2acca8184530eae1b3c27d84fd11ea23b446997b7244e09b413495690b0508b6a5c858d155e016455e811d15462a9c385915911da489c55984531dee160c372816f071a5e1455597d11551047655d8aa7045a04741928aa8845b0164a1a8abc823b2a9c02c8abd0e1623cc413883110ba0cec19c8201003644fc85f811d0c324a0caea97a3043a2aa438e834680af01bc24a402180b21d2c02b869f0036008422c822d0d5e4bac27489a90bee56ec872422d80b22af455188c911da45cc1168aab25822aa2116c22d00ae006c02c8abd156616dc55888c911da489cac6816f119618ec32188f510322044335802108ca12649018aa90f960e6418482dc804308b402b801b00b22af42db8ab1156616340108aa683bf1c0c43640579552016455e8abb0e06015c5588241045e1864557963d11ca237c45d87a722622ae49739161156d015e02c8abd045e186455d870300ae0476b1e8aa880af015c2b68059157a2aec38185010482237c3d392e726862adc55186930e2614748ad82110a8e04740ef964680af016455e8abb0e0608b4559858d00ae237c8fa87a71b4d015e02b8aba848308bc30c822d0b1a016455e8aad1566559c99388df15761c0c39c422f80b22af41178aad0cd22abc116858d0036162c5598abb111e450c89487030ada23d4479954510d6209c36f923107c2202c2938ab7025a178c19e8aa6845f08bc557822d0b1a016455e846526622adc384866300362acc55d92e708a623d447988f72a8a21cc42e87a909f61a4cc599245256613542e785710ae607ac12097ef2f460ff417384a30d1e1f2a120cabb156e1c2448a8ab92baa0dd48279468845f2abc396872b15762ac455c822f155a4cc455b89e70ade006a117c059157a2aec381872d15626424559422da4722ac41169399157209545578403045e444c89592050481095602c8abd0e9610fc5568abb24722ac4116932b1565090640595d4845f2ac455c8aaf296623ba116c22d24722ac2116cab3024f163c00d405980b201ce3958ab90ba62aa43968ab11576006c559874509f23b3c553405980361e6434987910f1e14549818127155a2acc0508ab12672225c42e8abb227e2a9a02bd7f91551015699c8053a6a644fa013c027003650d4479883110ba1b6c2b780530cd2015a029c02711da44d490888f300b22f141cc86d2804f014c5cb801b064a50d4479882710ba1b6c7b6913f0ada18645dd850100aa1cbc157821d004d002e00580728163002c05840ab801602aa0bec00b02f9018e00580628453002cb404223801613ca106c00b0cbd07f6005831283eb002c47e41f180163f220f1c00b1dfd077e00585da831f002c72b41538016054a0c4c00b0be905c6005856a82d7002c8d9410f8016147a05fc00b04b902f60058a2c814f002c515408f801628a2043c00b144901c60058a1880df002c50a406d8016284a01ac00b0069016e005808680a7006c8a188f310ba1b6c2b78053173201b402d8bd880db006c8a188f310ba3db430c86db0ade0c944f09355171a2f6c34b867506560c5c3cd86c30e961b4c1c786fe80a7450c479885d1eda186436d856d104e19a419287070a02016ca1d8339025a0804029941700da27849aa8b9d17221a8c33a832b04f20c5c3cd86c305861d2c2db81d713ea05aa036d14311e621747b68619282e19a43838bf300da1cb496b8bf480db450c479885d1eda1864a0b8bf30db615b447691351062009c2fd952117ea16dcb2f8565071e04e437d405380360c94334850100b650ec096914311e6209c38383390bd2217436d856d1eda23d4435874100da2f2c227916924620f84aba92fb133a2fcc37185d3281e1a1cbdb8053021e0f44147808f03e208343d2406da28623cc42e8f6d0c321cbc029806b843a5e5a02dc71322860fac479405987320c9438e8bc1044e0d0c39f882e80af0c941cc943b0df6079c85f40558e0e2f049aa8339102a2efa029c0270ada261c36d40278e0e0c94298871d0eaa23cc413883106760d1c85f8139017e1592012c1e71629008e4ef89ef216d008638593290eaa23cc42e913f1785002e111806b00da01bc01280711b9a00840118189004e077c3a7805700a601540058a5f29322904927894d0b7248242c5862b00b6414a013c02704462a22012c05300aa078c012801b03ea2f42012c1e3004e077c012806d00d6014c02a806f00e2029c02c838f00be2f444d6920b11fe1e9c9ef897c80b3078c02980551e922604036806f00d601c401389ad004a016402f89a702ea261405e89e90ac60dfc22d96cf13ba3b8a05ec9a700da015c02a8071131e15f42cc856f031e) (ReplayFast.packedGroup 6 0x804b7a83f707e2144c13e80ab0daa0df48d5844d06461bc4957841b02522c5c57b8b1f16262c742c1913d0e0e15c446783751c260cf2094c3dd30aa240442e88311bde0d14113813916fa159c09440c3869e2c4c26b9066810b2c5c14c8ac4805b0a3cbea819b052200341c78671067e1a3428a83dd30aa240c40c97d3000e44cca67808f2a560d643a4834f04ba09f405595e306fa085ca4a86f1010a01f4040831d04b64abc15284f515065944061802d2bae106c528857d0a620b8a12ec0c504ba0a4e588828515910976c2a8903102223fc12e972f050a2c6a12ed1f50d1a1d0c5678919158a0a4c253825d13d50a461478743071e5f54a958359060e003419f800707ba1a34c2a890111fe20c414891ef140603141848ac505260b349e242998b264522149cacf15a611441a840c59602164c0624291867e0c1c1a794cf0e92525410c804581560114541428f8e220c44bea85152a560a3c00683070e920cfc1848adb0156578c541834f292a0116b288044851f19c438883112faa533ca95828f15320a440068b0d069e0cfc5b58007170a2c8c5a083251c9a40fc383871d2dd6089c5af98c717010a463888671299e5f5454c83110a2a54ac35c86bd0be65f54a67800d069e5bd419f800716462d0413e80ab06fa2d4437884d7255e5f04824428f871e1c4418897d5299e1454a95828f0d7246f40068b0d067e2dac0038b8516462d045bd83250e1a17444dd8d6d10390a3e38883110a2a5f54a67952b001a2c341a7833f16d6001c5c28b2316822dec192870d1c9a1eb44dd895516be2e0456d872f0d220a4a145cddb0ca21492142c723227109ce85f833c841311642bb41b181060a94528412784122f5205bc127051e09cc05b8d1d0296659a05bc0b7051e049c1488d2704e60a2c2b78299050a06c40f08b312f4e2eda148c28f05210a661478273024e0a6469397fb176e165469642998b36165c5db814b1a390a1605b8799050a0a46bfd812732ce09ca142c0b7024e09cc14285bd0f32659a142c0b7024e0a2c139828f050a349a147c799016d0a2e3cc8d3884e702dc09387991a69049e09382731a425fecc18801a84e7078413984652ff62ed43a78ba5004e2e7a139c127051609cc0938d25228623cc42e8703199a58f430c88f510d619a41de814b2972345459884d72d464d541f0880b1a450a2e0938d1f08a234948a188ed244e23d443586690b1a160c1458d15180a2ca2145c127029609ce0f08bae824f049c0f3812704e62c9c0a5827783c20162139c12704e62cca093cb2d0a6203d60ec8040816f02dc09380f5295e0ef413b858d24d62cc4497856f00be2c9c0d8c4d711d621bc2e740f581ea02dc3a584650ce20cdc0d8801b03ce01ca0d8c1b100be21ea0d8c6a10e964cd44ed828b276606c45e8428b8ce21b1c12086c4836314c4ba28ee510f5049e0938d1b036209de2de94ae824f126414540f5816e03d41478d2d024e345c69482738e0615bc13940f5851e049c05b8277052203d468c42918e06642405b427784ee34d2147c1270517346c69580b70a6202bc4ca8b310e564e64b5685c0824f049c0a581b1b2622ed2093c127036234d2093c28b029602dc381932b201a049a145c14b1762076459541b1816e06c40a5818b08ca162c2b78531224640949e58ff7033a2edc07a8bb0836302dc2b7853108ca06c4a57858d050a1c0c95a932b1a2d0a1613b8d2c8363162c2e096010606600488e40b7816e06c4bfd93370142659c69a41b19652017c59494af1f0102de05b80af1a4a5fec0f08bb4816f19a43508703050a5fec3969305266e1e442c6838f0516288450f8cd11a52006c68c93330e3a1144aa2850111ea23cc47686df10e620c442e9227068602dcb1e97f917da091421b84d903610a2e334914311ea23b4435922703c22ec45d6845109ae160c5378058850b1c0c6668d21228623cc42e963d0c320a145d781d916510a168a188f310ba23d44358669295e0ef4b5685bd24d61b8c68a8b3124624d541f0966f1a4506c6bfc82e50ada04e40d8856707fa129213bc4651a26224c68e42738b2e4ad2137d1d9272102862dd818b014109b615494c484d3084401a40999d8a196c096809884bf484cb0d8b3284bb09bc13984fb09fa55a2126c24d0afd096625384fd09f611442c187450d1602e444f886b10e6025c8b48db72601025e04b827104de55a2120c1010bf908260068c48812b1c1438b8397064e3624b9880952a2e04740af884511ba08241e5990f01ee18843d842318d261082116d42b25ba450a08ec327072e331c96541178d2218a411893e881af105c06b4059845a01cc55e8021157e01644769135327a2aa2039c021157e2a9c00d811d0f960904557859d04ae2aac08b8aa3070209540b7952b155201cc5564257864e0a6212ac3c72d41090655d8021157e04743e5868d045a006cca1877b120221745538717321e44fc30c8ab1282e008455f8ab9023a1f2c55399432416240441887a11551047608e802113f508b60108bd2823b045c551822d023908be33f940927e60bfa116c38122fa0a0c34b89c7062e5c144d982f927e60844b2c96f732f2635a08ec11715460e0434b89c7062e5c14a5193f31355045e5538021157e047455b870d04162aa4a3c8823226a045a08ecabb0cee1c3c5538021157e)) (q (ReplayFast.packedGroup 6 0x59245af879916522c541c893030a2a2d4c37c8b5508a22bfc1a78e5530c20ef401040ad8b121a54274845926d203044e540998d1e2bfcb0d883b10ba20f440c83930f3219c458a893b16b21cac36098ed16b5025e34f851881072a740be4073970a2dd4591871d01062b6c5868073064a2dec388858911661f041f0882b11ce44fc89e80e116bd020e5c287110b121dbccba40738cf6162403986530d4e48ba039c5892aca0e0c0398adb0e1e2c345c283f924aa601c99e8a9503e6080430c86b70d722e042478719015a5894c8782ff11ca0cfc408829480e716241fc821a808b0c5c13c9896805763c438894fd008a00ac039808303c2001a041c34f013225e429a977c80e70d3c039976f0c1a5df2015c0450e2253f4c78834f0055011638894fd03b500aeba989792185002e0168381001a001c022800b067e036438a80c5011e03bc3978083005616e4ba940838d1a023c2c9877511fe47d448088310526030c36f8083071e45240428f9515a900ae08b834f0e5e1c5437786f10e221d24015854f11f611d4292809705120d9c0e795c72d8a531204bc23b07f20d3c006833f0d1a001c38885930eea240c45d86710ed20e040cd83590e920dfc1c781cd01760c1c35c80c10d7a4a64bc88657026e11340848ed522ae2f3434685930eea23fc8fa89031032494c4ac8f7920664e9c2bf809309f605fcab480970fd20b6ca5281ef207902ee05d86190d6e2b948418f79216a127416885cd20b502ee0aa80c721063de4168904c8057045c39786710e221da437883810e92044c1b3854b0af600ac09b851b047600bc10981b1091e1adc35e8263044500ae2bc81170e5e19c438887690dde0e043a489710a5a04ac1f6812900560b7c05d9461047a086406082bd04c504a63788035025206c40aa92991be106c6b1281d082ab195c23894a882531bc4a8396dd03fd045eaab85572961044e09d837f0512086c0e991c1028e078a077c00d000e01143b880c501b2002c19f83810ce21d2409481170e621dc42df800d067e1a4407794b506060c84a93811320e60d9c0e886d70815045e33897532f3a26f406090d30c0e5282062c00d00160cfc02283810b121d8c062811702531a34047829308a24dac5ad98851599045e006833f000e0e042dc834f011e164c86440c58b12036438a8045001a002c19f868d0ee2001c1c0867103361c441ac91ab011e0a4c3ba890101060e3c0629149010a247456b977104b90366006800b067e0114388874901b210141b28082822716fc1819073309503663a48711008a0034005833f0d1a1dc400383810ce213dc2808229014e291c624838f0efa23fc8fa80d90ed2030c272848b01de19442869643296a55dc190841328960b7c48580e303a103be006834f0ee2312452390bd22723dea06cc4f7000e1624061c08f094e0a4a058c505066a1012047cacf310a2d9a041c34f07426182005c3810ce21c441418697076e3614baa813b0de2020c005881f2d82030a041d7550de20edc11483e31b0a271c02287710e221d2404187631c4659041454083aeaa1bc41db813b05063614058822907c6271c34b86710e221d243b4808f32ae1934bae8083054a125a047c6710e221da414189c7076e0f8c114813b1b0a02c4baa86f10d2e1d2404786272c8203bc0898617060a2764a498a6701b2318a089c3e3076e1a5c08982a10636471c2bd81651c3d044ead685a50d8903be52895571c3e073c65a80d9145d023e34b874932f248ec182831901b218b4acd978b036101160068007070219c438880450f960a0c4e383b71b0a5d541f18229027602c437888b516a200345a084d7161a2c8c5b58adb1b0a0edc34b8283170a0d3c38e8893114e2d7c2b6808f170222845bd800b118a030e06c8304811f2c3456d86f1022e23a4207821516f659041058525335a40da022c00d070201141dd8adb161a2c8c1848267064a140c4aa8b8116f62dc48b08b8504022d04383866d25c5011600683810276011498186390f322dec56d8b0d170a1c14105830904ce199c97183251645011609d82cb001a001c1c08671008a1a4c3cc8019116a05541a786f106fe0a2404780ef30c102ae56b8b1f02262df2047c34f05961d24c309051011e0e6416784ed2d8a030a047d86120a20b547b94045801a2c8c1a7839930c100b60cd871106b254aca6797d5062200b4b50837b153a07c41bc800d0caa0a2419186f1067e001c005804515b62c344aa8b7a808b0f74346804530ea0e84481825d1176649c4ae404587ba3d9451894eb23560ff43ba8903120223fc439885d23ea011457d8b3f227e1be2022d52d168a4ce45a1402d8ce2145438883112faa533ca95838f051e00b454c808f060e003419f800707ba615448287a9008a1894b7b979709aa0e9462485cf2a5e0c247bd40458ce20a3c047800d2faa001c38894cf005a2a64a9580ab067e0c241c783dd30aa2404418834f008a03143d08ac4808b0c1c3a4804481570e3c28a828f011e00341ee97d5067e615447f91f5120220c441380072a56066c58e8b7d16ca2cf41849339094e2b5436786df2bc6278c583820104e5023e00687110ce2533cbea802d15320a3c19f838f0d1a145433883dd30aa240c40c97d311fe47d4480885d104e21cc00391330e220c44a67808f2cea1ae435485f31016) (q (ReplayFast.packedGroup 6 0x373c73f8e19009603b4049810d032655a43cf87c5072657ea014c0290062172c2e48e871d16111c8394029806200440008e830baa174c2e88531028e00dc74885c91d16524c0144037807a379400880011d0601942e881bf0aba3864742810d032600da01ec0011d0617542e985d12aa614c401e8e910aa215747458e85085e218201ec0310b923a2c01cc5171d1900c600880011d0600c4745842f00ca033442a8889043d00c600880011d0600fc03281650072554cb2a8de51c32064c0188e910392373c02580ed01260462018c1650072595470c95531bca064c0a68109006200440cd80011d06019401e8e8527ce10f424c8a1d1b9e071c06e8e7f153a107414b403d80ca174401b403980023a0c2ea85d30ba214c42aa80299d0a1094430401f81da083a008d3ef1bca004474594a7131638647488193009d004600893ef1bca00047418065085e033442a884311121f5c2ba94bf0a62487c70c4011a7de37940008e830ba600a474381a100223a2c21785c9019a3a44429884310be1f5ca5f8f5f1c32042490f91050a620fec7424011a7de37940148e870342000474180650ba24a549e58555021200dc742400180023a1c008801f005317342e58e8b13163a4200fc01f00224fbc6f2815b1c31007e008935b1cc500460738e51002206f4014401181ce39440a78e1900023a1c00f8e8b0b8e10cc0cd80e71ca203ec0328039038e373c008849f0126379406895530f8e14c44458574807300a4728401f803e386401e8038803f066c0008e8701ce39442ea96350242365c93381bb1d22524c73f85311b9e3a14169849b29aa007a01ec10d0326066c0738e5100023a1c07d803d1b9e072474885cb237500f60008e8701ce3944008814e800300040078e8a8073146c6f2400f8a263a32000c441001e00e4000803d02c6398a027c1a300b100f69f78de50342016c93981011c3204ac6e74039807600e46f28dad02c2041402d400180023a4c21b80e71ca2092c0cd800f01ee110403280511d0a0f54a488e910b9200f4298814500b604140808dad1b9e2a3444681aa807b0194aa9967f1bca373c0d0804b0fe900060738e511b36013c0008e3f019e3a1401e8051048e398c717816303e6525c30485a3024900f601e81491c5e00ccb3b405180a203dc03285d50ba61e8c42f84090a6e053e74881cb0051052601e80391c5e45c46d640cf87aa12d42f580ce8003090c000404f8336039c72880f700ca366c03384291d0a0f54a4884b50bd63a442e480cf1c7e013c3fe87ef001a07b2067d66d0c1607e4988840a809f175c2e980ce801f039c728800f009e3a4c1308e62819f08ac16782d11cfe071c6e7404f847e10dc0008e3f04a6398a000c19b01ee01940008dcf038e00a61e48e7e8003013c2eb85d305a208ac3fe88010f461f1c00080ce801f08fc040807d0882039c72885d70baa49cc0a4814f27de386401481090a62379401d8e63031e28347498e3f086e013c0d8800f1b9e024c3ce41b18bae256c4e28e84835701942ba41a1832e064c6d68e192d9a3a320afc5211d19056e0c980068257067c02c41198bae17540a6814f0212066c3ce87ef03d9039ecca8e62819b17542e883e880cb055c701815b1bca04640af8e8b00ca17542e985d12aa6524c298851b1d0a218474140bb834206ac7a940af81364884b864061801a001e00380bb00c2066c06687cb01ce02bc381812b16ea2f4c3cd93910656240430c885d2c7a2c62095c0cd0f96039c18b86750d2e01840cd874b02560ee4bb19277136a1bfc25f96d5008a46fc2f686252d8104ae58c8061165a02ec34180ae81cf01840cd80bb15a2039c5ba8bd3015e09bc40b40e7819a1f2c0738b2d05062b445b08061000e02ec1dc97d7015e05bc40b88ed244e04ac5aa961517da2d1a0ccd80f0ce60622095cb61019a1f2c03080bb0b4e4caca8a89211675039e5688b6100c202ec1ca8179119a499447c8198819b04ac5968061073e03345ba868d017602bc381871730822b4413e8205000e1e6c3a682cb03362d845e991e3167613942e291c4819b1a4c0958b2d0e9a0b2c030819b017602bc38180cd16aa2c64c3f8ad10cea1084581834f045a2cec9e3809716c22d1c0739794819b02bc0958b2d0e5a140405d87030d261d34030839f0596066c58c834f30fe2b4433a827d03621e5c06681531372151c5b78713311a2db2066c12b165a1d34165806103362d1c07380cd1ee23da41b481a31ea506c6165819b0b6e08e45a380cd1ed61e1c7b9412b817606c4057406196c2006c03081cf0b722d1c4978b750b1a02ec057955d23c6240447f885d0f4e2c645818f6d0c324b9c09541cf8036074c58c80af01761c0c0e780070f362dd41ce8b03069e21d48649923060e46ac1db92eb0f96268459d41d3ab0a073e030801b01761cb4c3597fd015e2cb43e581b1901e2c620c6c01b03ce01620aac59708c104de00582548257063459d412990ba58f45914113a326002a077c16f00150386bfd805881b319e410440c7873a2c7a061cb4f282e2dfa05dc00716e502662b78703286a23cc42e97f9164500865aa8b29162a0cb41c8809916ba59245af8b53279a00845ad832d07221c0c407871d2fa2502c3728acd105e0ef4c5f89b4813359245af8b2901761f2c04c8b4301e201640f08b548177) (ReplayFast.packedGroup 6 0x164c3e583df044e0d2c36f8331065e09344014067800e01245868b010b26019c583871f24ae00cc4828af90f522bdc03483fd2dc215b42e784d509a2032c06e87cb07be3ad4113861922820c1ca564069a4ae240c45d91ed02ce08744a687ca80cf105c06b96e0808305d4909403ba222484a019c0490de5005e00b874916161d3457c8b0100922c340238006802f005c0198b0b007613a4272826d2a5500ee0248b0d00662c2c90980170076238ccdb403b96022bec228800700922c340198b0b24261c5c2c9801700764e9c0b78d4b336d00ee0248b0d071e010433a84f104f249dc18b923b0996130c2609653237e408a019c00700922c345808593002e19d40198afb13ca478c993838f24ae1dd4583868d0f9613c413c9277062e48ec26584c30982594c81196f7237d00ce00b869509d21164bce9101056a0f84b6a861928d24dbc5824017800e01245868b010b261bb447f91f500922c345808593002e2c2c338803315f611442c1816f22660e0c015c00b005500ce01d8032802f23fc3d38049161a2c042c992e723c62c1400b8afa8093484c033804915fe1c6c3cc8b0b000e15bc0348afd1602077c3a880090c32653c583406980ca019c3cc8b0b00922bfc09e80d505dd019e0248aff00ca2bdc394800702622bf403387cb2d5a1cac9098b0703662c02033c00700922bfc032813115fa2bdc0338b07044e3644580406780ca001c57b804915fe49ac1dd8af9160209c40338afb2426034c9818b0a80cf012457f9339113a49948c0406584ee001a024c04911aa3e42024c6930f322c2c7c8872d0b76485457c97fb0f96484c4078af680830f7c57b403b808213a4a9585890e224da4060910104da589404e838307da00ec1438049006900ce22c87490cfa54ac2c486952f3a440406094a1006601f42224063816a2bda02dc32b292e0112028c0e50d2a1222027c6b30d59013637b820c803f068c00f404b8e4e0ac2024c74d016101063a485b2807f204c06a403d81ae54c201dc65d0dcd00e60db93d0806f10ec2a440338c96188a018c2eb2d222cba014d39d0825006e0f080068023060c0e2817c801f116438983f92662003c00b86f50a56608c27485352c4a0044b9f918f0a9a0c5200bc6790e260fe4364915b1d3e1392008c6793042589422c8303026a14d2007c6790e260fe4364915b3046292c03d8603231d000600b80290baa175c0008e03003637940858037009a003c745803300ea1f6c3cf808900223a0c00b8d9b0ba600e424c80491d0a0f5425984b7095a3a446e78031012636b470c847f2d1a5b349de86a504f601b201cc5d50bae0004701801b1bca042c01b804d0f3e00447418017088239bc6d6808b1d1a373c23d96b880630004701801b1bca042c01b8017009a126425b8dcf01d6022c0dc8030806714c400b80111d0600040198e02806f0044741803b02be3792019c53b0a7a3a445048e84801f00440078e82802f3a3400b8e8b0022144c74140318bae17548cc40179d0e10cc0008e0301f2173400d8de5002e3a4429d81a90061005e01d80331b5a005c01885310002380c0858041237500c60008e0311b200dc3f140178002380c0cd81a5002e373c43394850062131474240338002380c01d8197007200f40d28dcf006600da01ec1970002380c085803b009a01942eb85d503da1fbc3ec879d11b2022c0198dce807301943fb801703d900de03288910ae900ce0088e830002380c298853d2bfa3a12018c5d50ba614f4204401b8022057c74140118022006c74585d10baa10bc1f4401b80623a1c00d8029800200a4701401b803637940188e870342111c0008e0300fe398a018c5d50ba200448d8401b8ba21754008801b1d2610c41f4401b8ba2175400883e900ce10b42128e871d0a0004701801b005306740d281a91c32373cb6d8e908037006c6e788631cc5006e0b480bd1ca2112c01485d70ba604146d6801b1c7e0b443dd822a803713bcb6f80332cd90046008842f0862006c745402982d6398a008c0111d1600a401c8de4805300fc42180111d16214c3ec885f0002380c02680650bae17542e9810b0f3a00dc03480310052373c728808b1b5a040c7318063017e3a1c21e8e85093a101a01bc0f701f2394474380631cc500c60008e03002e1f5c026806500d200a472880311cfe139ca5f8e18806303fc0008e03256e0d047318e3f05d2282ca4a8e93049238ba014c24b0037398c1648e92802f0004701804d00ca06740d281a71c32373c73f84e71ca203dc03482430496091c71f8e93002e38ba008c8430fae00047018d9b002237940858f5f298206846d6800d1d0e12fc2e68dcf034a006a008c03f10a6210c0088e1910aa22243f880311b5a026c74694e9005203e474340298136046c03294e91d0e1734014819b288500c642a88890fe20004701806501e600c474881a90b9200a2018c0011c0601340328843007e03cc03488530022386442b87bd10aa22243f882e11b9e069404580290b9a3a1c74b81e701660c3435e8e50805315d40f68531008100463ec80011c06013403285d70baa4f3c0ce811114da14c429e879d1d223a140448093011a373c6d684c501fa521407181cd1cfe264471f82e92336394474980f7049601a2000c0011d0600fc2eb85d50022066c01e8de500523a440e481cb037e)))) (q (q (ReplayFast.packedGroup 6 0xcc004807f00fa2b4c998916115ae186456a86852c4e007203ec009006601f403fc58d0b525d4c565407da82a002403f8acb22020fcc1f683e1137a5e7434a845915ae1c5c2f086730e9a1564205803b099a00a43e58287014e013c03e868d006a1dd4a508335120618643168607254e10149b287110cc62b6203fc07f0d162b5c0198009000e29fc47f87a725ce2b64015941480ff05bc345803308a62b5c7cc8006807726a4bce403380662dac5b38acf007613a40048459245e2d8c33397530b1a19cc03f8b2b011e08243e5407f8e0a65041cb8b6901d254ac95380ac80772d140198b6b000e2d9c4388901104e217403f803b16a501fe38b8501159e002400e8707270a2c5c11b8b6280672b3c004800725722da45b3881711e623e4413885d0f5601fa004c009159e16245b4800716ce1c0c9a188f90f5623cc42e882700662dac03fc08b162d012e00c80588013012c004801d0e1601fc041875511e6217404dc01d000e2b5c89f8693159a60ac13b4083809600748ac88f5102201fc2c4838d0012001c04e87cb03c25cbc02c809b07760fbc041409d8d26066204dc007009601fc00e915911e6209c42e88f90f562c6c045c01d0e160c943e083390402456c5bb913f03c24eec0338b5680ff16241c69852809716245c1858900662e1c004800700ca012cc358b5c809703545a788a9112e217401dd13f0039002601980070b1200ec5c3804b00422e0c38d856f00fe016400c8b4f11521d44004889716fe0ff442e91612fde2de430c870524bd01fe2c784f9166a2b6413591511641012e2c4803b00662e1c0258b4f00324bb2025c5010b1200ec56c8033170e001c025866716f21c4c1fc915b00c707942a3404b966a2b6459084530096016492e926d074d012ebfd87cb0d1e24341c48000807700cc0318f5900c600ec003807f0cd6012c010808b0e0650d438d856f011b4f74479408b8042001c6f08b4c8097012c02c826b0cd65fec3e5808b14c22d32045d7fb0f961c0ca1a982f11ea35fc589407f80c600ec0038ad7159601b40348acc80db1c0c0ef89ed0c324cc4a444069958a0194bfd880f0f95019e07087ca80c700ec0198ac7166e2c9c59980070b2219ac38189ed1dee00843e597fb04ed00ee019803b00c62ccc381934311e623e4440885d0f5600cc59b801900b22ccc0038b0f13ae008434f8b332cbe0e3c339982680c700cc01d8499000e1194025805900322e14a1a809911ea2d7c45d85010b7200f45c0800f0e325e045bd94692c3e17fcc2b87ca809709ac2ca8179230e37741b091fd0da223dc9a1403b95b600640324033807600cc0258ac500c61f2c58b866b23f22c3c3a6828309ca2c4a031c007162e1a3458f8703322629fa025c0070076012ca0a8acf15ae1c0c33980630412526456540638f960f7c90889c11206522445d933122c218646d9404b8e4600ec335804b0f960f7c90888ff0f4e4b9c9a186cd0e06451c5b38b7708a62d348b0800e809700ec3358033073a001c0318593009658fa031c77116ce50642c691ab30ae2f4a025c59323f22704a0c8709169a03645bb403b8066001c2c48b3516d21d3401d80131202241c42e87ab00960a0c5c186730d2e15642728473169e47dc1d6404b8b1200cc56c803b0f962e0c346858916d2001c4b4896d00822d74590858916d2001c009890110ba012c7b6801c809716245b480070026240442e85930c324cc45bc866726aa12ac06140418e2e004c48188bb115e22142c984f9320e061c9b5856f1df6115c22a85450322109c0ab811101f216c40bf87e9109e1f743d98407027e187c025403b8b1200ec2c48b83071e00cc59a874d16d2001c14186730d2e13940c48b4f06fe05bc0ee403b87be2c82019c0070b1200cc5b48ad90076004c47f88392e222c8201dc589075200ce4038033000e0d6458b8593075e01645898ac50302232401d88ed004244d40b89257163900ee39084f9271a23b43ab862f0c6a4daa019c80729322c5a00ec01700662be200bd213003a00ec3e5801715fa2c040248b0d0e2e648448088ff10ba1e9c0208b0b0e061a5c40b8ac3062e604430c873880832c040248b0d0e2e005c57e9921120e1eac01d87cb0b522bdc1a789a5073a3e44183800b1b0a0edc150943f214900760248b0d24261c5c00b8afb00762c0457e85a90d162494c908903120223fc439883123ea2bdc0039301094e0e744f580ed139e1b3c36f94df114e0d0c0f487c7086e007201dc01715fa2c040248b0d00762c2c02091fb15f50106580801715fa0124586803b161616a405c91f91176198c58292132aba2404998916110ba1864031403b80922c341d082cb002e2bf458080b9325a206447f91f5235e05bc005813700b24f6c56140179602010457f84f9000e01245868593002e00ec3e580671616162457d92a323ea23fc376406780662be40248b0d1602001c2c9804115fe13e400b8721271a23b43a792e70b160364582403b80922c34580804115fe005c346936b08a22bec2c4803b1615010602085b91f2101067c8806700822c1c280803c808301245868af7000e2c042c9806d07fa01a40208af880db01245868af7008201245868b01000e164c92b88ff23ea24044188af7028a555c09c819b124a24a457c806d01ba477c4a684d1020e075c8e3406d8e46) (q (ReplayFast.packedGroup 6 0x368431b80e9254e1bf42c489710a5a2ddc1f0870d09e2179423886192cb1013e060807300c21ba437e8749128e01ac006804e80e703040348011001a001c03997fb0b7600a41dd87cb169a2d9c58f834f0b220e64852407380c20e040608069002200340038b8516ce2c7c1ce8153115e00b45a691fd02de46ba030c06100d7640406040618e921c4428084050e5e013c02ac00d0181013e1a78007003a00445c28b7d16ce2c7c2c9868524ae0e741928903120221cc4188def0f42087411087cb04f2001c5b38b850b260a343a489b5062e1a5c27882ff089a013c1e18381045d013e06587cb12c225941e981cd169a41ac25481e903d6136a01fc6d10e7500e65a88b8108062d7a01bc9c31aa100c60068b33005300fc00c40118022030400687490f321a4c46a834f006e00c41dd87932782496415392230ade429c86083030a2e03140148fa3030650fc0df8f171ee600e47ef4031806e00440608799069e00c40068061161e15bc73c8e7d139213e45954037818200443cc88d5001a008400880c10f3223540788671001a0eec9e092591dba0a9c91187650b1a2d6458a8acd16862d4c450845316ae002cbb8816f112e160a01ac4f90e36174c4288952806303040068007064e0d6400880c1001a1c1c0188035227e237c41c88252c360ce43e58201077a1d2495c87991dba08d4128403586b20044060800d32020082018c79901990046060800d000e004438b87070062643c46e913530ea1f2c01b8035235631242c9804f1af22c5a01ac0c1001a004400387170062643c46e9135006e0d64c3a87cb10e21c1ca6f9257327a00d40278b12806f01fc045942c8063030400680110e2e1c1c30c803106b2000c08e892d1262080404a8fb7163500c630c80c1001a001c008871700621a14346868b0f9600d401b8d85009e2d2c4e380c30152002a027c17123be2c745b28307073a164c05f40379662505ca1b40358182003400380110e0e049c01a8021161e15bca884035824e030400680110d1a1f2c345834f000e1c1c01a8b17162a2c4c02a8909162100d634687cb1b0a0a0c1db8685000e1d241ce9511214a15bc2df8b590ce2043c119894c80630304006800700221c5c0cd870700e600c42b78127162a1dd41928901186a209c031833a806303040068011000e18640cd87070a6200dc01a807f161e022c598942d064a186c4808c350062209c031977e806b03040068011000e01cc2b68749001606143888501009e00d42028333010d00d602780c10016060c0c28531001a004400380730ada066c38386f100d60ff42088035050e01ec1929521186a2404031882710620cf494f93c480f718640038717162e2c742c9861b23da2c6c10e8fb7266208444a68b110f9601f404240738e2e1c1c89e80b911ba2c5c89a8a7e80d71bc42dc800d069e001cb7081bd0376045cb67806b06ee61842c9878c809f140438880c100160614006834f000e004438b874923561dd448088ff10ba47d489e856d009e1bc4039986d24364dd4c78836f022657a403d90b5231e4dec14e930308e2195a039c0c1001a46ac005816f069e0044035951d00e6648c58b91af162501ce060834f001a1d8c9a3807d212101ae86487632139013e280871100161d2420286491fd60dc4a9591c1036a4bec8c980ad0a2a020403d86a9078900de060800d00221c5c3a494170e5e46ac3ba89011062217489e856d006e002c3888501080a3fac20a81f4806f004438b80c1001a01fc587806b25790046060800d16d6001c3a4871100e62d04228805516be14040088619069e2c8c0018f6d166e237c00591f502de060c2c1858d235600f45c092c50f960a0c4a691df01ba19c408781fb0d721aec01b804e80e701cc98140118e2203040068b6b0e8a1c1c1a78b2300060c9438e8b37001600447db8b7b0ba203545c080d715b6082c068954f205e2d7c27b872f0c91035e33f98f1070209f42c4977681ab03040068fb716f6186c45090cb15b601ccaf14011818200345918003166e002c0c1818502de0c945b58707040200445c0918d01aa2b6c450833916f620a441193311032489c5a0846f08a21f2c2c1894d2355035610098f10b122d0427f8b7b267a0fc41344011818200340018b3700162dac00380d531e20e0413e85891682297402a8b5f002223c4bcb4011830a143c1eb978b002200f206ac201064a1c1c56d824f0672209c415884911ce4eec89f87cb055e2d7a068c7450e0e1c6c27c86e10f7220ac46e87c1227e363a067c71b09f251aa066c38332f5030e1579513046628ba060c07900c902fe89b8778817b084454886e9299502ee7ec81a9214902e61ce8140816b1c0c3a3863122ee585a059d09d0f0e4242058c0bb200e067c7b540ada1220f2482f40a7a36e06941ec409d833e068c7b84091890a024204dcbd103a20162047c4f90e524d84ac6408b8b263ef2041c0090b1501463a6931302021424028407f8ebe0e74156407d8f960f941cc8b2280d3003400e4063801a42fa027d0c10782432201dc07d15b600cc00492b915b200ec56580690e260fe48ad8ad7000e01b4566850100c500ee349874b2ea65e7401d85b70f0e013c014800706063dec8434069801201f456d92b915b22b4c384948900662b2c00392e713da23cc566885d15ae026c0348ac680fb) (ReplayFast.packedGroup 6 0x143cd404f800a0e22026c0051705012e0028b688093001456c4043800a2c82020c00516b900fe0028b34807b00145bf403b800a2d3a01bc00512d900c60028be4805f00145c3402d800a35d2015c005070d004e002858a8023305c0028c1d002223b49138c15005a30440158693158a004c0b9881b171660ac606402d958a00ac00c81d9171500ae60a8c1f00562e2c0028c1d18360c7c562402b800a307c2c98c1d0056304c60d8703005a3044a248870805b00142808c1d0b7200f460c925711fe478c3d38c0f25ce003c569402b800a307c60e8c152222306a009cc15000a304c60e858f0056303c0098c1100da306a015c005183a4cac60d4013803207845c54011919250d460d4009801219cc34b82830e9a44042428011076e0ee412085c512f20edc3a6997b000a4ecc9f5809b000e58040219295005e016c1c64011800a19cc284869705061d342428189268e00446c2806f00260bf4323838c8027001434b867303124d1c18b838c80231d3437f800b800a0e32004c6970ce6123424786c5275e651a002c005001a01e4002c00b00620024002802d1599002e0038073001200b400583592829002e0278073001200b4563803b00162b12004c0050012004401080a11581004600e8011000a2d6c00487112572028c1884009803a00445c280070ee200b400e801100120e0ca95804d006e004c5b34009803a00445b3801d0022001c3b8802d0b2600fc59f80092a560d3c02583dd227202fc01587cb060e030422e8183054250fc6c3403f8b261dc4228804b07ba4e9c07780c0801727ac0b7800b04ed00e62b8981a802709ac1cb85e700261b7ca3f4031800e0784c808058802b043496c8132800b00fc018800507920052018c79900c1001601f80050095005e22f888312a500163cc803f0a6200b400286970d221a5434996e90f9616bc2df841f074200e488940058ce200fc1c780070a6200b401886bf09aa018493592232dda005c0028019008201241c88b2b11262c9a024cb1711262c4a020caa51665005e01f838f24d600b41ac801700920d3c008839b21622df402c84030081018601f804b80fe005c008835900920e745c24031807e00c43e58393073201265878b1f0022005a018c6bb005a186401880cc800b19c41c787490c0a01640c58005054500c6338803f071e001c1ac80170a120a0c008844d16ce163c27c80492a1e2df42bf889923fa117c4828b4d14862e1401880c0809300b400b801115ae2ddc9618b1e807f00fc027404180322d3201fc06b007e0d6427c80070b1e14c402087b5170a1de447f8839010901060168ad704d60d640038b1f00f64544025403f80922ccc0168049158e01843e58309126a24dc01f80070a6215bc0208b370f3243ec040801480c3012449a8937000e00fc5998061054e010459b4061800e01245998935126e00b40208b37016e00245924041915e01048fe863b119501360088b32809319c4003858f007e005c0088049054e2e1445791fd26722cfc02687cb0d2e14241418189089a546c1bf404d805a005c0088ad7054e2e141428b1e8093005c0088049009a13e4003858f02de160444c880306de19c401f802d00c21a5c284844d170a3b740608b7d0032117c5a6406190321f2c5c2802d1dba2b5c5be846f163d01360248763002e0044003858f007e14c4016813b009a0dfc13282830f9648640308edd0155018629880c50b85013633886f1009a22d442c4049802e0044003858f007e14c4b998b85030e05bc868800b0b8500fe06080490e42001c03088af23fa0194489803e807700ec5644085805a00740088a6480cb00b41db87cb002e004489c8ad6807f012400387210b321de447f883912022174032918106b600fc58f406580d62cca01fc56f007d01860168acf0092001c2cc87210ef223fc41c80610f960c2448387ab0a162c5a030c02d159e01941db8b2b25822c5a024c04916d600b4567800700c21f2c18480c107762caca7d8b16810300b40a14049809201ce0358b848093001c0248061877a09da024c061005a13e40398019005a001c024801100f72ccc58f8ad7169a09ac8c0926d02d901ce1df806187760302027c06b16cd00b633f802d009e0e043cc9982809f01ec016c055005a05bc0358055009e2d6c5b38b85018e061a016c055000e018402780730102170c0168021003a00445b38b3f1666581c5c2408180e6081c03dc04f00aa00840038061003a00445b38b3f1666114499c8e55113a0164932961b0f961e6418b83bd0b0d01ce02a800700c2013c060802d004200740088b67167e2ccc27c93390bce22745c292652c36080c3e5402d870200b2030c05500c201ae008801c80c3018489d8b8480c3013c5ad800716ce163c3a48061169a141c3e593c311fe20e412f874904fa1392030c04f16ce641c5ad404f851a1d2403086e90de21bf4060819b001a01a4003801100e601ac02791ab170a2ccc5a6839704ae459ca4192250f9623fc41c8da10c6e01ec04085890a52149408f84f1062e01bc04f81f724f502065b3896512c2096459f407b818201a4008800d16ce001c0358b8500e62ccc1cb88af0f52013c5a6856d00f6453459f407b81820034034806b00222e1402791ab00e62ccc12b87cb169a15e42bd81fd00c21bc437487490bba0e5c91288ff1072))) (q (ReplayFast.packedGroup 6 0x9402c801901b6004c01597f2804b066c00180648033000c03d401187260e540334003800e0044001800f170a011c5b3401184ee004400c831704f2003c0cd814b077a5fec91d8021043a00945a68b1f16ce639c54b8709167e2ddc8b0815d16f9000e007800300662c8a012c703005a2c4c0aa8b1680331f2c0078393136e0072008c019000e004401f80448033013c003801100fe0102008c04f010a0e3c007803f0f960efc008819b003200d40168ad706120094018402d81a600b2008c7cb00220c24bd4801c808b003c3e58393009e010600290ce807f03340278007007e001486780c12ff60f2484d90750d7a4b9486f403f877a030201ac03530fa012201ad2d524ca23e4a4497292c2e2dda019c047162d003e0038b3304ee010401a8033001e2cdc01f813d01b605dc5924041806a003c59b80330e960bac01f80212cbe1cb42db838f0082011409e801901b609fc0098b25228623cc42e97f92c7a15b457c861909924dd49db80870da6367411d80bc808b003c59b8033323a01062db965f0e9602dc04c84e909ca0bcc9794035807e1c0c599403396662c9c59580c1001e2cdc01f809500421cb42c887030b761a4ca098b0f071e1404c3d9434801f00fc5998717001e2c9c022805d1649003e599803f001e2c948a188ed226a1ccc5998717007e1c0c3b8942d0eea495c3468b310f9600d401080412a9600ca020cb330ade1c5c01f8703011a450a01ac171284e0162019c099006a00ca007cb2b0b2600fc0078b2f0e124b9caa588ed004244d492b8b31082e2ccc01a80051379003e8b08041001d011601f8b270d1616743ba88ff0f4e2cac8fb9343158e01065998035807e00d439f88fe806b21c4593877109d22cac53f868d0f96016c9d7403183aa2c7a016c03131a1009e0139413002e4854014858d069e00b41cc8057001a2d6c5a18b53159a428c229842104fa50d4009807132660dfa016c029001a134c57f8b5b16861f2c5a9943508a623cc476882710ba489c04597f90b0604b42b6816f00e60f8c009922a804f504c013802c80631c743818391065a502cbe880b5105e211c4f183430796045403a81eb04861f84c178820804b189404d40178e5a010400b80c1004a1cac014800d162e2c4c58e81c3163d005e012803100be005ca2c98e880631cac39686f1006200d402287810016603c1bb8379069e0034a99921f24f900c602f8017004a1c54018800d0eaa484c19281e10eb22f8a018c03100be005c3a080250e562df40098b67012e13e42c78b4d24f2225ca1c801c8063017c018801700d2079c5b3872b16fa0094396858f26522cfc04b8681025e4ba45a6406983ce00d602f80170e561cb43788b7d15ae4d0c47a88ed1032489c23787cb006a50c202fc03d002d00c600b8031007b1c0c3859212806b05bc0914031802e009438a80310ade2b72018c77f0f16005c3a080250de20d3c02f8073003a39e45b3816f064a023a00bc065005200c43c587890b1a0094395803500d6017c1b78069009a00f4025803b08a6005a035c77f32f501a602f804d007a012c01d87cb0e02474c4a9403580ca00a4018877f0f160094395872d0de250c402f804d0ade0d3c01a82b9218100d685390b1073201aa018c025006a166c2c78031005201e201ac0250e560194014806d069e01a400683250e0e00f4025803b1cea00d2036c00d0099015e269987e804b0094396804181ea001a012c72d004a009e0f38040804b1cac39686e309a600940f0805700da02445ee8bdb004e1d54c46868111e65dc45ec409180ae1cb413e86f1077600a40068b5306fe2d0c5ad943502de114c2c893b480db01a45d04057804a1cb4269805700da301cc3f8c5a80db1cb402b802509a61cac371832500da4d0cc3f88f511e6322c64692a731260fac644406d8e5a015c01284d30e561c5461d8bfd0732089c1a192dd0ea9015e378800b301d00963968024808b002ccbd40099646011400486b70d2e0c5c036809080131a5c13e874d008a13c4591809108fa11cc004404580ae01145914057844a0c5c05040458e9a0244283804500ad0286b7b80a116f5024600e8675005e2d0433483170d2e09f43a6870b0ea623cc47c882710ba1eaca3c8201312e594c2719277071e5f7c5c24045862e2e0439385d304fa00bc3a088b7117a209441a8b6b008a066c1db923b003a08743858325011623441a384f900c501165c0874d117a20d445b8825062e1a5c393805907360244c6b84bf008a080400e880d1709024610e92bd0039015e5c0872716a21a1c0178057015200741928091168219a405140a9862e1a5c33a827d0e9a08748c68601312e1864271822481471c2c13a82012cca0ce2048c02f062e1a5c3a686750e4e2d443438b8500da623430c8b7b0c020fe410e805b02b20324c6b4057862e1a5c13e874d076e3614128923b00ae0f8c10e918d272e02443008619044902865c28619005e1c24973812911e5027e38b88f312024e3cb0b409b8d2219bc389966f1a625254bcb86108133343c0f38b24812b13e40b688971102077c77d89531095022e192833a810700bc04c8b84800b00140414085800a614a040c00502f5009e002802680f70014ac94079800a356a039c0052e4501be002998080db0014c08406b800a3212032c00525d90186002896880b7) (q (ReplayFast.packedGroup 5 0xc2c68017001201f400740098022002493b4011800616340038017001a004403e80dd23550046001858d000e005c007c009069e016c853400780120d3c001818d001e000c0c681af00060d3c00480130e9a12fc008818d1f3e3c2c0d18675032e401c02894a713be001a009c18d035e06b47b54011831a555c007c58d035e02ea004c34f000616340049557001e0634008802102a10046007818d0012555c1a780030b1a5c32007c00d0006163400b8009069e001c02d85c92182145c86340098012003c00883b70026071c00d834f1efe066c13e874d06b219d400c81010996007407186ab011200547d140198006163400b834f000e016c00c90b880370d3c001858d002e006a00ec0a509625b12009c0110012000c007834f0025006e02d90108027163400b819b06b2001c02d90111f463dcc086809302fe1fac3e48f73202216340e885c9003e430483e90b080230634004801a801f003c0e08020801f00241a780030b1a0a34007819b002e001c8d5805b093200647b9819521723c5c01990c6801f0634037834f00061634003970d294e008c2d589ff0d7a0092004c34f000616343a6800d031a00240378021015e150a004c18d0b1a3b6c25f809d035a3d4a001c055000600241188029012e0d3c009800f21861e1c261802c80131d3400180090f96141c1a7805b001f004c8634009800612641ac82cb069e016c03e90c91ac60f1c0cd81c5039607348088fdf1ee6044407680930fce58b2001c0c10006016c34982310776002402d986b000e00741dd869302de08c4226800f006a009a007c043162a2c5c01e800f0ea9002633a834f04fa1d341bf813b00e2004c85191f3062e3f342768281209a0b547b74003818200440038003003a2c4c01d894116a22d341ce803d013e07a40f580312a22209c42e87d50ae2203403b8da4800700441a78e79219239f4003801d006e2e14591802f01060024383807d1ac62dac0e580031fbe20ac015808a806f07ac0f4819b003a0f743458775120223fc418885d0f4e00fc0218061009a00dc1928c35278a26c438394df31d21b6c08a8245007100fe01e8754805b0634053802d016100861b4874d097e008201ac035009601340299514806b00f401a8b67265a545201ac987227d00ce2418012806320c44138723283e527c045402d82425d3a015c19b00c5009686480df035a139c7b9402189ce27fa00bc0170ad100662e590c88023005c1dd92b2801f47244654003913a23e46d3400180060094040804b0056003c0008003009a00743838327000e1d1c00880cf00410046003800300761644007802b003200441a780b2804b) (ReplayFast.packedGroup 0 0xaa0004001800b000a5fca001c007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39139 : (runProg 6 (evenMask 217) (s39139,get4 s39139 0) p39139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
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
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h28 h30 h32 h46 h64 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39139 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7339 u46 46),(R u1 Z4 1)⟩,⟨Z864,(R Z4310 u90 90),Z864,Z864⟩,⟨Z1770,Z5071,Z1770,Z1770⟩,⟨Z2635,(R Z6190 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z171 68),Z3719,(R Z7672 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R Z4668 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,Z5256,Z1964,Z1964⟩,⟨(R u117 Z2789 117),(R Z6534 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3883,(R (R Z7793 u46 46) u64 64),(R u68 Z367 68)⟩,⟨Z1179,(R (R (R Z4791 u78 78) u90 90) u109 109),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5492 u91 91) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2946,(R Z6819 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z621,(R Z4064 u91 91),Z621,Z621⟩,⟨Z1535,(R Z4897 u78 78),Z1535,Z1535⟩,⟨(R Z2318 u46 46),(R (R Z5821 u109 109) u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3244,(R Z7049 u46 46),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z926,(R Z4395 u112 112),Z926,Z926⟩,⟨Z1817,Z5103,Z1817,Z1817⟩,⟨Z2680,Z6270,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R Z7700 u28 28),(R u65 Z212 65)⟩,⟨Z1104,Z4730,Z1104,Z1104⟩,⟨Z1995,(R Z5310 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2847 117),Z6602,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3982 u78 78),(R Z7844 u46 46),(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),(R (R Z4811 u78 78) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2180 106),(R Z5552 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),(R Z6845 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 Z708 16),Z4102,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1562 32),(R Z4943 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2411,Z5962,Z2411,Z2411⟩,⟨Z3321,(R (R Z7124 u28 28) u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7574 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4528 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z5164,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3803,(R (R Z7726 u28 28) u64 64),(R Z275 u78 78)⟩,⟨Z1124,(R Z4751 u78 78),Z1124,Z1124⟩,⟨Z2016,(R (R (R Z5390 u90 90) u109 109) u112 112),Z2016,Z2016⟩,⟨(R u120 Z2907 120),(R Z6686 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z515,(R Z4007 u78 78),Z515,Z515⟩,⟨Z1358,(R Z4848 u78 78),Z1358,Z1358⟩,⟨Z2207,(R (R Z5680 u109 109) u112 112),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6898,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z745,(R Z4158 u109 109),Z745,Z745⟩,⟨(R (R Z1601 u91 91) u96 96),Z4997,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6026 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3378,(R (R Z7169 u46 46) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R Z7634 u28 28),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z4626 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R (R Z5214 u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z6492 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z329,Z3860,(R Z7756 u30 30),Z329⟩,⟨Z1156,(R Z4770 u78 78),Z1156,Z1156⟩,⟨(R Z2053 u56 56),(R Z5452 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2929 57),(R Z6744 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4037 u78 78) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),(R (R (R Z4876 u78 78) u109 109) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2236,(R Z5733 u112 112),Z2236,Z2236⟩,⟨Z3199,(R Z6971 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4230,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1712,(R (R Z5029 u109 109) u112 112),Z1712,Z1712⟩,⟨Z2560,Z6106,Z2560,Z2560⟩,⟨Z3428,(R Z7248 u30 30),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R Z7345 u28 28),(R u1 Z9 1)⟩,⟨Z879,(R Z4326 u91 91),Z879,Z879⟩,⟨Z1789,(R (R Z5081 u90 90) u112 112),Z1789,Z1789⟩,⟨Z2648,Z6214,Z2648,Z2648⟩⟩,⟨⟨Z175,Z3726,(R Z7681 u64 64),Z175⟩,⟨(R u117 Z1069 117),(R Z4672 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,Z5279,Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R Z6546 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z3939,Z7806,Z387⟩,⟨(R u32 Z1184 32),(R (R (R Z4796 u78 78) u90 90) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),(R (R Z5506 u91 91) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z6829 u28 28) u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4076,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4905 u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),(R Z5838 u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3254,Z7065,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R Z7502 u30 30),(R u65 Z28 65)⟩,⟨Z938,Z4418,Z938,Z938⟩,⟨(R u4 Z1827 4),Z5110,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2699 120),Z6286,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3761,(R (R Z7708 u28 28) u46 46),(R u65 Z219 65)⟩,⟨Z1110,(R (R Z4736 u78 78) u91 91),Z1110,Z1110⟩,⟨Z2001,(R (R (R Z5319 u90 90) u91 91) u109 109),Z2001,Z2001⟩,⟨(R u120 Z2894 120),Z6634,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3987 u78 78) u90 90),(R (R Z7851 u46 46) u64 64),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z4817 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2185 106),(R (R Z5559 u109 109) u112 112),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3015 57),(R Z6855 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u16 Z712 16),Z4113,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1566,(R (R Z4963 u91 91) u124 124),Z1566,Z1566⟩,⟨Z2415,Z5982,Z2415,Z2415⟩,⟨Z3337,(R Z7132 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7582 u28 28),Z88⟩,⟨(R u4 Z986 4),Z4552,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z5171 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6442,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3809,(R (R Z7731 u28 28) u64 64),(R Z280 u78 78)⟩,⟨Z1128,(R Z4756 u78 78),Z1128,Z1128⟩,⟨Z2023,(R (R Z5401 u90 90) u112 112),Z2023,Z2023⟩,⟨(R u120 Z2911 120),(R (R Z6698 u46 46) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4020 u78 78) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1366 u28 28),(R Z4853 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2217,(R Z5688 u112 112),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6908,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z749,Z4182,Z749,Z749⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5005 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u16 Z2461 16),Z6046,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,(R (R Z7639 u28 28) u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),(R Z4649 u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R Z5220 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z6502 u28 28),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3866,(R Z7760 u30 30),Z334⟩,⟨Z1161,(R (R Z4776 u78 78) u109 109),Z1161,Z1161⟩,⟨(R u120 Z2059 120),(R Z5475 u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2934 121),(R Z6754 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4041 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,(R (R Z4881 u78 78) u109 109),Z1476,Z1476⟩,⟨Z2240,(R (R Z5789 u109 109) u112 112),Z2240,Z2240⟩,⟨Z3205,(R (R Z6982 u28 28) u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4254 u90 90) u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R Z1736 u42 42),(R Z5036 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,Z6138,Z2585,Z2585⟩,⟨Z3445,Z7262,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R (R Z7352 u28 28) u64 64),(R u1 Z14 1)⟩,⟨Z897,(R Z4346 u91 91),Z897,Z897⟩,⟨Z1802,(R Z5091 u91 91),Z1802,Z1802⟩,⟨Z2660,Z6238,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z182 1),Z3732,(R (R Z7688 u28 28) u30 30),(R u1 Z182 1)⟩,⟨Z1088,Z4686,Z1088,Z1088⟩,⟨Z1973,(R (R Z5285 u109 109) u112 112),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6557 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3973 u78 78),(R Z7827 u46 46),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R (R Z4801 u78 78) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2169 106),(R Z5529 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6834 u28 28),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4090 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1554 32),Z4916,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2403,(R (R Z5844 u112 112) u124 124),Z2403,Z2403⟩,⟨Z3259,(R Z7091 u46 46),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7517 u28 28),(R u65 Z32 65)⟩,⟨Z950,(R Z4488 u112 112),Z950,Z950⟩,⟨(R u4 Z1834 4),(R Z5135 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R Z6362 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3778,(R (R Z7717 u28 28) u64 64),Z248⟩,⟨Z1116,(R Z4742 u78 78),Z1116,Z1116⟩,⟨Z2007,(R (R Z5325 u90 90) u91 91),Z2007,Z2007⟩,⟨(R u120 Z2899 120),Z6654,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z461,(R (R Z3991 u78 78) u91 91),Z461,Z461⟩,⟨(R u57 Z1251 57),(R Z4821 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,(R Z5567 u112 112),Z2189,Z2189⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6878 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z716,(R Z4125 u90 90),Z716,Z716⟩,⟨Z1571,(R Z4971 u109 109),Z1571,Z1571⟩,⟨Z2420,(R Z5992 u30 30),Z2420,Z2420⟩,⟨Z3352,(R (R Z7136 u30 30) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3623,(R (R Z7587 u28 28) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4598,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R Z5176 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6453 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z303,Z3835,(R Z7738 u30 30),Z303⟩,⟨Z1135,(R (R Z4761 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2028,(R (R Z5424 u91 91) u112 112),Z2028,Z2028⟩,⟨(R u57 Z2918 57),Z6719,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4024 u78 78) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R Z4858 u78 78),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2222,(R Z5706 u124 124),Z2222,Z2222⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6916 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4195 u91 91),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u1 Z1668 1),Z5010,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7205 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3683,(R Z7643 u30 30),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z4654 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z5226,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6518 u28 28) u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,(R (R Z7767 u30 30) u64 64),(R u4 Z341 4)⟩,⟨Z1167,(R (R Z4781 u78 78) u124 124),Z1167,Z1167⟩,⟨(R u120 Z2068 120),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2938 121),(R Z6775 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z602,(R Z4045 u78 78),Z602,Z602⟩,⟨Z1485,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1485,Z1485⟩,⟨Z2259,(R Z5797 u112 112),Z2259,Z2259⟩,⟨Z3211,(R Z6989 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),(R Z4278 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R Z5041 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2607,Z6150,Z2607,Z2607⟩,⟨Z3470,Z7280,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R Z7358 u30 30) u46 46),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z4374,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1813,(R Z5097 u91 91),Z1813,Z1813⟩,⟨Z2666,(R Z6253 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R (R Z7692 u28 28) u30 30),(R u65 Z202 65)⟩,⟨(R Z1100 u30 30),Z4702,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z5296 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3977 u78 78),(R Z7837 u46 46),(R u65 Z415 65)⟩,⟨(R u120 Z1215 120),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2176 106),(R Z5535 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3001 57),(R Z6839 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4097,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1558 32),Z4928,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2407,(R Z5852 u112 112),Z2407,Z2407⟩,⟨(R u120 Z3292 120),(R Z7114 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R Z7522 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),Z4518,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5158 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z6398 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3787,(R (R Z7722 u28 28) u64 64),Z254⟩,⟨Z1120,(R Z4746 u78 78),Z1120,Z1120⟩,⟨Z2011,(R (R Z5382 u90 90) u109 109),Z2011,Z2011⟩,⟨(R u120 Z2903 120),(R Z6670 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z493,(R Z3996 u78 78),Z493,Z493⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4840 u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2195,(R Z5584 u124 124),Z2195,Z2195⟩,⟨(R (R Z3074 u28 28) u64 64),Z6885,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z723,Z4134,Z723,Z723⟩,⟨Z1594,Z4978,Z1594,Z1594⟩,⟨Z2445,Z6010,Z2445,Z2445⟩,⟨Z3359,(R Z7154 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R Z7604 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4612 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R (R Z5193 u90 90) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R Z6478 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z3841,(R Z7746 u30 30),Z321⟩,⟨Z1150,(R Z4766 u78 78),Z1150,Z1150⟩,⟨Z2034,(R Z5430 u91 91),Z2034,Z2034⟩,⟨(R u57 Z2922 57),Z6734,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4029 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R Z4871 u78 78),Z1447,Z1447⟩,⟨Z2226,(R (R Z5725 u109 109) u112 112),Z2226,Z2226⟩,⟨(R (R Z3183 u30 30) u46 46),Z6929,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4210,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u65 Z1698 65),Z5023,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6090,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7239 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,(R Z7656 u46 46),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),(R (R Z4662 u112 112) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R Z5232 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2785 117),(R (R Z6529 u28 28) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3879,Z7788,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1175,(R (R Z4785 u78 78) u90 90),Z1175,Z1175⟩,⟨(R u57 Z2095 57),(R (R Z5486 u91 91) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6798,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,Z4050,Z615,Z615⟩,⟨Z1496,(R Z4892 u78 78),Z1496,Z1496⟩,⟨(R u106 Z2270 106),Z5806,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3234 u64 64),(R Z7023 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4287 u90 90) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1755 106),(R Z5057 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,(R Z6166 u64 64),Z2613,Z2613⟩,⟨Z3489,(R Z7291 u64 64),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7342 u64 64),(R u1 Z5 1)⟩,⟨Z869,(R Z4314 u91 91),Z869,Z869⟩,⟨Z1782,(R (R Z5073 u90 90) u91 91),Z1782,Z1782⟩,⟨Z2639,(R Z6193 u30 30),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z172 68),Z3721,(R Z7674 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R Z4669 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z5261 u112 112),Z1965,Z1965⟩,⟨Z2806,(R Z6537 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R Z7795 u64 64),(R u68 Z372 68)⟩,⟨Z1180,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1180,Z1180⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5493 u91 91) u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,Z4066,Z637,Z637⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z4901 u78 78) u124 124),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2319 u46 46),(R (R Z5822 u109 109) u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3245,(R Z7057 u28 28),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7392 u46 46),(R u65 Z25 65)⟩,⟨Z928,Z4398,Z928,Z928⟩,⟨Z1818,Z5104,Z1818,Z1818⟩,⟨Z2681,Z6274,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3758,(R (R Z7701 u28 28) u46 46),(R u65 Z213 65)⟩,⟨Z1105,(R Z4733 u78 78),Z1105,Z1105⟩,⟨Z1998,(R Z5311 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2848 117),(R Z6614 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3984 u78 78),(R (R Z7845 u46 46) u64 64),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z4812 u78 78) u91 91),Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z5553,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3012 57),(R Z6846 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u16 Z709 16),Z4104,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 Z1563 32),(R (R Z4945 u90 90) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2412,Z5966,Z2412,Z2412⟩,⟨Z3323,(R (R Z7127 u28 28) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R Z7577 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z4530,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R (R Z5165 u109 109) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3805,(R (R Z7727 u28 28) u46 46),(R Z276 u78 78)⟩,⟨Z1125,(R (R Z4752 u78 78) u90 90),Z1125,Z1125⟩,⟨Z2018,(R (R Z5396 u90 90) u109 109),Z2018,Z2018⟩,⟨(R u120 Z2908 120),(R Z6690 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z518,(R Z4008 u78 78),Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z4850 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,(R Z5681 u109 109),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6901,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z746,(R Z4162 u112 112),Z746,Z746⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z4999 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6030,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3382,(R Z7171 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R Z7635 u28 28),(R u4 Z154 4)⟩,⟨Z1018,(R (R Z4638 u109 109) u124 124),Z1018,Z1018⟩,⟨(R Z1919 u109 109),(R (R Z5215 u91 91) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),(R (R Z6493 u28 28) u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,Z3861,(R Z7757 u30 30),Z330⟩,⟨Z1157,(R Z4772 u78 78),Z1157,Z1157⟩,⟨(R Z2054 u56 56),(R (R Z5457 u91 91) u112 112),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2930 121),Z6745,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4038 u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R (R Z4877 u78 78) u109 109),Z1473,Z1473⟩,⟨Z2237,(R (R Z5735 u112 112) u124 124),Z2237,Z2237⟩,⟨Z3200,Z6976,Z3200,Z3200⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4234,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1718,(R (R Z5033 u109 109) u124 124),Z1718,Z1718⟩,⟨Z2576,(R Z6126 u28 28),Z2576,Z2576⟩,⟨Z3430,(R Z7255 u30 30),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7347 u28 28),(R u1 Z11 1)⟩,⟨Z882,(R Z4334 u91 91),Z882,Z882⟩,⟨Z1790,(R Z5082 u90 90),Z1790,Z1790⟩,⟨Z2649,(R Z6218 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3727,(R (R Z7684 u46 46) u64 64),(R u1 Z176 1)⟩,⟨Z1070,Z4674,Z1070,Z1070⟩,⟨Z1970,Z5280,Z1970,Z1970⟩,⟨(R u53 Z2820 53),(R Z6549 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3947 u112 112),Z7810,(R u1 Z389 1)⟩,⟨(R u32 Z1187 32),(R (R Z4797 u78 78) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2163 106),(R (R Z5507 u91 91) u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2953 57),(R Z6830 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4078,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z4906 u91 91),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z5840 u112 112) u124 124),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3256,(R Z7067 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7503,(R u65 Z29 65)⟩,⟨Z940,Z4470,Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5112 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2704 120),Z6350,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z225,Z3762,(R (R Z7711 u28 28) u64 64),Z225⟩,⟨Z1113,(R Z4737 u78 78),Z1113,Z1113⟩,⟨Z2003,(R (R (R Z5320 u90 90) u91 91) u112 112),Z2003,Z2003⟩,⟨(R u120 Z2895 120),(R Z6638 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z436,(R (R Z3988 u78 78) u90 90),(R Z7852 u64 64),Z436⟩,⟨(R u57 Z1245 57),(R (R Z4818 u78 78) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2186 106),(R (R Z5563 u109 109) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3036 121),(R Z6865 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u16 Z713 16),Z4114,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1567,(R Z4965 u91 91),Z1567,Z1567⟩,⟨Z2416,(R Z5986 u28 28),Z2416,Z2416⟩,⟨Z3339,(R (R Z7133 u30 30) u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3617,(R Z7583 u28 28),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z4590 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5172 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),(R Z6446 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3823,(R (R Z7732 u28 28) u64 64),Z281⟩,⟨Z1129,(R Z4757 u78 78),Z1129,Z1129⟩,⟨Z2024,(R (R Z5402 u90 90) u112 112),Z2024,Z2024⟩,⟨(R u57 Z2914 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,(R (R Z4021 u78 78) u112 112),Z541,Z541⟩,⟨Z1367,(R Z4854 u78 78),Z1367,Z1367⟩,⟨Z2219,(R (R Z5690 u112 112) u124 124),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6910,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z750,Z4186,Z750,Z750⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z5006,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R u16 Z2463 16),Z6050,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3388,(R Z7184 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,(R Z7640 u28 28),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z4650 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1945 u46 46),(R Z5221 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),(R Z6506 u28 28),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R (R Z7762 u30 30) u64 64),(R u4 Z335 4)⟩,⟨Z1163,(R (R Z4777 u78 78) u112 112),Z1163,Z1163⟩,⟨Z2060,(R Z5476 u91 91),Z2060,Z2060⟩,⟨(R u121 Z2935 121),(R Z6760 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4042 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1478,(R (R Z4882 u78 78) u109 109),Z1478,Z1478⟩,⟨Z2241,(R Z5790 u109 109),Z2241,Z2241⟩,⟨Z3206,(R Z6983 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4258 u90 90),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R Z1738 u42 42),(R Z5037 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2598,Z6140,Z2598,Z2598⟩,⟨Z3446,(R Z7264 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3533,(R Z7353 u30 30),(R u1 Z15 1)⟩,⟨(R Z911 u90 90),(R (R Z4358 u91 91) u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1803,(R Z5093 u91 91),Z1803,Z1803⟩,⟨Z2661,Z6246,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R (R Z7689 u28 28) u30 30),(R u1 Z186 1)⟩,⟨Z1095,Z4690,Z1095,Z1095⟩,⟨Z1974,(R Z5290 u109 109),Z1974,Z1974⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6561 u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3974 u78 78),(R Z7831 u64 64),(R u1 Z401 1)⟩,⟨Z1209,(R (R Z4802 u78 78) u91 91),Z1209,Z1209⟩,⟨(R u106 Z2173 106),Z5530,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6835 u28 28) u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4092 u109 109),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u32 Z1555 32),(R Z4922 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2404,(R Z5845 u112 112),Z2404,Z2404⟩,⟨Z3260,(R Z7103 u46 46),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R (R Z7518 u28 28) u46 46),(R u65 Z33 65)⟩,⟨Z956,Z4490,Z956,Z956⟩,⟨(R u4 Z1836 4),Z5136,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2723 53),Z6374,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z249,Z3780,(R Z7718 u28 28),Z249⟩,⟨Z1117,(R (R Z4743 u78 78) u109 109),Z1117,Z1117⟩,⟨Z2008,(R (R Z5333 u90 90) u112 112),Z2008,Z2008⟩,⟨(R u120 Z2900 120),(R Z6658 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z3992 u78 78) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1279 121),(R (R Z4823 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2190,(R (R Z5569 u112 112) u124 124),Z2190,Z2190⟩,⟨Z3060,(R Z6879 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z717,(R Z4126 u90 90),Z717,Z717⟩,⟨Z1572,(R Z4972 u112 112),Z1572,Z1572⟩,⟨Z2421,Z5994,Z2421,Z2421⟩,⟨Z3353,(R Z7141 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R (R Z7593 u30 30) u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4600,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R Z5177 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),(R Z6454 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z306,Z3837,(R Z7739 u30 30),Z306⟩,⟨Z1137,(R Z4762 u78 78),Z1137,Z1137⟩,⟨Z2029,(R Z5425 u91 91),Z2029,Z2029⟩,⟨(R u57 Z2919 57),(R Z6720 u28 28),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z546,(R Z4026 u78 78),Z546,Z546⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z4868 u78 78) u109 109),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z2223,(R Z5717 u109 109),Z2223,Z2223⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6921 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z754 u80 80),Z4197,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1680,Z5011,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,Z7220,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3684,(R Z7644 u30 30),(R u68 Z164 68)⟩,⟨(R u53 Z1039 53),(R Z4655 u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1952,(R Z5227 u109 109),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6521 u28 28),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3876,Z7779,(R u16 (R u4 Z345 4) 16)⟩,⟨Z1169,(R Z4782 u78 78),Z1169,Z1169⟩,⟨(R u120 Z2072 120),(R (R Z5482 u91 91) u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2939 121),Z6776,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z603,(R Z4046 u78 78),Z603,Z603⟩,⟨Z1487,(R (R Z4887 u78 78) u112 112),Z1487,Z1487⟩,⟨Z2261,(R (R Z5799 u112 112) u124 124),Z2261,Z2261⟩,⟨Z3231,(R (R Z6991 u28 28) u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4282 u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),Z5042,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2608,(R Z6154 u46 46),Z2608,Z2608⟩,⟨Z3471,Z7284,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R (R Z7361 u30 30) u64 64),(R u65 Z21 65)⟩,⟨(R Z916 u90 90),Z4378,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1814,(R (R Z5099 u91 91) u124 124),Z1814,Z1814⟩,⟨Z2668,(R Z6254 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R (R (R Z7693 u28 28) u30 30) u46 46),(R u65 Z206 65)⟩,⟨(R Z1101 u30 30),Z4706,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1982,(R Z5297 u112 112),Z1982,Z1982⟩,⟨(R u117 Z2844 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3978 u78 78),(R Z7838 u46 46),(R u65 Z418 65)⟩,⟨(R u120 Z1218 120),(R (R Z4807 u78 78) u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2177 106),(R Z5539 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),(R Z6842 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z705,Z4098,Z705,Z705⟩,⟨(R u32 Z1559 32),(R Z4930 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2408,(R Z5914 u30 30),Z2408,Z2408⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7117 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R Z7535 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),(R Z4522 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),Z5160,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),Z6402,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z258,Z3789,(R (R Z7723 u28 28) u46 46),Z258⟩,⟨Z1121,(R (R Z4748 u78 78) u124 124),Z1121,Z1121⟩,⟨Z2012,(R (R Z5383 u90 90) u112 112),Z2012,Z2012⟩,⟨(R u120 Z2904 120),(R Z6673 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z509,(R Z4002 u78 78),Z509,Z509⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4842 u78 78) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2196,(R Z5585 u124 124),Z2196,Z2196⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6890 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z742,Z4142,Z742,Z742⟩,⟨Z1595,Z4993,Z1595,Z1595⟩,⟨Z2446,(R Z6014 u46 46),Z2446,Z2446⟩,⟨Z3373,(R Z7159 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,Z7613,(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z4614,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5199 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6486,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z322,Z3854,(R (R Z7750 u30 30) u46 46),Z322⟩,⟨Z1151,(R Z4767 u78 78),Z1151,Z1151⟩,⟨Z2035,(R (R Z5446 u91 91) u109 109),Z2035,Z2035⟩,⟨(R u57 Z2926 57),(R Z6737 u28 28),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4030 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R Z1469 u30 30),(R (R Z4873 u78 78) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2232,(R Z5730 u109 109),Z2232,Z2232⟩,⟨Z3196,(R Z6931 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z762 16),(R Z4222 u109 109),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u65 Z1700 65),Z5024,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R (R Z7244 u28 28) u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,(R Z7659 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R (R Z4663 u112 112) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z5233,Z1961,Z1961⟩,⟨(R u117 Z2786 117),(R (R Z6530 u28 28) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R Z7790 u64 64),(R u4 Z353 4)⟩,⟨Z1176,(R (R Z4787 u78 78) u90 90),Z1176,Z1176⟩,⟨(R u57 Z2100 57),(R (R Z5488 u91 91) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R Z6808 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4058 u90 90),Z618,Z618⟩,⟨Z1497,(R Z4893 u78 78),Z1497,Z1497⟩,⟨(R u106 Z2272 106),(R (R Z5817 u109 109) u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3235 u64 64),(R Z7027 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4290 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5059,Z1761,Z1761⟩,⟨Z2620,Z6170,Z2620,Z2620⟩,⟨Z3495,(R Z7310 u30 30),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R Z7343 u28 28) u30 30),(R u1 Z7 1)⟩,⟨Z875,(R Z4315 u91 91),Z875,Z875⟩,⟨Z1787,(R Z5077 u90 90),Z1787,Z1787⟩,⟨Z2645,Z6206,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z173 68),Z3722,(R Z7677 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z4670 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z5266,Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R Z6541 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3885,Z7801,(R u68 Z373 68)⟩,⟨Z1181,(R (R Z4793 u78 78) u90 90),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5497 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R Z6825 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,Z4068,Z639,Z639⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z4902 u78 78) u124 124),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2320 u46 46),(R Z5823 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3246,(R Z7058 u30 30),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R (R Z7394 u46 46) u64 64),(R u65 Z26 65)⟩,⟨Z932,(R Z4410 u124 124),Z932,Z932⟩,⟨(R u4 Z1822 4),Z5106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2693 120),(R Z6278 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3759,(R Z7702 u28 28),(R u65 Z214 65)⟩,⟨Z1107,(R Z4734 u78 78),Z1107,Z1107⟩,⟨Z1999,(R (R Z5313 u90 90) u91 91),Z1999,Z1999⟩,⟨(R u120 Z2890 120),(R Z6626 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3985 u78 78) u90 90),(R Z7847 u64 64),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4814 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2183 106),(R Z5556 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3013 57),(R (R Z6847 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4110 u124 124),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1564,(R Z4952 u91 91),Z1564,Z1564⟩,⟨Z2413,Z5974,Z2413,Z2413⟩,⟨Z3325,(R Z7128 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,(R (R Z7578 u28 28) u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4542 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R (R Z5169 u109 109) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6430,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z277,Z3806,(R (R Z7728 u28 28) u46 46),Z277⟩,⟨Z1126,(R (R Z4753 u78 78) u91 91),Z1126,Z1126⟩,⟨Z2021,(R (R Z5398 u90 90) u112 112),Z2021,Z2021⟩,⟨(R u120 Z2909 120),(R Z6692 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z526,(R Z4016 u78 78),Z526,Z526⟩,⟨(R Z1364 u28 28),(R (R Z4851 u78 78) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,(R (R Z5684 u109 109) u124 124),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6904,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z747,Z4166,Z747,Z747⟩,⟨(R Z1603 u96 96),Z5001,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6034,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3384,(R Z7177 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R Z7636 u28 28),(R u4 Z156 4)⟩,⟨Z1023,(R Z4642 u109 109),Z1023,Z1023⟩,⟨Z1924,(R Z5217 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R (R Z6494 u28 28) u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z332,Z3862,(R (R Z7758 u30 30) u64 64),Z332⟩,⟨Z1158,(R Z4773 u78 78),Z1158,Z1158⟩,⟨(R Z2055 u56 56),(R (R Z5473 u91 91) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2932 121),(R Z6747 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4039 u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,(R (R Z4878 u78 78) u109 109),Z1474,Z1474⟩,⟨Z2238,(R Z5736 u112 112),Z2238,Z2238⟩,⟨Z3203,(R Z6978 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4242 u124 124),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R Z1734 u42 42),(R Z5034 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2581,(R Z6129 u30 30),Z2581,Z2581⟩,⟨Z3441,(R (R Z7256 u30 30) u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R (R Z7349 u28 28) u46 46),(R u1 Z12 1)⟩,⟨Z887,(R (R Z4342 u91 91) u112 112),Z887,Z887⟩,⟨Z1796,(R Z5088 u91 91),Z1796,Z1796⟩,⟨Z2658,Z6222,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3729,(R Z7686 u64 64),(R u1 Z180 1)⟩,⟨Z1076,Z4676,Z1076,Z1076⟩,⟨Z1971,(R Z5282 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2821 53),(R (R Z6553 u30 30) u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3950,(R Z7812 u46 46),(R u1 Z392 1)⟩,⟨(R u32 Z1193 32),(R (R Z4798 u78 78) u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2164 106),Z5523,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),(R Z6832 u28 28),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4080,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z4912,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2401,(R Z5841 u112 112),Z2401,Z2401⟩,⟨Z3257,(R Z7085 u30 30),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨Z941,(R Z4482 u109 109),Z941,Z941⟩,⟨(R u4 Z1831 4),Z5113,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2716 u124 124),(R Z6358 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z228,Z3763,(R Z7713 u28 28),Z228⟩,⟨Z1114,(R Z4739 u78 78),Z1114,Z1114⟩,⟨Z2004,(R (R Z5321 u90 90) u91 91),Z2004,Z2004⟩,⟨(R u120 Z2896 120),Z6642,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z440,(R (R Z3989 u78 78) u91 91),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z4819 u78 78) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2187 106),(R Z5564 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3037 121),(R Z6870 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u16 Z714 16),Z4118,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1568,Z4968,Z1568,Z1568⟩,⟨Z2417,(R Z5989 u30 30),Z2417,Z2417⟩,⟨Z3341,(R Z7134 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,(R (R Z7584 u28 28) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z992 u28 28),(R Z4594 u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1871,(R Z5173 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R Z6449 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z301,Z3830,(R Z7733 u30 30),Z301⟩,⟨Z1130,(R Z4759 u78 78),Z1130,Z1130⟩,⟨Z2026,(R Z5422 u91 91),Z2026,Z2026⟩,⟨(R u57 Z2916 57),Z6702,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4022 u78 78) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z4856 u78 78) u124 124),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2220,(R Z5691 u112 112),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z751,(R Z4190 u90 90),Z751,Z751⟩,⟨Z1659,Z5007,Z1659,Z1659⟩,⟨(R u16 Z2472 16),Z6054,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3390,Z7185,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,(R Z7641 u28 28),(R u68 Z161 68)⟩,⟨(R u53 Z1033 53),(R Z4652 u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1948 u46 46),Z5223,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6510 u28 28),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3873,(R (R Z7763 u30 30) u46 46),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1164,(R Z4778 u78 78),Z1164,Z1164⟩,⟨(R u120 Z2062 120),(R (R Z5478 u91 91) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2936 121),(R Z6768 u28 28),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4043 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1479,(R (R Z4883 u78 78) u112 112),Z1479,Z1479⟩,⟨Z2242,(R Z5795 u109 109),Z2242,Z2242⟩,⟨Z3208,(R Z6987 u28 28),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z780 16),(R Z4266 u90 90),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u106 Z1743 106),(R (R Z5039 u112 112) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2601,Z6142,Z2601,Z2601⟩,⟨Z3458,(R Z7274 u46 46),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R Z7356 u30 30),(R u1 Z16 1)⟩,⟨Z913,(R Z4362 u91 91),Z913,Z913⟩,⟨Z1805,(R (R Z5094 u91 91) u109 109),Z1805,Z1805⟩,⟨Z2662,(R Z6249 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z188 1),Z3735,(R (R Z7690 u28 28) u30 30),(R u1 Z188 1)⟩,⟨(R Z1097 u30 30),Z4692,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,(R Z5293 u112 112),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6562 u30 30),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3975 u78 78),Z7835,(R u1 Z402 1)⟩,⟨Z1211,(R (R Z4804 u78 78) u91 91),Z1211,Z1211⟩,⟨(R u106 Z2174 106),Z5533,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,(R Z6836 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z654 16),(R Z4094 u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u32 Z1556 32),Z4923,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2405,(R (R Z5850 u112 112) u124 124),Z2405,Z2405⟩,⟨Z3261,(R Z7107 u28 28),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7520 u28 28),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R Z4502 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5141 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R Z6386 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,Z3784,(R (R Z7719 u28 28) u46 46),Z250⟩,⟨Z1118,(R (R Z4744 u78 78) u112 112),Z1118,Z1118⟩,⟨Z2009,(R (R Z5356 u90 90) u112 112),Z2009,Z2009⟩,⟨(R u120 Z2901 120),Z6662,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u106 Z470 106),(R Z3993 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1280 121),(R Z4824 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,(R Z5570 u112 112),Z2193,Z2193⟩,⟨Z3066,(R (R Z6880 u46 46) u64 64),Z3066,Z3066⟩⟩,⟨⟨Z718,(R Z4127 u90 90),Z718,Z718⟩,⟨Z1573,(R Z4976 u124 124),Z1573,Z1573⟩,⟨Z2426,Z6002,Z2426,Z2426⟩,⟨Z3355,Z7142,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R Z7601 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z4604,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),Z5185,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),Z6470,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,Z3839,(R (R Z7740 u30 30) u64 64),Z316⟩,⟨Z1146,(R Z4763 u78 78),Z1146,Z1146⟩,⟨Z2030,(R (R Z5428 u91 91) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6725,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4027 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4869 u78 78) u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2224,(R Z5718 u112 112),Z2224,Z2224⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6922 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z755 u80 80),Z4199,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5021 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6082,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R Z7237 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3686,(R (R Z7648 u30 30) u46 46),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),(R Z4656 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,(R Z5228 u112 112),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6523 u28 28),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3877,(R Z7783 u46 46),(R u4 Z347 4)⟩,⟨Z1172,(R Z4783 u78 78),Z1172,Z1172⟩,⟨(R Z2078 u112 112),(R (R Z5483 u91 91) u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2940 121),(R Z6778 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,(R Z4047 u78 78),Z605,Z605⟩,⟨Z1490,(R (R Z4888 u78 78) u112 112),Z1490,Z1490⟩,⟨(R Z2264 u42 42),(R Z5800 u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3232 u64 64),(R (R Z7000 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4285 u90 90) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5046,Z1750,Z1750⟩,⟨Z2609,Z6158,Z2609,Z2609⟩,⟨Z3472,(R Z7287 u46 46),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7366 u46 46),(R u65 Z22 65)⟩,⟨Z917,Z4386,Z917,Z917⟩,⟨Z1815,(R Z5100 u91 91),Z1815,Z1815⟩,⟨Z2674,(R Z6256 u30 30),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R (R Z7694 u28 28) u30 30),(R u65 Z207 65)⟩,⟨(R Z1102 u30 30),(R Z4722 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1984,Z5305,Z1984,Z1984⟩,⟨(R u117 Z2845 117),(R Z6586 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3979 u78 78),(R (R Z7839 u46 46) u64 64),(R u65 Z421 65)⟩,⟨(R u120 Z1221 120),(R (R Z4808 u78 78) u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2178 106),Z5540,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3003 57),(R Z6843 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u16 Z706 16),Z4099,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1560 32),Z4932,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2409,Z5954,Z2409,Z2409⟩,⟨Z3317,(R (R Z7118 u28 28) u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z7548 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R Z4524 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5162 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6406 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z264,Z3792,(R Z7724 u28 28),Z264⟩,⟨Z1122,(R Z4749 u78 78),Z1122,Z1122⟩,⟨Z2013,(R (R Z5387 u90 90) u124 124),Z2013,Z2013⟩,⟨(R u120 Z2905 120),Z6678,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z512,(R Z4004 u78 78),Z512,Z512⟩,⟨(R Z1312 u28 28),(R Z4844 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2198,(R Z5656 u112 112),Z2198,Z2198⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6891 u30 30),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z743,Z4146,Z743,Z743⟩,⟨Z1599,(R Z4995 u112 112),Z1599,Z1599⟩,⟨Z2447,Z6018,Z2447,Z2447⟩,⟨Z3375,(R Z7167 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,Z7624,(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),(R (R Z4622 u109 109) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R (R Z5201 u90 90) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z6489 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z327,Z3858,(R Z7754 u30 30),Z327⟩,⟨Z1153,(R (R Z4768 u78 78) u90 90),Z1153,Z1153⟩,⟨(R Z2051 u56 56),(R (R Z5447 u91 91) u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2927 57),(R Z6738 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4031 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1470 u30 30),(R Z4874 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2233,(R Z5731 u109 109),Z2233,Z2233⟩,⟨Z3197,(R Z6960 u28 28),Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R Z4226 u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u65 Z1703 65),(R Z5026 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R Z7245 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,(R Z7663 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R (R Z4664 u112 112) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z5234,Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R (R Z6531 u28 28) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R Z7791 u46 46),(R u68 Z361 68)⟩,⟨Z1177,(R (R Z4788 u78 78) u90 90),Z1177,Z1177⟩,⟨(R u57 Z2102 57),(R (R Z5489 u91 91) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R Z6814 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z619,(R Z4060 u90 90),Z619,Z619⟩,⟨Z1498,(R (R Z4895 u78 78) u124 124),Z1498,Z1498⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5818 u109 109) u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3237,(R Z7031 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4302 u90 90) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5064,Z1765,Z1765⟩,⟨Z2623,Z6178,Z2623,Z2623⟩,⟨Z3498,(R Z7332 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7344 u28 28),(R u1 Z8 1)⟩,⟨Z877,(R Z4322 u91 91),Z877,Z877⟩,⟨Z1788,(R Z5079 u90 90),Z1788,Z1788⟩,⟨Z2647,Z6210,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z174 68),Z3725,(R Z7678 u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4671 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z5278 u112 112),Z1968,Z1968⟩,⟨(R u53 Z2818 53),(R Z6545 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,Z7803,(R u68 Z379 68)⟩,⟨Z1182,(R (R Z4794 u78 78) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5501 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z6828 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4074,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z4903 u78 78),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2321,(R Z5827 u109 109),Z2321,Z2321⟩,⟨Z3247,(R Z7064 u46 46),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7501 u28 28),(R u65 Z27 65)⟩,⟨Z935,Z4414,Z935,Z935⟩,⟨(R u4 Z1825 4),(R Z5108 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2698 120),Z6282,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3760,(R (R Z7704 u28 28) u64 64),(R u65 Z218 65)⟩,⟨Z1108,(R (R Z4735 u78 78) u90 90),Z1108,Z1108⟩,⟨Z2000,(R (R Z5316 u90 90) u91 91),Z2000,Z2000⟩,⟨(R u120 Z2893 120),Z6630,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3986 u78 78) u90 90),(R (R Z7850 u46 46) u64 64),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z4815 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2184 106),Z5557,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3014 57),(R Z6852 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4112 u124 124),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1565,(R (R Z4959 u91 91) u112 112),Z1565,Z1565⟩,⟨Z2414,Z5978,Z2414,Z2414⟩,⟨Z3331,(R Z7131 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,(R Z7579 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4546,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z5170 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R Z6434 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3808,(R (R (R Z7729 u28 28) u46 46) u64 64),(R Z279 u78 78)⟩,⟨Z1127,(R Z4754 u78 78),Z1127,Z1127⟩,⟨Z2022,(R (R (R Z5400 u90 90) u112 112) u124 124),Z2022,Z2022⟩,⟨(R u120 Z2910 120),(R Z6694 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z532,(R (R Z4018 u78 78) u109 109),Z532,Z532⟩,⟨(R Z1365 u28 28),(R (R Z4852 u78 78) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2216,(R Z5687 u112 112),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6906 u28 28),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z748,(R Z4178 u124 124),Z748,Z748⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5004 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2459,Z6038,Z2459,Z2459⟩,⟨Z3385,(R Z7178 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,(R Z7637 u28 28),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z4648 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z5219 u91 91) u124 124),Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R Z6498 u28 28),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z333,Z3864,(R (R Z7759 u30 30) u46 46),Z333⟩,⟨Z1160,(R Z4775 u78 78),Z1160,Z1160⟩,⟨(R Z2056 u56 56),(R (R Z5474 u91 91) u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2933 121),(R Z6753 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4040 u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1475,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1475,Z1475⟩,⟨Z2239,(R Z5737 u112 112),Z2239,Z2239⟩,⟨Z3204,(R Z6981 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z4250,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1735,(R Z5035 u109 109),Z1735,Z1735⟩,⟨Z2582,(R Z6130 u30 30),Z2582,Z2582⟩,⟨Z3443,(R Z7261 u46 46),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,(R Z7350 u28 28),(R u1 Z13 1)⟩,⟨Z888,(R (R Z4344 u91 91) u112 112),Z888,Z888⟩,⟨Z1799,(R Z5090 u91 91),Z1799,Z1799⟩,⟨Z2659,Z6226,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z181 1),Z3730,(R Z7687 u64 64),(R u1 Z181 1)⟩,⟨Z1082,(R Z4682 u124 124),Z1082,Z1082⟩,⟨Z1972,Z5283,Z1972,Z1972⟩,⟨(R u53 Z2822 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3954,Z7824,(R u1 Z396 1)⟩,⟨(R u32 Z1196 32),(R (R Z4799 u78 78) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2167 106),(R Z5525 u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2977 121),(R Z6833 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4088,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1553,(R Z4914 u112 112),Z1553,Z1553⟩,⟨Z2402,(R Z5842 u112 112),Z2402,Z2402⟩,⟨Z3258,Z7087,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z7512 u28 28) u30 30),(R u65 Z31 65)⟩,⟨Z944,(R Z4486 u112 112),Z944,Z944⟩,⟨(R u4 Z1833 4),(R Z5131 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z6361 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z236,Z3776,(R (R Z7714 u28 28) u46 46),Z236⟩,⟨Z1115,(R Z4740 u78 78),Z1115,Z1115⟩,⟨Z2005,(R (R Z5322 u90 90) u91 91),Z2005,Z2005⟩,⟨(R u120 Z2897 120),Z6646,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z446,(R (R Z3990 u78 78) u91 91),Z446,Z446⟩,⟨(R u57 Z1250 57),(R Z4820 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2188 106),(R Z5566 u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3039 121),(R Z6873 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 Z715 16),Z4120,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1569,Z4970,Z1569,Z1569⟩,⟨Z2418,(R Z5990 u30 30),Z2418,Z2418⟩,⟨Z3351,(R Z7135 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,(R Z7586 u28 28),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z4596 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R (R Z5175 u112 112) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R Z6450 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z302,Z3833,(R (R Z7737 u30 30) u46 46),Z302⟩,⟨Z1134,(R (R Z4760 u78 78) u109 109),Z1134,Z1134⟩,⟨Z2027,(R (R Z5423 u91 91) u109 109),Z2027,Z2027⟩,⟨(R u57 Z2917 57),(R Z6710 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4023 u78 78) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R Z4857 u78 78),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2221,(R Z5692 u112 112),Z2221,Z2221⟩,⟨Z3158,Z6914,Z3158,Z3158⟩⟩,⟨⟨(R Z752 u80 80),(R Z4194 u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5009 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6061 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3412,(R Z7187 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3680,(R (R Z7642 u28 28) u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1036 53),(R Z4653 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1949 u46 46),Z5224,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6514 u28 28),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u4 Z340 4)⟩,⟨Z1165,(R Z4779 u78 78),Z1165,Z1165⟩,⟨(R u120 Z2066 120),(R Z5479 u91 91),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2937 121),(R Z6769 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4044 u78 78),Z599,Z599⟩,⟨Z1481,(R (R Z4884 u78 78) u112 112),Z1481,Z1481⟩,⟨Z2248,(R Z5796 u112 112),Z2248,Z2248⟩,⟨Z3209,(R (R Z6988 u28 28) u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z814 1),(R Z4270 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5040 u112 112),Z1744,Z1744⟩,⟨Z2602,Z6146,Z2602,Z2602⟩,⟨Z3469,Z7275,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z7357 u30 30),(R u1 Z18 1)⟩,⟨(R Z914 u90 90),(R Z4366 u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1808,(R (R Z5095 u91 91) u112 112),Z1808,Z1808⟩,⟨Z2665,(R Z6250 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z192 1),Z3737,(R (R Z7691 u28 28) u30 30),(R u1 Z192 1)⟩,⟨(R Z1098 u30 30),(R Z4698 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,(R (R Z5295 u112 112) u124 124),Z1976,Z1976⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6565 u30 30) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3976 u78 78),(R Z7836 u64 64),(R u1 Z404 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2175 106),(R Z5534 u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3000 57),(R (R Z6838 u28 28) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4096 u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u32 Z1557 32),Z4925,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2406,(R (R Z5851 u112 112) u124 124),Z2406,Z2406⟩,⟨Z3263,(R Z7108 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7521 u28 28) u64 64),Z35⟩,⟨Z966,Z4510,Z966,Z966⟩,⟨(R u4 Z1838 4),(R Z5157 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6394,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3786,(R Z7720 u28 28),Z251⟩,⟨Z1119,(R Z4745 u78 78),Z1119,Z1119⟩,⟨Z2010,(R (R Z5366 u90 90) u112 112),Z2010,Z2010⟩,⟨(R u120 Z2902 120),Z6666,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z3995 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4825 u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2194,(R Z5571 u112 112),Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R Z6882 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z722,(R Z4130 u91 91),Z722,Z722⟩,⟨Z1593,Z4977,Z1593,Z1593⟩,⟨Z2444,Z6006,Z2444,Z2444⟩,⟨Z3357,(R Z7144 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,Z7602,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4610 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),(R Z5190 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),Z6474,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z317,Z3840,(R Z7743 u30 30),Z317⟩,⟨Z1148,(R (R Z4765 u78 78) u124 124),Z1148,Z1148⟩,⟨Z2032,(R Z5429 u91 91),Z2032,Z2032⟩,⟨(R u57 Z2921 57),(R Z6727 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4028 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z4870 u78 78),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2225,Z5724,Z2225,Z2225⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6923,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z756 u80 80),Z4206,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5022 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6086 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R (R Z7238 u28 28) u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3689,(R (R Z7651 u30 30) u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R (R Z4661 u112 112) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,Z5230,Z1957,Z1957⟩,⟨(R u117 Z2784 117),(R Z6526 u28 28),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3878,(R Z7787 u46 46),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1174,(R (R (R Z4784 u78 78) u90 90) u91 91),Z1174,Z1174⟩,⟨Z2083,(R (R (R Z5485 u91 91) u109 109) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R Z6795 u28 28),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z609,(R Z4048 u78 78),Z609,Z609⟩,⟨Z1495,(R (R Z4891 u78 78) u124 124),Z1495,Z1495⟩,⟨(R Z2268 u42 42),(R Z5801 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3233 u64 64),(R Z7005 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4286 u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),(R Z5055 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2611,Z6162,Z2611,Z2611⟩,⟨Z3475,(R (R Z7289 u46 46) u64 64),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R Z7369 u64 64),(R u65 Z23 65)⟩,⟨Z922,(R Z4393 u112 112),Z922,Z922⟩,⟨Z1816,(R Z5101 u91 91),Z1816,Z1816⟩,⟨Z2675,Z6266,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z208 65),Z3750,(R (R (R Z7696 u28 28) u30 30) u64 64),(R u65 Z208 65)⟩,⟨Z1103,(R Z4726 u124 124),Z1103,Z1103⟩,⟨Z1986,Z5306,Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z6594,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3980 u78 78),(R Z7841 u64 64),(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2179 106),(R Z5551 u109 109),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3010 57),(R (R Z6844 u30 30) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z707 16),Z4100,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1561 32),(R Z4938 u90 90),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2410,Z5958,Z2410,Z2410⟩,⟨Z3319,(R Z7119 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R Z7567 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z4526 u112 112),Z970,Z970⟩,⟨(R u68 Z1854 68),Z5163,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),(R Z6409 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z270,Z3801,(R Z7725 u28 28),Z270⟩,⟨Z1123,(R Z4750 u78 78),Z1123,Z1123⟩,⟨Z2014,(R Z5389 u90 90),Z2014,Z2014⟩,⟨(R u120 Z2906 120),Z6682,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z514,(R Z4006 u78 78),Z514,Z514⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4846 u78 78) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2202,(R Z5673 u112 112),Z2202,Z2202⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6897 u46 46),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z744,Z4154,Z744,Z744⟩,⟨(R (R Z1600 u91 91) u96 96),Z4996,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6022,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3376,(R Z7168 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R (R Z7633 u28 28) u30 30),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R (R Z4624 u109 109) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R Z5208 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),(R Z6491 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z328,Z3859,(R (R Z7755 u30 30) u46 46),Z328⟩,⟨Z1154,(R (R Z4769 u78 78) u91 91),Z1154,Z1154⟩,⟨Z2052,(R (R Z5451 u91 91) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2928 57),Z6740,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4032 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1471 u30 30),(R Z4875 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2234,(R Z5732 u112 112),Z2234,Z2234⟩,⟨Z3198,(R Z6967 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4228 u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1706,Z5028,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6102,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R (R Z7247 u28 28) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3697,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z4666 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z5251 u112 112),Z1963,Z1963⟩,⟨(R u117 Z2788 117),(R Z6533 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R Z7792 u46 46),(R u68 Z366 68)⟩,⟨Z1178,(R (R Z4790 u78 78) u90 90),Z1178,Z1178⟩,⟨(R Z2105 u42 42),(R (R (R Z5491 u91 91) u112 112) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2945 121),(R Z6818 u28 28),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z620,(R Z4062 u91 91),Z620,Z620⟩,⟨Z1499,(R Z4896 u78 78),Z1499,Z1499⟩,⟨(R Z2316 u46 46),(R (R (R Z5820 u109 109) u112 112) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3243,(R Z7042 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z859,(R Z4306 u90 90),Z859,Z859⟩,⟨Z1766,(R Z5070 u124 124),Z1766,Z1766⟩,⟨Z2634,Z6182,Z2634,Z2634⟩,⟨Z3500,(R Z7333 u30 30),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39139 ok39139)
