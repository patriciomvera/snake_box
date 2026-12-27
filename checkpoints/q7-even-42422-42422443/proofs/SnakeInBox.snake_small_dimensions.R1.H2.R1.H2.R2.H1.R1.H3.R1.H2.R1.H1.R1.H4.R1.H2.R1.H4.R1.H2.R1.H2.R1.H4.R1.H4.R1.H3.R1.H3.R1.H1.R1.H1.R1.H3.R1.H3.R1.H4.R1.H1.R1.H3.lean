import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s38349 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1153024870511509552) (lf 155653)) (node (lf 125905692565667) (lf 1135006071070359604) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911243935) (lf 7822203208151649861676) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690001999) (lf 1022407285701640218) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1646745) (lf 3522871) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 125353251864666) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973352521) (lf 95663954804782) (lf 5973352521) (lf 5973352521)) (node (lf 16175128745) (lf 140754334236734) (lf 16175128745) (lf 16175128745))) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 112161863598126) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609439694991) (lf 9298086856935755857978) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 6936768483318561112078) (lf 7584211023) (lf 7584211023))) (node (node (lf 14564139161) (lf 17046683653) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 138552290541646) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 9371981935014948159574) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 8191201127926667378710) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204359) (lf 3326223) (lf 7674692312553558081592) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 139646903238710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 466993) (lf 8855355984270085161004) (lf 466993) (lf 466993)) (node (lf 140202699579551) (lf 1022424878559035428) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 139647037456480) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214667) (lf 7600896326860307644468) (lf 5302214667) (lf 5302214667)) (node (lf 909411) (lf 140752723837016) (lf 909411) (lf 909411))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 117659824472116) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192783) (lf 9372026955618059157562) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 6493929535256949604372) (lf 16040714415) (lf 16040714415))) (node (node (lf 4228112411) (lf 1134993976442454046) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 15301640282) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976631495) (lf 1144046255204073568) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105561) (lf 7010591495007622332442) (lf 2105561) (lf 2105561)))) (node (node (node (lf 1220741) (lf 3277083) (lf 7674701321951836094524) (lf 1220741)) (node (lf 11342766245) (lf 112159112298572) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 1144008871808598060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794705) (lf 1022418282294476848) (lf 794705) (lf 794705))) (node (node (lf 43433863667727) (lf 3260753) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 94568603549726) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 9371972909123995729972) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 7674638245168773726220) (lf 1958059) (lf 1958059))) (node (node (lf 954862087250813060) (lf 11543814188) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447603) (lf 15435874358) (lf 103916265447603) (lf 103916265447603)) (node (lf 1080978823360118928) (lf 8412679181188222074958) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16174948529) (lf 7010609506107596963860) (lf 16174948529) (lf 16174948529))) (node (node (lf 122606218076303) (lf 1080958477495304236) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094074925) (lf 138554572243056) (lf 4094074925) (lf 4094074925)) (node (lf 103971162662587912732344344) (lf 1022408384407977998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140754468946156) (lf 7231952429390097743908) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 598041) (lf 3391789) (lf 8191291221909447508030) (lf 598041)) (node (lf 3959775243) (lf 116557292978260) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821732469624815622) (lf 918829987938271278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 1022425979412856888) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7600842271574581174406) (lf 3195229) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 11543167020) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784527) (lf 131948912263222) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 6789077437138304417806) (lf 8389500973) (lf 8389500973))) (node (node (lf 963857191810515078) (lf 14228185172) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930791) (lf 116561923440716) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933445) (lf 1135023662652194900) (lf 5704933445) (lf 5704933445)) (node (lf 2023603) (lf 6494001593950499291158) (lf 2023603) (lf 2023603))) (node (node (lf 2617548835) (lf 1080959577006932014) (lf 2617548835) (lf 2617548835)) (node (lf 4228341791) (lf 837756398149779486) (lf 4228341791) (lf 4228341791)) (node (lf 6510305357) (lf 1022421578950361108) (lf 6510305357) (lf 6510305357)) (node (lf 9445881521099734106302) (lf 7674701309857208188966) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548871) (lf 3260681) (lf 1153025970023153712) (lf 548871)) (node (lf 6641602578041397330052) (lf 113258623778870) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015844126878) (lf 9371729710346070769708) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825498701855) (lf 1022420479841370138) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1812045835) (lf 3359035) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 138547391594586) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646791) (lf 1026916379263762478) (lf 1646791) (lf 1646791)) (node (lf 16175112393) (lf 1022439174357893188) (lf 16175112393) (lf 16175112393))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 11677679662) (lf 132503030849681) (lf 132503030849681)) (node (lf 131406606491791) (lf 9298122885732774887482) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927727) (lf 1153018271159943182) (lf 7449927727) (lf 7449927727))) (node (node (lf 10404368998033136959498) (lf 86870344515614) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 33539064422427) (lf 14227865684) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641372183) (lf 131948912312410) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 1153025968278323222) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335435) (lf 3277077) (lf 8191210153817619808312) (lf 1335435)) (node (lf 783718705347707014) (lf 954865384644313146) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13356277955) (lf 954857685043019820) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757470) (lf 140752723410980) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 1135032459483644004) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 9371783757939645825076) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 7674512144379207122956) (lf 811051) (lf 811051))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 9298113888429124780108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 6493947549655459119124) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375596055) (lf 810742499852582956) (lf 6375596055) (lf 6375596055)) (node (lf 9224227824150620029098) (lf 17046683738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976533143) (lf 9298240002412830916708) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753998905528) (lf 8191210137324945391642) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 188423) (lf 3277089) (lf 1153029269363392572) (lf 188423)) (node (lf 11879653541) (lf 1144026464464650316) (lf 11879653541) (lf 11879653541)) (node (lf 117111747322053) (lf 9298239971626505338924) (lf 117111747322053) (lf 117111747322053)) (node (lf 843875) (lf 1022424879364341808) (lf 843875) (lf 843875))) (node (node (lf 96216999387275) (lf 3490135) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 102265185058846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 9372080995515052818484) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 7969840193544191967244) (lf 2056363) (lf 2056363))) (node (node (lf 84022336846697872777953286) (lf 12080685108) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995733) (lf 112162668904506) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167571) (lf 1135020364117262414) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 8191210134026410508308) (lf 958563) (lf 958563))) (node (node (lf 122608365592727) (lf 810743599364210734) (lf 122608365592727) (lf 122608365592727)) (node (lf 103916399665325) (lf 6862963501421172195358) (lf 103916399665325) (lf 103916399665325)) (node (lf 119311441764553) (lf 1022425976594284558) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089087) (lf 8191210142822503530532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187975) (lf 3359023) (lf 1153043563148984382) (lf 1187975)) (node (lf 11611234443) (lf 1080980467727859796) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 927837187193028654) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 140754334187576) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 139279) (lf 3514795) (lf 139279) (lf 139279)) (node (lf 8781505959783715651750) (lf 116559775957036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 139646433230902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 1153003977508569102) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 1106010) (lf 3825410071) (lf 3825410071)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385237) (lf 9371981933915436531796) (lf 5973385237) (lf 5973385237)) (node (lf 1859795) (lf 6936768487716607623190) (lf 1859795) (lf 1859795))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 12013854883) (lf 12013854883)) (node (lf 8523341879) (lf 8855355976573503766558) (lf 8523341879) (lf 8523341879)) (node (lf 8389353549) (lf 1022439171136667668) (lf 8389353549) (lf 8389353549)) (node (lf 17249067261) (lf 1153040263003439142) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 1153030368069730352) (lf 286739)) (node (lf 8412526040113757855876) (lf 9060433974) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650795946142) (lf 9371756731943835041836) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364451407) (lf 1022435873004388378) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10403029131) (lf 3506491) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 125353386082400) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 1144009971320225838) (lf 14564335817) (lf 14564335817)) (node (lf 1974473) (lf 1022435875957178438) (lf 1974473) (lf 1974473))) (node (node (lf 1812127763) (lf 3506545) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 131953073193006) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8781650092566125297806) (lf 1080966172667281466) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 8191201123528620867598) (lf 17114734831) (lf 17114734831))) (node (node (lf 86871821664394) (lf 954849991481524254) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 14362034262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 1144039658134208602) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 1153043560464629782) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3211543) (lf 7969885253729721565240) (lf 1597603)) (node (lf 1035923583015338118) (lf 1026922978682372154) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161600707) (lf 963864884297777196) (lf 14161600707) (lf 14161600707)) (node (lf 6510338137) (lf 1022420480646676518) (lf 6510338137) (lf 6510338137))) (node (node (lf 112711552868493) (lf 3408207) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1135033558861054054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 927840485727911988) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 6789140486433576091660) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 12482723894) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1080976068271882316) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194321) (lf 6936768486617095995412) (lf 16175194321) (lf 16175194321))) (node (node (lf 17044242358287) (lf 927836090164428844) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 16912449632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191327264458147414166) (lf 1022418279878557708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 1153040262198132762) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3227941) (lf 1153035866433257532) (lf 1237127)) (node (lf 1450153) (lf 113258758094926) (lf 1450153) (lf 1450153)) (node (lf 8412670170696942895236) (lf 9371756733043346669614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859747) (lf 999895880944042032) (lf 1859747) (lf 1859747))) (node (node (lf 113811198713999) (lf 3277145) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524477583) (lf 10603937822) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1135019264605519926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 7969930265536739541004) (lf 7584194661) (lf 7584194661))) (node (node (lf 87421443301523) (lf 1105974) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 12482986042) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 1144027563506270286) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 1153035863748902932) (lf 974931) (lf 974931))) (node (node (lf 999903581552459926) (lf 927837189676056622) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916332548268) (lf 9371729702649489375262) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564368585) (lf 140754333843470) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 6936768496512700645414) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1187973) (lf 3522863) (lf 1153043563685855302) (lf 1187973)) (node (lf 12550758563) (lf 117656804606038) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 8855392014166615818286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781927) (lf 140752723607612) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 125355869110316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 1135039055815114806) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 8191048001141289992206) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 1106016) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 139651667968076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307530389) (lf 1026938369496268886) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 8191147084731138834454) (lf 8389566565) (lf 8389566565))) (node (node (lf 55528894308389) (lf 927840488345157684) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148527) (lf 963857187716382750) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389304397) (lf 1022407285433204758) (lf 8389304397) (lf 8389304397)) (node (lf 141304291885296) (lf 8191183127821809025072) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 8191327243009885143088) (lf 1204357)) (node (lf 30239724199971) (lf 126452763508790) (lf 30239724199971) (lf 30239724199971)) (node (lf 516145) (lf 837764095133827116) (lf 516145) (lf 516145)) (node (lf 69825364418591) (lf 1022418281489170468) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 138547525812320) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 9372026949020989390894) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 1130525566220091472) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9298185936127558189114) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 1153030365788028942) (lf 16040911055) (lf 16040911055))) (node (node (lf 837756402512576650) (lf 86870479077406) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 131955757547606) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610110881943) (lf 1144039658134208608) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001657) (lf 7231916395095520575514) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 172037) (lf 3326231) (lf 1153035866164822072) (lf 172037)) (node (lf 3825541159) (lf 1144016568860000314) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 1135001672419590188) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338137) (lf 1022425978204897318) (lf 6510338137) (lf 6510338137))) (node (node (lf 918828891447050372) (lf 3539279) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994343) (lf 1135039056419192944) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1135006070466150452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 6789149493632830849036) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 3506559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 14362001462) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1135019264605683788) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177905) (lf 7010591491709087449108) (lf 16175177905) (lf 16175177905))) (node (node (lf 87421577519247) (lf 94566926254124) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107771) (lf 139653278580836) (lf 8389107771) (lf 8389107771)) (node (lf 9076798001593970114710) (lf 1022398488803180558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 7010555471708161441828) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204817) (lf 3227943) (lf 7674728344649111994430) (lf 204817)) (node (lf 3959791659) (lf 1080977169192976462) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 1144009971319881774) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076771388835266596) (lf 140754334122032) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113811198828687) (lf 3440987) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 138549069316126) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1080980466318344246) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 5534689832924518449166) (lf 8389501029) (lf 8389501029))) (node (node (lf 711652314142883974) (lf 13691314252) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 828761849185206420) (lf 131953878499386) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134467) (lf 1026937269984641108) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 7010456384819777716246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 794655) (lf 95666437832750) (lf 794655) (lf 794655)) (node (lf 138551150149804) (lf 954849988058726430) (lf 138551150149804) (lf 138551150149804)) (node (lf 6107586587) (lf 1022408384810631188) (lf 6107586587) (lf 6107586587)) (node (lf 141304358756543) (lf 7010591501604692099110) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253521) (lf 3522869) (lf 1153043564893814872) (lf 1253521)) (node (lf 33538124898317) (lf 1080981567239487574) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416071) (lf 963865984212058158) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022435875420307518) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3457383) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 139649520484396) (lf 7583703087) (lf 7583703087)) (node (lf 122609573945487) (lf 918836585008037946) (lf 122609573945487) (lf 122609573945487)) (node (lf 9298240007367613317292) (lf 6494001589552452780046) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416393367) (lf 16107217008) (lf 12416393367) (lf 12416393367)) (node (lf 3825655833) (lf 13825212494) (lf 3825655833) (lf 3825655833)) (node (lf 118761551708308) (lf 1080981565830070358) (lf 118761551708308) (lf 118761551708308)) (node (lf 7852564533) (lf 7969822184643240591382) (lf 7852564533) (lf 7852564533))) (node (node (lf 88255274414891845003001860) (lf 1026919680013271092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705583) (lf 1144001175227154462) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034775) (lf 1022431474689376278) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 7305757426680649449520) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 7674701315354766327856) (lf 548869)) (node (lf 125906229436579) (lf 1144013270325116980) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 783720899202629676) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701911) (lf 1022408385213284378) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1646761) (lf 3178809) (lf 1646761) (lf 1646761)) (node (lf 59926403915789) (lf 125353386082394) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 1035923578652672046) (lf 13490512069) (lf 13490512069)) (node (lf 1892553) (lf 1022425980218163268) (lf 1892553) (lf 1892553))) (node (node (lf 14026940557) (lf 3457387) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526737) (lf 113261375242286) (lf 97318524526737) (lf 97318524526737)) (node (lf 131406606491847) (lf 8855392020763685584954) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584210991) (lf 7010555459613533536270) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 139651802185806) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775721031) (lf 9298239994716249522262) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 1153024868766679062) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3178773) (lf 8191201146618365050936) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 139647037456438) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1441185969646010416) (lf 927836087278747692) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140202699514015) (lf 936838889090973732) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1035953267547095140) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 837768493180338228) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 140754334449752) (lf 909387) (lf 909387))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 12080332852) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434513) (lf 9372080998813587701818) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 6789077440436839301140) (lf 1974385) (lf 1974385))) (node (node (lf 6375596059) (lf 1144001175831429150) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 15435874394) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631447) (lf 1144052852273938528) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105529) (lf 1153022670011826202) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1351813) (lf 3178785) (lf 7969849227131725791292) (lf 1351813)) (node (lf 11879653543) (lf 1026932874152804428) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943860034904068) (lf 9298185928430976794668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510288977) (lf 1022420481317765168) (lf 6510288977) (lf 6510288977))) (node (node (lf 81604190059559036492267526) (lf 3342673) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 9298194940028278063156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859787) (lf 1153018271025725452) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 11543830572) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 16107044918) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080978823360086160) (lf 9298122896727891165262) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419117745) (lf 7969840197942238478356) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 122608365592731) (lf 1135001673023848492) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389107765) (lf 139654083887216) (lf 8389107765) (lf 8389107765)) (node (lf 12691760790363645214744) (lf 1022418280012775438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153060609606910140) (lf 7010609514903689986084) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598057) (lf 3440941) (lf 1153035866567475262) (lf 598057)) (node (lf 11745468587) (lf 116557158809684) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 8855355985369596788782) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1022431476971077688) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3244381) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534031) (lf 138546787336246) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315497005) (lf 6936651389728249266190) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 117661435084876) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933397) (lf 1144030862041153620) (lf 5704933397) (lf 5704933397)) (node (lf 2056419) (lf 7674593214670058078230) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 1135002772535476270) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 8412553054010376405022) (lf 8523341883) (lf 8523341883)) (node (lf 8389402715) (lf 1022424877485293588) (lf 8389402715) (lf 8389402715)) (node (lf 9445881521099733975230) (lf 1153025969352065062) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 7674728336952530599984) (lf 155659)) (node (lf 8412490009117514285188) (lf 116557158711350) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796044462) (lf 810742497369554988) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909938767) (lf 1022421579353014298) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5033271307) (lf 3391803) (lf 5033271307) (lf 5033271307)) (node (lf 97318390292645) (lf 138547525812314) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 1035923578652721198) (lf 14027399365) (lf 14027399365)) (node (lf 16175112361) (lf 140752723673156) (lf 16175112361) (lf 16175112361))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 11677728814) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 102261024571450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 7010591488410552565774) (lf 8523735119) (lf 8523735119))) (node (node (lf 102815008776339) (lf 837756401035460638) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038939215151174) (lf 138546787385434) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023655) (lf 8191246163922941165590) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3293461) (lf 1153025970560024632) (lf 1597579)) (node (lf 8486285992611741450374) (lf 102263507599418) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 954857685445673004) (lf 13624713411) (lf 13624713411)) (node (lf 139652943691934) (lf 140754334023716) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 9887797121270329483268) (lf 3211591) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 1144039658604183652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 7600977391653600460852) (lf 13893197963) (lf 13893197963)) (node (lf 1007659) (lf 8191020978444014092300) (lf 1007659) (lf 1007659))) (node (node (lf 10182981044251920580612) (lf 3473789) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824099) (lf 131953475846196) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 963882476483821644) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 6789140490831622602772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228112399) (lf 94566925910060) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029082) (lf 15301640288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068439) (lf 9298240003512342544486) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056315) (lf 1153025968546758682) (lf 2056315) (lf 2056315)))) (node (node (node (lf 319495) (lf 3326241) (lf 1153030368875036732) (lf 319495)) (node (lf 12416524453) (lf 963883578881130574) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 9372026947921477763116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 1022425978875985968) (lf 1876195) (lf 1876195))) (node (node (lf 113809185431691) (lf 3178841) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155307) (lf 112160789856286) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886822541) (lf 102261024309302) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 1153024868095590412) (lf 1663147) (lf 1663147))) (node (node (lf 84023517438318590189256710) (lf 12080021511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 113262180548666) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 1144027563506221134) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 1153025968144105492) (lf 958547) (lf 958547))) (node (node (lf 122608365592719) (lf 95666437537838) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 7822194193255813709854) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384981) (lf 1022431474152505358) (lf 14564384981) (lf 14564384981)) (node (lf 14093884496544902529118) (lf 1153025969217847332) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253511) (lf 3408175) (lf 1153030369411907652) (lf 1253511)) (node (lf 11745452195) (lf 1135023663256404052) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 9298086850338686091310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 1022421581634715708) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473615) (lf 3375461) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 117659287601196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 1080989262411497526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 6493947546356924235790) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 786437) (lf 5972893719) (lf 5972893719)) (node (lf 65424633159703) (lf 126457528238156) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 9298239993616737894484) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 7010555464011580047382) (lf 1859763) (lf 1859763))) (node (node (lf 12013887651) (lf 98964972421172) (lf 12013887651) (lf 12013887651)) (node (lf 4228243487) (lf 7822347315643144585246) (lf 4228243487) (lf 4228243487)) (node (lf 6510256205) (lf 140752723279892) (lf 6510256205) (lf 6510256205)) (node (lf 141304359002353) (lf 6936804530807277813808) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548899) (lf 3244301) (lf 7969930285327948841008) (lf 548899)) (node (lf 1368103) (lf 8926265398) (lf 1368103) (lf 1368103)) (node (lf 516157) (lf 1080958476085542956) (lf 516157) (lf 516157)) (node (lf 52232909873183) (lf 1022439171539320858) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 126452763508832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712329) (lf 9371972905825460846638) (lf 1712329) (lf 1712329)) (node (lf 1974441) (lf 140754334302278) (lf 1974441) (lf 1974441))) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 138550143057966) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8781650092566125265038) (lf 1135009369001033786) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 1153024868229808142) (lf 16175194319) (lf 16175194319))) (node (node (lf 102265185853586) (lf 86870344810526) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178115550791936065562) (lf 14362083414) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 1135039055815114842) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 6789149501329412243482) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 8191246182614638837816) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1035930177802911802) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 9298122878036193493036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 1022421580158320678) (lf 6510338129) (lf 6510338129))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1135033558995271782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 9298122882434240004148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 7674584201973245181964) (lf 1941731) (lf 1941731))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286629) (lf 13690830902) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595529) (lf 1135019264605634636) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194289) (lf 7010555462912068419604) (lf 16175194289) (lf 16175194289))) (node (node (lf 34636696870935) (lf 954857687928700972) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 17046683744) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 1022424876948422668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 7674593222366639472676) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3260709) (lf 8191327249606954909756) (lf 1368199)) (node (lf 1515689) (lf 113258623926350) (lf 1515689) (lf 1515689)) (node (lf 8412670172895966150788) (lf 95663954509870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 140749300326448) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3342681) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 10603986974) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 1144026463994478646) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389533805) (lf 1153035863212032012) (lf 8389533805) (lf 8389533805))) (node (node (lf 118207768879251) (lf 12483338298) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 12483035194) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 9371981930616901648462) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 8191327227616722354196) (lf 974899) (lf 974899))) (node (node (lf 999903581552459918) (lf 954858787440328750) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1135011022429913260) (lf 810734797969588254) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564368537) (lf 1022399588717477908) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 7674638259462424887334) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253509) (lf 3391797) (lf 8191327260602071187536) (lf 1253509)) (node (lf 12550758539) (lf 117656670437462) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 9298113871936450363438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 140754334220348) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 3359079) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 122609573945543) (lf 1144052852273938486) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484301) (lf 1153006176531857422) (lf 16980484301) (lf 16980484301))) (node (node (lf 466969) (lf 15301910628) (lf 466969) (lf 466969)) (node (lf 1515577) (lf 116562057658446) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1080981565830021206) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 1153018271696814102) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528894341157) (lf 954862085975212084) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148511) (lf 963857188119035934) (lf 34638576148511) (lf 34638576148511)) (node (lf 1567305452923551820) (lf 1022420479572934678) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3162371) (lf 1153022671488221232) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1153040263674527792) (lf 1335429)) (node (lf 56628540203047) (lf 131950321729590) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094107697) (lf 8412553061706957799468) (lf 4094107697) (lf 4094107697)) (node (lf 69825364353055) (lf 1022420480512458788) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 13624270987) (lf 3522881) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 139646433230853) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107537483) (lf 9372080992216517935150) (lf 6107537483) (lf 6107537483)) (node (lf 1007725) (lf 140752723771472) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 9371972912422530613306) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 7969930266636251168782) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 1026907585385365534) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 138552827412566) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415303) (lf 1135033558256894048) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023641) (lf 7674638252865355120666) (lf 2023641) (lf 2023641)))) (node (node (node (lf 303109) (lf 3162395) (lf 8191327247407931654200) (lf 303109)) (node (lf 3288670245) (lf 1144016568994218042) (lf 3288670245) (lf 3288670245)) (node (lf 55531042054213) (lf 1144008871808548908) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 1022435873809694758) (lf 6510338129) (lf 6510338129))) (node (node (lf 918828891648401540) (lf 3178833) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189316623) (lf 1144046255673950320) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448781) (lf 1144013269855109172) (lf 5436448781) (lf 5436448781)) (node (lf 1958115) (lf 6789194529629104635916) (lf 1958115) (lf 1958115))) (node (node (lf 954846693886673028) (lf 3539327) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 737334) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360118984) (lf 9298239989218691383372) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347153) (lf 7231952420594004721684) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014032031895) (lf 1026915281966759980) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064504365) (lf 131956831289446) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777753) (lf 1022399588314824718) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7674638258362913259556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335889) (lf 3260711) (lf 7674737351848366751806) (lf 335889)) (node (lf 3959808043) (lf 1135020364721520718) (lf 3959808043) (lf 3959808043)) (node (lf 56630687899719) (lf 9297996778346138517550) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 1022420481854636088) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 3473755) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 139648580960286) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139655) (lf 1144030862041055286) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315693645) (lf 8191020979543525720078) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 13825515598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846776247694688404) (lf 138550948364346) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 1080980466318393428) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 8191048005539336503318) (lf 2056439) (lf 2056439))) (node (node (lf 794649) (lf 95666437881902) (lf 794649) (lf 794649)) (node (lf 1564735) (lf 1144001175226859550) (lf 1564735) (lf 1564735)) (node (lf 6107521051) (lf 1022413882368851988) (lf 6107521051) (lf 6107521051)) (node (lf 140204310257855) (lf 7674674288259443916838) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1384593) (lf 3408183) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 1135024762902249558) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 8855401021365870575662) (lf 5973286983) (lf 5973286983)) (node (lf 16175128805) (lf 1130522266477199422) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731956877) (lf 3506535) (lf 9731956877) (lf 9731956877)) (node (lf 7583703085) (lf 98967723868206) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 8855355991966666555450) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 6789149494732342476814) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 16107233392) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 125358150811726) (lf 3825639465) (lf 3825639465)) (node (lf 972894631594852500) (lf 1135024762163822678) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852433461) (lf 8191183113528157863958) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274414894044026257412) (lf 1035926879268028468) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705567) (lf 1144001175227203614) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034767) (lf 1022435872735952918) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 7674692308155511570480) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 7969849220534656024624) (lf 90119)) (node (lf 99517413531813) (lf 102263507337270) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866527) (lf 783720899605282860) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001951) (lf 1022413882771505178) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7379454317793767374980) (lf 3277113) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 126452763508826) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 1080959575597465646) (lf 14027399367) (lf 14027399367)) (node (lf 1892521) (lf 1022431477776384068) (lf 1892521) (lf 1892521))) (node (node (lf 14027202705) (lf 3285391) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 116559910174766) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609439662223) (lf 963872580879171642) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 7674638246268285353998) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738740763) (lf 17046683655) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 117661971955796) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 9372081014206750490710) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 7674701301061115166742) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3195157) (lf 1153024871048380472) (lf 1597575)) (node (lf 127004935774371) (lf 918836587491065914) (lf 127004935774371) (lf 127004935774371)) (node (lf 1597507) (lf 927836087681400876) (lf 1597507) (lf 1597507)) (node (lf 139652943757518) (lf 1022431475628900388) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 1080989263820882020) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980291) (lf 8412553066105004310580) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 140752723886174) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 12080382004) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 927853679867445324) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171728) (lf 8191029990041315360788) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2080563215) (lf 783720902088310828) (lf 2080563215) (lf 2080563215)) (node (lf 105015911276699) (lf 16107044954) (lf 105015911276699) (lf 105015911276699)) (node (lf 118211661586583) (lf 8855473108646722584676) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248755897) (lf 7010609509406131847194) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1613957) (lf 3211553) (lf 1153025970828460092) (lf 1613957)) (node (lf 12416524455) (lf 1080976069681348684) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289283) (lf 8855473077860397006892) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1130506872374657072) (lf 1859683) (lf 1859683))) (node (node (lf 81605370651179753903570950) (lf 3424599) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 98966650126366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 9298239976024551850036) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 8191183108030599725068) (lf 1859755) (lf 1859755))) (node (node (lf 30238650327059) (lf 11678031918) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 16912449590) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080978823225868432) (lf 9371909873022863589454) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107209818288) (lf 1153024868632461332) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014031999119) (lf 1144008872278605868) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438467608) (lf 1022420479036063758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140754468946108) (lf 1153024869706203172) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 8191327250706466537534) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 116557293027412) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 9371864819434403758126) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219142) (lf 1022435875017654328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187857) (lf 3342685) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 112161729380396) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104501263) (lf 131948912312374) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 7010438366023221690382) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 14362402902) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 13690945612) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 8855464092651374805076) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 1153012774138593302) (lf 2056403) (lf 2056403))) (node (node (lf 11476967587) (lf 1135002772669693998) (lf 11476967587) (lf 11476967587)) (node (lf 4228309039) (lf 9297996769550045495326) (lf 4228309039) (lf 4228309039)) (node (lf 6107603021) (lf 1022425976996937748) (lf 6107603021) (lf 6107603021)) (node (lf 9445881521099197104318) (lf 1153030367398641702) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 286731) (lf 3326217) (lf 1153029268558086192) (lf 286731)) (node (lf 8412526037914533249156) (lf 117656670355510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796044446) (lf 8855247897879028072492) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451415) (lf 1022424877887946778) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1812062219) (lf 3440955) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 139646903238746) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 1080959575597514798) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 140754334285892) (lf 1876169) (lf 1876169))) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 125356003328046) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191291231262545068174) (lf 1080966172667232314) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 8191183109130111352846) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008776331) (lf 918821194328277022) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665770) (lf 138552693194836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 139646433230938) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023639) (lf 8191291199919214952470) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 3326229) (lf 7674728341350577111096) (lf 1335443)) (node (lf 1035920284480454790) (lf 102263507648570) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14161584323) (lf 9298113870836938735660) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915261587614) (lf 1022413883576811558) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 112709673787531) (lf 3260743) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 1144039658738401380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 927853687049044106) (lf 918833286473154612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 6493929530858903093260) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 138550545711156) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 112156629221452) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792661942320) (lf 7010501419716539875348) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6375596047) (lf 837764097616855084) (lf 6375596047) (lf 6375596047)) (node (lf 9224227824150619963546) (lf 15435874400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804116066455) (lf 9372081023002843512934) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 1153035864151556122) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3178789) (lf 7969930291925018607676) (lf 581639)) (node (lf 1384613) (lf 963883579015348302) (lf 1384613) (lf 1384613)) (node (lf 7822338331541218279556) (lf 9372080991117006307372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 1022431476434206768) (lf 1892579) (lf 1892579))) (node (node (lf 96217938927759) (lf 3211609) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 113260301500446) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1135009369000722486) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224444023323630321834) (lf 1153025967607234572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546404981246148614) (lf 12080701492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 116560715481146) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 1080977167783559246) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7674728321559367811092) (lf 958515) (lf 958515))) (node (node (lf 855771350710796430) (lf 837765197128482862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 9297933719155262193694) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564384969) (lf 1022435872199081998) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 7674728330355460833316) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384583) (lf 3440943) (lf 1153035866970128452) (lf 1384583)) (node (lf 12550791339) (lf 1135023663390621780) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 954858784554647598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1022424880169648188) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957263) (lf 3391845) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 11543461932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1135033558256894006) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 6789095451536813932558) (lf 16980484325) (lf 16980484325))) (node (node (lf 204821) (lf 1089632) (lf 204821) (lf 204821)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704818709) (lf 9372081013107238862932) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 7231916392896497319958) (lf 1728691) (lf 1728691))) (node (node (lf 8338730055520019054755) (lf 837768495663366196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 927828391100006430) (lf 8523341871) (lf 8523341871)) (node (lf 8389402709) (lf 140754333892628) (lf 8389402709) (lf 8389402709)) (node (lf 17249067249) (lf 7010591507102250238000) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 8191291214212866113584) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 9060483126) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228325425) (lf 1135001672419295276) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451359) (lf 140752723329050) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 131950321729632) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777865) (lf 9298194936729743179822) (lf 1777865) (lf 1777865)) (node (lf 1080990369708572840) (lf 1022435876628267088) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 139649654702126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781650092016033906830) (lf 1144016568389992506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 8191210130727875624974) (lf 16175194287) (lf 16175194287))) (node (node (lf 102265185853578) (lf 86870479028254) (lf 102265185853578) (lf 102265185853578)) (node (lf 94905178124557991190806554) (lf 125358687682646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881991) (lf 1144052852273938522) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105591) (lf 6936768489915630878746) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3277079) (lf 1153030368606601272) (lf 1089541)) (node (lf 2751782949) (lf 1080966174076698682) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 94564443177004) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1130507971215212582) (lf 794719) (lf 794719))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 1144040758115811430) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996941) (lf 1080962874132348980) (lf 5167996941) (lf 5167996941)) (node (lf 2056429) (lf 8191093036038052151308) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 13825065014) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595473) (lf 1144026463994593356) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 7674638249566820237332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 52228882915351) (lf 963864887183458348) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124085) (lf 131956697071716) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 140752723214348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 6789194542823244169252) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3309861) (lf 1153040264479834172) (lf 1630343)) (node (lf 1400875) (lf 113258758144078) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167501956) (lf 1080959575597170734) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604257418382426180) (lf 140752723509296) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 113810124955787) (lf 3359067) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155279) (lf 126454441230366) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1080977167783411766) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194637) (lf 8191327223218675843084) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (node (lf 846777897163571364) (lf 125356808634426) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916739) (lf 9372081009808703979598) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 6493947550754970746902) (lf 811059) (lf 811059))) (node (node (lf 999903581552427150) (lf 963865986695086126) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 138551150198964) (lf 9371756724247253647390) (lf 138551150198964) (lf 138551150198964)) (node (lf 977398781112287384) (lf 1022401787740766228) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304358887647) (lf 1153018272770555942) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1384581) (lf 3424565) (lf 1153040265822011472) (lf 1384581)) (node (lf 6862972516324592599178) (lf 117656804655190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 9371900848231422787630) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1022424880303865918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 401425) (lf 3408231) (lf 401425) (lf 401425)) (node (lf 3288719405) (lf 131952938975276) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 7674584203072756809742) (lf 16980484269) (lf 16980484269))) (node (node (lf 729113) (lf 15436128358) (lf 729113) (lf 729113)) (node (lf 3825655861) (lf 117661569302606) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 1135024762163773526) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 7305739397988488773654) (lf 8389566517) (lf 8389566517))) (node (node (lf 88253503491431971867082756) (lf 98964972716084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 9371909846634584522782) (lf 69823216705591) (lf 69823216705591)) (node (lf 1567320846488993868) (lf 1022424877619511318) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 3195139) (lf 7010609521500759752752) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1153043562209460272) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 138547391594550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 499769) (lf 9297996777246626889772) (lf 499769) (lf 499769)) (node (lf 140202699579599) (lf 1130506871569350692) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476885643) (lf 3547567) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 139646903238752) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214723) (lf 1080962874132054068) (lf 5302214723) (lf 5302214723)) (node (lf 893003) (lf 140754334384208) (lf 893003) (lf 893003))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 113261777895476) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 9298194943326812946490) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 1153035863346249742) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080595991) (lf 1035914784640122910) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648939) (lf 139652339056726) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441649815) (lf 1144040757645852768) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023609) (lf 8191147086930162090010) (lf 2023609) (lf 2023609)))) (node (node (node (lf 565253) (lf 3195163) (lf 1153043562746331192) (lf 565253)) (node (lf 3825541157) (lf 954875280114745420) (lf 3825541157) (lf 3825541157)) (node (lf 55531042086981) (lf 1080958476085887020) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 140752723427366) (lf 6510288977) (lf 6510288977))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1144052852743716988) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167947789) (lf 8855464075059188760628) (lf 5167947789) (lf 5167947789)) (node (lf 2056431) (lf 6936768482219049484300) (lf 2056431) (lf 2056431))) (node (node (lf 7822230218758660702340) (lf 10604290078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 786486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 941365585509941392) (lf 963883575995449422) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248952529) (lf 7969822183543728963604) (lf 17248952529) (lf 17248952529))) (node (node (lf 122606218076311) (lf 1035922481221517356) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 138553901154406) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287348821) (lf 1022401787338113038) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 1153018272636338212) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3309863) (lf 1153030369009254462) (lf 598033)) (node (lf 3154468875) (lf 1135020364855738446) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 9371783754641110941742) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676901) (lf 1022421581366280248) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 3490139) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 95669054717996) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784583) (lf 1080981565829988406) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 5682272792713718054926) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 13825531982) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163456660) (lf 139650460008506) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 963886882651390098) (lf 1135023662652145748) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023651) (lf 1153006177068728342) (lf 2023651) (lf 2023651))) (node (node (lf 794641) (lf 1026916381478387758) (lf 794641) (lf 794641)) (node (lf 4228341815) (lf 7527109338470707314718) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825607806998102042) (lf 1022418280415428628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 1153022670817132582) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1646737) (lf 3424567) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 8926265434) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 9298122879135705120814) (lf 5436416069) (lf 5436416069)) (node (lf 1892581) (lf 1130525565012131902) (lf 1892581) (lf 1892581))) (node (node (lf 11879456911) (lf 3539303) (lf 11879456911) (lf 11879456911)) (node (lf 7583703081) (lf 11677384750) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 927843784262795322) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 6936723447322287325198) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 126457662455886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 117112082825364) (lf 1144031961552781398) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800679) (lf 1153022669743390742) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414894044227608580) (lf 1035926879402246196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216672815) (lf 9371972897029367824414) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 1130525562327777302) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 7969840213335401267248) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 8191210149419573297200) (lf 155655)) (node (lf 125906229502117) (lf 112159112134710) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551768223) (lf 9297942734051098345516) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701903) (lf 1022418280818081818) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1006739467) (lf 3309881) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 131950321729626) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 1135002771931217966) (lf 14564270279) (lf 14564270279)) (node (lf 1974501) (lf 1022435875822960708) (lf 1974501) (lf 1974501))) (node (node (lf 936845489248256140) (lf 3375473) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030849705) (lf 117659421818926) (lf 132503030849705) (lf 132503030849705)) (node (lf 131405532684431) (lf 963872581281824826) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 8191147080333092323342) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404224882845061103626) (lf 17046757502) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33539064487963) (lf 14227816532) (lf 33539064487963) (lf 33539064487963)) (node (lf 48934106488855) (lf 125351037239386) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 8191210135125922136086) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3227925) (lf 7674701319752812838968) (lf 1204363)) (node (lf 127005338427555) (lf 954865384510095418) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 9298086849239174463532) (lf 4765294659) (lf 4765294659)) (node (lf 122609909481630) (lf 936838890701586468) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 1135032459349426276) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9297996781644673400884) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 140754334498910) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 954875277631717452) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171696) (lf 6051225691885624573972) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 4228112407) (lf 783720902222528556) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 16912449626) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068487) (lf 9298194966416557129828) (lf 135804653068487) (lf 135804653068487)) (node (lf 1777849) (lf 1153024869035114522) (lf 1777849) (lf 1777849)))) (node (node (node (lf 122887) (lf 3244321) (lf 7969876248729490063420) (lf 122887)) (node (lf 1384615) (lf 1135019265209892940) (lf 1384615) (lf 1384615)) (node (lf 125908377182403) (lf 9298194935630231552044) (lf 125908377182403) (lf 125908377182403)) (node (lf 827491) (lf 1022421580829409328) (lf 827491) (lf 827491))) (node (node (lf 87420906365067) (lf 3473751) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122137102) (lf 10603642910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 1153022669072302092) (lf 2056395) (lf 2056395))) (node (node (lf 47832447049751) (lf 11678048302) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995749) (lf 17046683702) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 113256140849230) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7674701299961603538964) (lf 974965) (lf 974965))) (node (node (lf 122606218043535) (lf 1144008872412823596) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 6420241643651337650206) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691792317210304249880) (lf 1022424877082640398) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139105000063164) (lf 7674701308757696561188) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1106053) (lf 3522861) (lf 1153040264614051902) (lf 1106053)) (node (lf 12550774955) (lf 1026937272199315540) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 927837186790375470) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400242012121219110) (lf 140752723574840) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1140973581) (lf 3318163) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 113261241024556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 138546787385398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 8191029986742780477454) (lf 16980517101) (lf 16980517101))) (node (node (lf 204823) (lf 1089626) (lf 204823) (lf 204823)) (node (lf 30239992635415) (lf 13690994764) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385285) (lf 8855473099850629562452) (lf 5973385285) (lf 5973385285)) (node (lf 2056371) (lf 6789194535126662774806) (lf 2056371) (lf 2056371))) (node (node (lf 12013838499) (lf 1144009971790233646) (lf 12013838499) (lf 12013838499)) (node (lf 4228309023) (lf 9371783745845017919518) (lf 4228309023) (lf 4228309023)) (node (lf 8389353557) (lf 1022431474555158548) (lf 8389353557) (lf 8389353557)) (node (lf 9408965512754617893054) (lf 1153035864956862502) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3178765) (lf 8191246178216592326704) (lf 548875)) (node (lf 8412526040113556504708) (lf 8926216246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196232862) (lf 9297969755648862617644) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 52232909938719) (lf 1022431474957811738) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 125353251864672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646789) (lf 1135002771931267118) (lf 1646789) (lf 1646789)) (node (lf 1876137) (lf 1022431477910601798) (lf 1876137) (lf 1876137))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 126455514972206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781587041621250719886) (lf 1135009369000984634) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 1153022669206519822) (lf 7449731119) (lf 7449731119))) (node (node (lf 837756402512576650) (lf 927828393717252126) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 139652204838996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038389123694614) (lf 1080989262411497562) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 1153035863883120662) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3162391) (lf 7969876246530466807864) (lf 1597587)) (node (lf 1035923583082487942) (lf 1026922978548154426) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13624729795) (lf 9371900847131911159852) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915261587614) (lf 1022418281623388198) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 1080990363332509798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 1153006176397639692) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 837768498751226002) (lf 139650057355316) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178595533) (lf 1026932871938129996) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792527724592) (lf 6789194534027151147028) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 6375858207) (lf 918828890909671468) (lf 6375858207) (lf 6375858207)) (node (lf 9224218816401005428890) (lf 16107044960) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002144061571270) (lf 1022413881831981068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 8191327230915257237530) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3195173) (lf 8191291220809935880252) (lf 1171591)) (node (lf 12416589993) (lf 113258623877198) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 9297969756748374245422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1022435874480783408) (lf 1859779) (lf 1859779))) (node (node (lf 113810124972175) (lf 3227993) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155303) (lf 116558836432926) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 1144016568389681206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941613) (lf 1153029266142167052) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279848181766) (lf 1089590) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 117660227125306) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586627) (lf 1135020364117311566) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 1153029266679037972) (lf 974947) (lf 974947))) (node (node (lf 999886538786652302) (lf 918829990421299246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971885) (lf 9371720695450234617886) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564384921) (lf 140752723230734) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902398014) (lf 6789194543922755797030) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1646727) (lf 3457327) (lf 1153035867104346182) (lf 1646727)) (node (lf 11745452171) (lf 117656670388310) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 954858784957300782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1022431477239513148) (lf 16577781959) (lf 16577781959))) (node (node (lf 139277) (lf 3424613) (lf 139277) (lf 139277)) (node (lf 8781505959783715618958) (lf 11543511084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945547) (lf 1144040757645852726) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 7010456380421731205134) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410069) (lf 786439) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 138552156323916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 117654187360342) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035161941164210) (lf 7674638250666331865110) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1351717) (lf 918833288956182580) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 8855392005370522796062) (lf 8523341855) (lf 8523341855)) (node (lf 8389402701) (lf 1022401787874983958) (lf 8389402701) (lf 8389402701)) (node (lf 17249050865) (lf 7674674293757002055728) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1153035865627951152) (lf 1138821)) (node (lf 56628540153895) (lf 125353251864630) (lf 56628540153895) (lf 56628540153895)) (node (lf 516153) (lf 837764094731173932) (lf 516153) (lf 516153)) (node (lf 69825364418639) (lf 140754333941786) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10403045515) (lf 3375425) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 138547391594592) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 1022439175163199568) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 12080037940) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 8855464078357723643962) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1153025967741452302) (lf 17114718439) (lf 17114718439))) (node (node (lf 102264984453258) (lf 86870344859678) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804653084887) (lf 1135032458745249888) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249001689) (lf 7010555466210603302938) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 106501) (lf 3293463) (lf 7969930289725995352120) (lf 106501)) (node (lf 3288670247) (lf 1135009369605242938) (lf 3288670247) (lf 3288670247)) (node (lf 46734412161093) (lf 1080958476085837868) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1022424878693253158) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046280383705464964) (lf 3490127) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1144040758250029158) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 1080962874132398132) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 1153011673955860492) (lf 1941707) (lf 1941707))) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 14227767350) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 1026932871938179148) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 1153018271562596372) (lf 16175177937) (lf 16175177937))) (node (node (lf 52228882882575) (lf 94566926204972) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094124077) (lf 138553766936676) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 140754333827084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 6936768495413189017636) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335879) (lf 3162407) (lf 1153043563014766652) (lf 335879)) (node (lf 3154485291) (lf 1035941172919189582) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1135002771930923054) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426148) (lf 140749300523056) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 113811198697611) (lf 3391835) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458762415) (lf 131951999451166) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027648652) (lf 1135020364117164086) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194605) (lf 1153043559793541132) (lf 7584194605) (lf 7584194605))) (node (node (lf 118208171532435) (lf 13691297868) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163571348) (lf 126456320278586) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14295916691) (lf 116554675732564) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 6789095455934860443670) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 963865986829303854) (lf 253969) (lf 253969)) (node (lf 138551150198956) (lf 837756396002263070) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376087579) (lf 1022407285298987028) (lf 6376087579) (lf 6376087579)) (node (lf 141304358887615) (lf 6936804525309719674918) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646725) (lf 3473717) (lf 1153043564356943952) (lf 1646725)) (node (lf 1417261) (lf 1035945570965700694) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 963865983809404974) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 1130517868430622782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 663569) (lf 3424615) (lf 663569) (lf 663569)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606508239) (lf 918836584605384762) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906480301) (lf 8191093037137563779086) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893333) (lf 15436144742) (lf 10268893333) (lf 10268893333)) (node (lf 3825655849) (lf 13825163342) (lf 3825655849) (lf 3825655849)) (node (lf 118761551708356) (lf 1144031961552732246) (lf 118761551708356) (lf 118761551708356)) (node (lf 7852564565) (lf 7674674279463350894614) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274378863047984037892) (lf 98964972765236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576082975) (lf 86867861782558) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826911) (lf 1022425977131155478) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 7231970450385677025328) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 7010609525898806263864) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 138547525812278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 499761) (lf 9371783753541599313964) (lf 499761) (lf 499761)) (node (lf 122609976598687) (lf 1022421580024102948) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 13624369291) (lf 3178821) (lf 13624369291) (lf 13624369291)) (node (lf 130304812916909) (lf 139646433230855) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107553867) (lf 1135006070465806388) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 116560312827956) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 9298239979323086733370) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 1153043559927758862) (lf 17114718383) (lf 17114718383))) (node (node (lf 2080595983) (lf 1080950780913909790) (lf 2080595983) (lf 2080595983)) (node (lf 103916399648923) (lf 786522) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415255) (lf 1135039055815114848) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 1153018271965249562) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1155205) (lf 3244315) (lf 7305766440476973973564) (lf 1155205)) (node (lf 3825606697) (lf 112159112249420) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 1135001672419639340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794713) (lf 140754334040102) (lf 794713) (lf 794713))) (node (node (lf 43432789811215) (lf 3244369) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743823) (lf 1144052852877934716) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082885) (lf 9298185932829023305780) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 7231916387398939181068) (lf 1958091) (lf 1958091))) (node (node (lf 954862087049461892) (lf 10604306462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568025196665124454420) (lf 15301640246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855378520966094717072) (lf 963883576398102606) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17248952497) (lf 1153022669609173012) (lf 17248952497) (lf 17248952497))) (node (node (lf 105014032031887) (lf 1080958476085460997) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 139653412798566) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287348809) (lf 1022407284896333838) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224653501) (lf 7010591500505180471332) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 335897) (lf 3375405) (lf 7969930293024530235454) (lf 335897)) (node (lf 3959775267) (lf 116557158760532) (lf 3959775267) (lf 3959775267)) (node (lf 98530627489893313900199942) (lf 7600977388355065577518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1022424879901212728) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 98967589650476) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 1144031961552699446) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 6493929531958414721038) (lf 8389501005) (lf 8389501005))) (node (node (lf 963857191877664902) (lf 14228168788) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772796951) (lf 113263388508236) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 1026937269984690260) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6493992586751244533782) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471254298640) (lf 1035923580733145134) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 4228341807) (lf 7822257243650597011486) (lf 4228341807) (lf 4228341807)) (node (lf 6510305365) (lf 1022420479438716948) (lf 6510305365) (lf 6510305365)) (node (lf 9445881521099734106334) (lf 1153024869840420902) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1384601) (lf 3473719) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 9060483162) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 9371909855430677545006) (lf 5973286981) (lf 5973286981)) (node (lf 1974503) (lf 140752723623998) (lf 1974503) (lf 1974503))) (node (node (lf 14026940559) (lf 3359083) (lf 14026940559) (lf 14026940559)) (node (lf 7583703057) (lf 102266258800686) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 8855364999165921312826) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 1153012773601722382) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877013) (lf 16912539772) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 131955220676686) (lf 12416622761) (lf 12416622761)) (node (lf 118761551593620) (lf 8855464093750886432854) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523800663) (lf 7010609507207108591638) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499043) (lf 1080962875541815348) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672799) (lf 7527055302971760164908) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034719) (lf 140754333909014) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 8191201142220318539824) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32946afc41d1cd132963438381194a34641da8cbe994b0e0434383c3077232926a0d1bf1d4d34be3438bb71a8234bc5d58d598c823a7269bc04f0a1d34be34886931a5e178c69b8a909a5f2a0c6c385390bde34ba6a0cd910eb6473c33f86910f521a1c5db807300d6173c0bd817f0ba637fc6f691e11a8214bc22a8e8d0ada357c2f18d589a831edc31284711d4e3a4c6a085891ae1478674e86411b0e179c6af4d918d0e2edc3db8d910bc636628efc309081547762e591db8c4a3a9a541ca83150202126a0c60d0c223502548ca8f152202128ebc21b0f6e1ee420591d6a3b3213c40251d7845e38d269bc5391a6e17a46c351cf8f4e1a1c8e78bb6a3ab43f42bc51cf9d46473c31f85e71b0d474e23d91d18b8e2026032880911a1473e75187650f7218fc6af8579069e0f528e6c48102ea190c2e3852d2397233c48d88bea3930c3404251c78d921af48758085238b013c178485192362142556caab155a02128e1c0ff0109420e8418422a38324dc8d39194832b06040424193832a009c0c951bf8a5e18928dec6111a8546ee182871505d946d61c891b50bb946e621884290aed46de196832b229545463db871f22a146d6449889d11bd46ce3db878f0e2e1f828d8c7b307ea459a12fc25904be07d23e8c7b10bfa0f8c3e848c5923a23128d7c8e9116d422e37f860d0efe422a8d6c105010946ae44e8892a35321fc8d3c90f11f1446e3d983f52235469617a82c4a34724bc44491a18f5e1f343a9838ca33f42b4491519d8f660f7488d519b820a15140418316a3331b5c89751218c9244828cbc77d0e0a1f2a8cac45d0cc9464e1958577088a00ca8c8c52f0a1d463e25184cca31b123c042483b923e20ea8c5c80900c9462649987ca910f239c44351878a9a1632400c80110bd240e37f87ca8d5f240c35751858e221f7a8c1c71505d146063c887dea2ff1eb43bf87ce8ff31fe4492517d8a361caa8bdc77122f3200449187bca2ef09b43665175889613328aed15d118945ce3b68578a2e31ee413684030e3e0ea43b087e691ab24c446a516f8f5e1f428b6c403062145ae38587d0a1471ee48515169924a249c44c51678f021f3a8b2c11b02c1458e37f87810f9545862de858c8b6f15542ab803286271ee420287e686230c4c03d83108b6316dc3af85b0a2bf1c343d7878107fa1f328aec91d1269456e25584a90065456643891578f5e1df438287cc8cd3192433451558c9a1c6423487930cf1454e2519134a2a3100c3f0514f8c9a1944115508ba1161f2a47fc80111fe1aba480c6af05862404493886aa10f1abc491893111fd237612390868ffb1ff446e514d924e235a8a5c4a7094a00ca2a0c54111ad45260178190a28f0f3437a82aca28b0bec3935143a24e24d28a0c64f0ca200ca89fc77f0c2e1f2a89ec5170a2144ee0c5818d006544e64928927121144de8408906a2471b5c891872710d224c448351358dee43c2899c6ff22631ebc3e6512f85f61caa896c0d904da1004176512b84da0bb288ec64b0de243c2438d117125d1ffe3ff8870a22b1ebc12b911c8ff71ebc3e989350ff621f449987f91116096c18f9115071a106e20d836ca25321b4893c91d11ed449612d82c2a247095c17b82c2a1134224357512188ba19a2463c8f9121e231a88fc101062944761f682f5222b1f4c88a82c2a2370c7c1c647cb8f5e1f2a88cc25b05f20b0a88bc931124521be487886ea22b21bc4878936a22708a438d822ca22301944428809920a2022336c42908d90b4e029866d05a608aa887c0430482078c106510d80a6090c1678228816700fc14e80b2a2172094884c9211089441e08c81170edd441619283a8a2071d843b685aea20316442cb876ea1ff048c2b7855ca1fb01040be8084a1f719cc24490e28ceb193433a86cca1f3078c10550f780aa10bc251846aa1eb1bbc3748694a1e713f4217846aa1e31ee413386cca1df1c64876c4a30d99436e13190daa1c7014c87150eb80a6091404250e9822a04e2873c4090e3e1032872c11502fa04e2871c22d006211ba870c5a70b421dba86fc48509e6150a86ec73d0a89436e38d82eaa1b301542448084a1af19f410650d5807e433a869c7b9081943461a68382a19f04541a88138a19b431c05a90cb8dee0ab2864c39b031d431e01f80b2909f248442750c380a6430a862c24100a6078c11650c3845a006c04250c180a6090c11748a9923e22a285fc101016942f63da86ed0f8542ee2498084a173248c400888912260e343548758a16f1a6434f8759071a42d648b891d111942ce03c85d4a1631c8428a50af8f1a17342d750ad92622222855c7af063e1e041ca90970f9915063fc89328a7714ec03e8540a153119401946598c8e1de436e8658a14f0c941ad50a583a20b540e750a3875a1ae43e350a19066246c40e489b8ffe226a84fc18507294276103909b8c96112c33050998eea1b841e387bca1271ebc84c508f8f5e424c4008923211e222c3fc893321331f3c3e887470d2e1ef2847c38f0e9a423a84bc933212b249c44550938f5e2224497838f0ea61f3a848c31d071919660f98658a11f0e4434f87bca11b1ebc38682570f9a422e35789332113249c4805087865608b2842c2f50e1a0fb421187cd2107225c840c931125d41fe3fe8938a0fb180424c845d09cd41ee03c807f062d) (ReplayFast.packedGroup 6 0x21407e8dd1149a13842ca8ea69a7f3a7426c87b708e23a4c26e91da9a730b3c1154cf398b61712652c10b0b0e17140a58a15919620be48f882e94231edc3dc819b0c5e10346fe81a71cf9275e35e86c7009e015428789d70f4e28445268a14922b249c48a8758949b3a7474984df1ba128563b2805100aa1d6c2da8a4d1d46161c7494a1180a237fa4ebc05113ae37fc50883651cd128460298e3e93af28442f18a1482c728c434986910e823294679816313ae1d6c3d4876523a9058e3ad8ca50f521d0433f86930ca6396475189d7010a43f40b1838102f237b46ff8039021603d40248d391a7e08b488780311c56114411d8e8d08fe15ac412c065100a2484412812a9a7f012472c80f50f6e1b2435e87b905d60ba4206819b03963a9c2c28639184e34f60ef8c4d989a20ca69cc7b70f72102c20c8e8093af3a8c72c87650eb61b2435e8051009e014c02a8dff1ba238fc1758e930b6a0aec2c389d69a3b34740958d33919a34a6490882499e71a44518888b194a1d04081853919e5347623f85c699e7194c72c8ea31b6e34746794d279a5e201268ec7710db2191c3d587650aee10d432a88ef123a24a420f87bc99e711547468567097a18fc6934c338bc630ca652c7a70e8239a42108e58986717a42f38d26984f042c0a54abf957e17e42fd85fd1a892afe55f8d510c1635f255fc60d0c2234fa53dcd470c2e35ba52ecd770c02352a4f2c6030c0e34f2445c67f0d2628c434887b70f561d6c36486bd11161d1452e87a9184e279453d8abf010a173c2e98d4115312afe3ad87a90f6e14d429c91dd153333cc54c8d390bca358254cc5df0bc234a253dc75b0f5230cc3db87b91532021407f8a7b08152a662e78a9894f717dc3ad87a918661d9436486c70d7a0bac55f822d0062329453d846d0b9e16e404281bb0a72172c70b85d719e7362c69985eb1ab9329629a8515010a173c8714abf98661edc8694ab382f6056254cc6350f6e368c6c5860d1af52046884881093cb191c027805315162afc55982eb0e0a1df44f28a1f1532086c2fe8ca50ccd30ce6138e8094bb2974613c7b70f7230cc69183dd19e5306e18e831f193d2aa61b7893510fb247443e4a5d8f4e222c33f86930d22306c554806b02c605e452e8c27045a00a401687b9032e347260dc6bd11161d1429a80ff00d21e9c33f86930d223a043db87650eb61b2435e87b914ba1034175822d006211b46b685af183535b63db87650eb607242da862495531edc36486bd010a43ac0278abf05d62aa26afc779122f247448b875890e7249c4394d1d856e1edc3dc8e8105c210340cd8d1c9aab20746a1c91b119d347672c8ea31ba2385c07a8047011a18fc0ef80c3199b210c659c91f1031316e4678c4d9236211a613c7b70eca1d6c36486bd0f720bac174840d039603642d98c1b9d4e29ee3db8a7b1b2a35543058d8494f729ec8de8d7494bb1edc3dc8c26911719fc3498a310d221edc3ad87b90e82306c3d48c4d14ba01e41c081791866222c1828c2788163a02445c7b91866194c18782111116309a619c3e307d23332445ce8105aa222a613c7b907a6311c68e8c271985222e32387ab0eca1d6c36386bd0f72310c62d888b1865310e3be87050b6a310c2d94ca5a2861f4a62dc77d0e0a14442878c438bee115c3e991430cc930ce3dc83d31a1232cc6198c27876a350a445c77d0e0a29ec3e989371266243c49388f9111646546808c2719ae09641db911a94f7180c30b8d4e94bb1a4c33f875b0f5231343a086470f561d9436386bd18860c248e3808521b20f6c16a8051156616d428787050efa329452e8a7a98871a4c33f875b0f5231343dc90c11552310c68e8c5b199a0fb48eb4c438f6e1ee42058c4295531edc3dc840b1566279450f83ed1551326e8d3888e989b31343db87b91a46326c1ef8dad157e475c6794c4d8f6e2afc3dc8d230ca60c241828085189a0e041db83d3042233246a1c1f31c39306e3a0867f0d2628c432386910f6e1b1c35e85bb1836365455f8dad1b46350c2fb8d5f0b96174c6c28625010a153407e83090a1e326c22b8709118d357e60d8d5e918f1e0c2c588c70cc9357e3db8d951ada177c6d14d438f6e365436386bd1d4e17ec2fc8d551b0a142c28885cf01fa436252ec7d323822972697c921102132962fb8ca50c1a184453d8d43010a03f42884ca58bee2a2c6ba80850c2e03f42888d4898371d0434986910d8e1af43dc8ca51b16343c5458c1b0bee181c3018d491aea14442e780fd010932963a0867f0d2628c432386910f561b1c35e87b9194a344c6cd87050efa34bc2e785d31af63584306854d0eee0f8c3e98935123a245c3ac831f19cd34be54c808501fa34bc2fb86110a22353a697ca99010a0c24647830d187e1df438291150436339a652c7411ab1310e1f18e8098371a4451886531d4e1a4c3d387410cfe1edc3b387b907c63a046528625183611bc0188c4302fe102c182820b06b20f4c6af4d19883a39ca652c5cf1887477c0424c1b8f6e1b1c35e850b0a1e03f404285cf0c52072c06c8e8107ea0fe462b4a6d8bbe29b2554c21b1c6928c634386910d2634bc5188e73083e3962518cca51a5e1ee45548e73078a0ee460d8a31145e4722554cca51a5e1ee468c8aa7155202141868c43076e39ca6afcd5f1ce5329669787b91ce6)) (q (ReplayFast.packedGroup 6 0x128c2884e178b9e16c264dc01f00420642549c7130a5e1d12548c7130a6a1d124eac6490e121e144ea4a3984b6266e1fc899a93ab086c333499b8e1a22263d68e349003200444449758b261ea2497d129058524963b886d90f7b1eb43de47cd8f1234fa033c0671ac225f434387cd125e24944ba8a2f137609641f18a172236224c44e893b22ae262e33f8aa292eb25f449280671ac21f34343897513130fa41f18a0492eb24bc3d686d90ee21ef44918931111236b433f892f152626f46b68a32924b25f40338d610f9a1a1c039807100ea01dc0b189250f1234fc203897513360764548497580ce25f46b087cd02c624943c48d3f080e24bc3d686d90ee225b43de8923126222244ba89411ada07644c5497583b22622497c3c5077226b2492c7ad0d0e28e455589c514420ee436c87711c2e35b23e6c9d500ce25f43438041008609b43e689df130624bc192835906e625d44b98d61124a29361f4894e924b1eb43b886d90f7a24944938899007e010c7e58ecd1b5a108c13e88f892eb1a1c1ed89730db21dc46d6867f12e924be4be806713aa277c4c1826d0f9a1eb434389f90ee21b643de8923126224bc4f583e922ae19fc4fd49df8f12454243bc87710cb243c43249d580ce01cc1988075070625f41e18d6107b2010402189639f8a3d1419b902491f319fc4de47cd807e010c1d983c51b6e0acc4d4406792fa1a1c0b189d512c623e43e48067003601d47158229081619fc7f187cd13ba27344ef86d90ee20ee46d647cd8f9a0ee4519821b14091f3638687ad15261e0410d87cd154624bc36c917a91f3258c343867f11f20fa41f689ca91f323e44ee89df13921b643b88db7076636b247cc7ad0082010c47c89fb14320c946db878106b20ecc1e48373210a26f247cc70d0efa455c49b890f11f229346db83b3193529364fc89eb043629326dbc0410086429a64dd157126e243c47c877d0e1a2a4c10d8a4d12e52a4e50b87711b6d258e746867f0d0e326c3c491851a7e1024652862312c627664ec85e313b5258e0338077003a11bc03a801b0452253c4b18a850bc62a4a4b1c21b1fca258c22e895a993728844f38aab156a28e432387090f0a086c1dc825b233a326c3334e8d928a19fc34380410086253c4a4832506b60ecc4ba89730ee21b6432387ad0e121e1410d866722f223ca4eac97d0d0e19fc4ea8073066201d41c1806700ea006c114877507863a344ee89cb13be1b641f48dac9d1b0f0c3ba83ed1b6e0dd47468fdc9b6f285c50c86d91b59361e55a83e506360dd432387090f0a086c1b688810cce227447e49d580ce01d400d82290cfe01cc198838312fa058c6db89d51442102c4f38ab507ca361a4eac789230a34fc2048ca50c46019c03b801d08de01cc19880750706006c1148e931396277c4ea89d106ea117481a4e93878601cc198807507060f544a783751fae3a3610d89749cfb096c8ce4e3f84b642426dbc06700ea006c114867f00e60cc41c1868700e2006400b81631cfa38fc3c48d3f080a036c0c88db713ba272c6b889a49c7f38fc5554e7d80ce01d400d822900e200fc00b804304ce0acc4c187891a7e10141cd80db128a36de4a7897506ea086c7c98db71df539a614686cc9c7f01c403a830f0086279c4e282f503e63ef271ac7bd222e468a45ac90f116938ae1f683e31399387630687ca9c2f45e44444dfd925a226c2114db7833e24f26d6c7ad22b21ef268ec56b1a39364610982e89ae307cc6b8486383e6218a6c5c32f0edd361e10d83751fb135ee8d48d5c9ae31b74323877907820c6c1ba8657067623c6478890f10ed35b612c83b72339358601f8043060a098c15748638ef2191c36e82f504ae0f0432b828511de24744314a1185ea28426aec31b06ea0db26acc6c10e893546437888e9a9742d43ac4869926221a26a0c2cd05aa0ec2693c0651a4e02aa69fc7110fc132963109184952f42b444b4a4d8c8e199a508c257058523de47b891d1165222e54b81d91341058e0b1803f008a1b1c26a8a1111162a242f08a969483172c2d7488b808201143b285f10afa222a518c90f11e1284652389d7947e233e2f18a40911728f4425c5e914bd2066023891f10320312403c7b70f720b5420747ab8e0a1992317c91b100e0192295c8c303be2254425416394221a4434986bd02c61d14518888b13ae19fc3d587670e4614ac3d3862f010a05fc6528e690d7a1d145268305119d346603291d903e932963b886d90c8e0d641ab81ef0766195c3de88ef123a24a2526c7b907a63462467ce690f6e1ee420584171d0118be73481731d3a03dc08080fd061236dc6e88087008e18bc0628819123e210c6ac81de8c5f1edc3dc819b0356103c740452b9d3a1d6c07b87a91d4612040ba86430a5622fc45d891b123e233c40c85c70b8a157c2c0862f08de00bc2148e8d0ad637b40be813a8c5f16043db86c70d7a3a4c02685870b0637fc7538179010a040407e8db71ba2143c043862f03360312508c75b0d221a4c35e81630e8a222c4eb867f0e46136474e80f71a7e1ea4751848102ea190c6a08471149a3a4c07e804d09ba021487e81791bda37fc5088ca49a833a74751848109b21d943ad85810b8a233c48d88bf0a5a350452685b501fa35160bc80849a8312bc236866d00563a3425c90bf1b6d34fe74e8d3f0b9e) (q (ReplayFast.packedGroup 6 0x1bbc228523d87961f1a91dc3b704b20e4291cc7210d9948de13383a8a46b0c943b7523384da1042918c267220948be138922d84e616da915c093218d48a60ff82aca44f11a4285522587de45aa911c78f0e2e1f7a910c6e1078a1ef290fc77b122d4876014832ea43721c43de5219885211aa90bc5530aed48560ce8f88819309bc06482eca4270e5c2065211889e15da907c247045148360be8382a41707a41145209a20e481e1a28138a40b10fc4538064a4072454499520184da0bc28ffc09701b547f61e58408a3f7046c8fcc17902b147de1298694a3eb41ec8f9c24f07052016402885d043947c60be8138a3df09b41d451ed812e038a8f5d107027147a681e901ca1ff1b6c87f51e7840e0d528f2cf890b0e419a8f1c857087d45d63779174a3c3025c06e51df8e3e47763c487dea3b71c7c3f249218a3224828e6c6f30f8546ee38e9164a36b1bcc3e051958dda1f028c9c1a71dd145e61288694a2cf046c0ac512399b233962f68ce4a1ff10f432a50d78dea0c42868c789219f1c743ef48b3916623142c550cd81fa0382286c6bf0a1942de214846e98871ebc62150ab865a464a84fc1c30321349e01b8d26a1171ecc8da50858f5e422a3fdc3f90ff541fe12590d6a0fb013c8ed4e3f860645e2463c649118d350617b91229a7300fc866469b8d3642da652c7af2109309e07b91cc92eb1e0c8ca49318f66427a493c3f521552486383907c923f192483f491d8ebe25d248dc7b91a8124663d98e3e9227012461347ab8c921eaa487c7b7194924360298d3884bf00ec12f48dd80a62372482c179070523ce3d7916691df164487f48ed82fa433a474c24b21a10e463d983908cab191c32a4129807204a2332c6490cc907ee01d81fa83ef00ec0fb41f9807607e20fac03b03e910fe01e843e888300f422040a9806e02a2052c0370149029e01b80a6815700dc055414d809205320a5c0490295053e024814e829301240a4412d807204b2061c0470185031602380c4843f012c10f42218096088210ec04b043904be01c812e888700f422141fd807607f2111c04b044504ae01c812a88c30134230445f809a117a3e7c7af0f9d199e324866690c3249c43048e7924e23b2405c9311015230649888f2802b241400a48a5920a229242dc90510b5214e4828852902b241440a481f920a207a456c9051181228e48288ac913b246c451485992362162419c91b1065209e48d8826910322744404879913a21e2433c89d10cd232647488c88d5f243c35748e5921e243243ac91d10e9238648e88ee912b225447248a7912a229a469c89511a5230e44a88c2915f2254457485d91ce217242ac8e710a91fd649087f49143248447048579242228241ec92110791fce48f87f2901b247c42b475992321d62405c9130eb101964068064900b202c0324803900a01923fbc80300c900563fb80148feb1fd400a48939126227449d87d2a30b18541fd8185071e1d5c3d783910d5a1d4c35287d311af24cc49388d70bb945ae3d7916a871b1ecc1c643958f660e521c7c7b3071d0e4e3d983928fa71ebc3e945dd8f62177232bc6470cad445e02791169567014455947cd8f6e1f3269fc7b71a7d38d62978e3495271ba454941638f6a058a8c0c263237545ee3db9184a2cb1edc8c042d384860b4a889c053222502ce08080b28cdb0154336514784ce451a896c7212259453e0289164a27f1c2c89f51058f724412879c05521e543e612090f8a1cb010487250fb848e43ea874c04121d143560be90d48453014c114422b80a608aa116c053045908c6029823088df0154237447380aa11ca236c05508d911ae02a846a88e3015423847e38f6e1f8a3f0c7b70fc11f963db87e48fbf1edc3ef47e78f6e1f9a117c053045d082e021820a87631ee41d847c58f6a1f1205cc03f017102d601f80b483db19440f644338c9e10ca09fc041027d04ee020813a8273010409c40df809e037a071c04f01c519e6326867882b701440ad415d80a205720b0c05102c1057e028815e81c3013c07040db809e036a06ec04f01b902de01f80b6817700fc05d413d808204f20acc05102b1050602081408413010c104421180860842106c0430419083e021820e889f0114227444d808a1132229c04508a51146022845088ab011422a43a98f720ea21d5c7b907550eb63dc83ac875f1ee41d750998f5a4262330c64b0cc11f1e3da87c68f871ed43e147c18f6a1f02884c04f22f543063d691089d6f1eb48604d618dd6358213fc053229d09ee13f827b1d6d1fce3f98014a3b7036c04c91d981361b328ebc3651ee547568ea82f905f6301a8eacc9705ea31228e7c46f0c9e10c43b751c98d8a09cc138876f238f15642ad8032a38341443219054a37f1b148df4d1d82e200f468e51bf8d8602848a051bd9fa23fac1b28f68a34740942109000a0ff1c1433348b78f5e1c2c27487d320fe22da8bdc0ff09e2445a8bcc26301fe040c8acc2eb218a0aba88bc09b01b94456027805305d544263d887b31a1d434e36e81f3050943063d887af1b293a9e75380550b61369e32386491b4d42fe24c851909d142d62e987a8a07b108481e50919e2e0aec7f150358f1a1ea27ebc78d0b961ea27c9c5cb0b613a9e3c685b10b6610c42364d498c0e17f46a44e93895603540504e8d82f605e43d44e358e26) (ReplayFast.packedGroup 6 0x4e1c9ca8afb16021bcc9c789330e8e2c242fe87cf0f860f8c1e58afea70f1fbc58886ff270d4e569c789330ef24e46586867d161e2c242fe9196a71f2c049c88b05271e2c229c8d09516021dcc3bd8b1315f61bcc3e3939107960f3c57f939384b22b729c8c74d0f8e0ecc1e58aff07c60e329c7d09524e22c4c37987c7076646d43da85fd0e9a1d1c4a289470fde4e3c5888aff07c61bfc3e7838d126e1a7c12c88e515ba0f3c57d8779161a192c22587950f421984392857f04020a8c28b91072296134a9c7c5fd0e8e1fbc58886ff0f9624dc47285e116024e3637987c727170f3456e91458dae45129c4c3e915f94e1e3e593858bfa2c22916c76d26c648b41d7509d8dee42729c1c44b0dde19841a9857ca7030d4c2bf537f864a429c1aa817d02754df610386f105594dee47389088d1b1bbc26684d502061a3c3468084a6f3239439353778f022bf29bac775077a1ef2938c5e31611482e225857c98db1ee49384c398bc631b2616c8fd11020dc2615c685241619e2614cc2b187230a42f18c2c9873177c2f68c38a6e71a4c0338084985730ac61a85e7187d4dc62a1867f08e14b4608e811f2625054e016802702a64b429b7c33703e94ab6237846b21ee4ab29b6c15d26d7047c08e876ea6d3023c07d90c7016a4bec06d936789461c849a0426b84d6089c38d82e8a6cb15ac934c10b0259135e9348694899f135c35b84ce8a5703dc2958528a6c70cac13883aea67f11dc213812b267e10fa9b0c2e3268122fe07b8847117e077c294819b09b24bea876c451089a1bbc876465b905e20340a4821d03360adc06d44c5891e13c4366865b098a113a2cdc66f0b3611ba9afcd2902554d7635c86cb09a54d6e0168029032d1cde24985450e631cdc39886cc915f0d4409e41f183e21102289c8af107114362868512a6af1c5c3f3534d87da333e1ef83e5199d3b5e31a8ed7269a4074249907726ae4d663219078a69b3b5c041807d0e464d3276bc63503ba0764391878921a2477c3ef86b10d824d642a1853b266e407417c82fb083e108476b53598c8241da9abc7a720794d560828544a6a7040c2a15351a65e151294ec07f25394d3e0a4801104394d368ef8314a697094418a5349891211c29a3c75f0af14d1638f84070fc94d0e35886bf09a54d0637b9278a67f229c416533d810601ec2a14ed780f2040c99e8ed7010e3b1c7658add11d20aba99ec0ff0c6a3c7a76bc103095e030c40d8d2f015618d476b533b8c6a407240cc08d10314ce6883813aa66f04142a1933581060c52999c6d30eea0f0c3de53318dea1f1a997c4c109921b32996c23d007601240b4918aa65705c4085858702994ca63c5876e8adf15bc3b7532789ea037a992c12101220e7c0cb5323904e2072990c65f08a14c7e090876ea63b042c095531b83ce083298cc34b02714c5e1208228905715d409d481780c2017403181f510aa20ac40b81290016029298ac59d02b94c4e3cd876ea62316042ea530f822a04ea986c10d02554c2e27985a908d519ee236867b0a854c2604880b4909b175c97e422184422034426530790aa20aa982c087018a029c981cd2f10354c0609492af02954bfe21485b8a5fb04440c4814b106620fa97dc08f01f603728d0d081215a468297cc7b325ee1abc447893723414bde3a7875525eb44c4979d097071942a68e392d10b5e055c85452f184920832977d15b25594bb6125820aa5d70c6c19dc37506754ba62f48b66a5cf06940b392db02222074419814aa31b01148c64ca78cbe1152607cca7076e303a60ec3c1076a3072972c40b01b2103260ccc19078a344a971d0530c764132970c5b70af54b7e6a589188ea71d4c1c652dd8222052296dc08d01894b661708410a5af1c3412d8888a5ab15a4095480781fa0b54403907ca5a71b843b987bca5a3471c2d952cf8efa455c8a187aaa59b1d843b685b2a597049401952c984b60b1285bc483216d4b1e0f081f4a58b0a6410552c3876a0f0457152c185aa03f418752bf808a00fc26852bd864a48ce1d7923307554aee3dc8325075e1b143b752b982fe050295bc26707594ad619683aea5670bcc17552b182524abe6948830a55b1c6436652ab81220642954c09703214a9e1e583250f861ae41d7529387ce4a4a952c3ab075a1d8436087e0a547205441452a1863a0ed41c7529f96b248ec57a529d80f20c5294dc26d07614a663868c8ca52f048c94ac55d00560642949c1470f0e4a32948c6f5079a1f0a947c11b02b54a361ba831b06dd496e12b925a99ff33fc28c8cfaa51710243f052898dea1f0a943c1f30ef2195a942c3ff11e54a0e3568394a5030ef448c527f8e1a45ba498c3f704b624c293ec263056149ee13182eca4f3098c366527783e60cea93ac71f08061f9a939c20706b549c619291c9220949be1cf876ea2bb45748c3526da3920eba913c719244d49ae3c487e2a4d31e2c33c526782ee0562932c21b0585498e8a189d4a4c319243c28916a4bf09cc1d6525d817a0bb292dc0c10e1e0b12405c80b12454966317881c9fc7086c7f151618a92458292bc6cb0561495624f80c10e1e13a2929c31f071d49460bd815e90f321e43ac524f8946189a926c5530af1492e2228576a49301e42a25247864a0d5a922c39b0325489630d9224854b0a943665243840e49063788660a47f)))) (q (q (ReplayFast.packedGroup 6 0x13c627884fb0d9952d62488544a9671c743f354b1876a0f7c48c54af880e08a293ac61d24e952b61f18259234146ee30e91baa9571e041f48375210644c2a54c3cf2661529e216845295332a6461994a70be22d92a53cc33170d13fe27f85070d990b3616682d90d9952960de928ea947161c0a554a1821a0cdc0944c5b83be316c2e0549f82f616640ad549d82ce04440ce8d3d029134ce0958d330b81445e2809116a937141423550b380fa42caa4cc02901b5525e11a81e103f152562a985cb0af5524e957812a8007228c8c5800308bd52462a1853d291f1ba426a548d83be442c095548b8906141490c50bb820a42eaa44c03d08fe462aa43c08d0185043e37a810f0f8d521615682b3020202d2a41c41d1bb9520604b9140a8bb03a4973540da8ba5032967cb53175a2ecc5c98b7907c611749674bdb97b607645f34bdb87ba07645ed4bd787c60fa40ec8bd6a8cb519470c8e5b06723772a3fc0e91b9551f619a816f025151ee0b2947982160522a3bc8e511b551d619c92c6a8e703ec04780daa8e3010c01f82b2a8d31b143b5864b0ca20ac4156940f28d151be077946d81120292a35d46b1cb6107c720546b883a108472152f18c961944978546986ae0832a33c177022604eaa32d4651bbe0ccc6eb5465866a0cdc70d5463807a00ec7104d1983c23462a30c039007a378aa2fc0fd05aa0c52a2ec01f00d202d2a2dc08f01bd50c62439430a8b3516474a86391d2d5166321863b1d3d515e3a091f6a8ab043468e4a15829628542e05453822a04faa28c8d30b8d50160bb9404902320440ef544f804e02d2700ce071c020cdc6ea544d82ce052aa25c8a5106951262108e48a88f02d40138138a88b1d743b4864d0c9e16d42d984f308d9510e0678510a8831084726543f8c8218fc74a543d8c9619449f9543b849a0abaa1cce8b0ad63a82a1bc1cb286b13e497d54338c9619348fb9179282950c6326864f0b2a11baa17d095071935ee3c283e513aa086c6bd494d92922534042542d928a251c042542b9d42190c74d54278386064a087c6f50f821fbc087540f8082503a087d427021d50a60be8140a84f1bd43e0864b0c9a18fc32087a30f42399474a8421092645e472754259716177c5d254238bbe2ea2a10c48b0206131c2a25413898e15da322c64b0c9a01bc0368694821f0f341e79413282e1fbc3d183b30f422c945a98b3d07c60dd473287af0c8a192c3268bad17562c945d7877d22ae0c743bc86d1126e24d45188875122e195419e810f1a39506e0c08085049e506aa0fc21b1679507610d8e32a837092c1575419820614f253dc7c9157e29eaa0bc6f50f81505673384211ca9504e37a9397176550461298382a81f0454a06c0912281502e325864d010201fc34a54098fd645eaa03c4930e824fee08285429b9f01246e78ee8901320242e04dcf809a012c78c8eff0ce6373a6e8c1e9065d373e0258eff009a3c646e88dcf280e08b401681e90b5a4fec0ae531582f64c52a03c04b048e3bfaa02c1130271500e2148450a803229446845ad8b4a16b43b753ff9e12108478753fd908a34a409453fb810201fc87153f9822605dc0ae53f783c608229fac101218d4fce126820ca7e30cac13883a8a7df483c33c53ed849a198262fc5270a42317a9f5c6f705654fa6080810509a14f9e2a685dca7cb1e2418953e38f0244c29f0c7eb274d4f7e37393dd8fde1f029edc3c312494f66326879327a54f5e40f8840a78b4f1458453d58dce0f2c3e153d38aa61dba9e8c4050f9b1fb43e653c38bba1ff449c913ea717486c3e55377a6ee2c449c58b091616178c3f78b12a7174ddc5888b091616178c58986e70f8125d63248974a6ef2c245859377162a1c8c9c58b030a42178c58987e925222b7418882fb202e46d429d538b96164e2c9e1539d8e3a188c189538ba6ee2c5438e8b0b27161d7c3f4939d0fbd4f3e4729144a79b1fe499953c9a44244e48a253c5a75a2c129c5cb0927164f129dfc2fb1ca94e2e58493c9160e15343d89377162a1c8c9c387b9279a1e249df929115ba0c4417d8e551ca61dbc18c8325122a2bec48483c120020e5c9c586fb0fc14f369bb87e916294f269bb8b15279218849e553c9a6ee2c5458493c9080a4f2e56181d916154f263c887e3278f1fa49e2cb0b2787178c58953c1805a08a29dfc78715f94ef60bc815ea77724ac9c6c8e50e4938763bf8e1ca6ef4ddc58553858ff21ef29bbd3770dfe4e143e59271162624dc472938b271a2c0429386d50e560bec9988adca71b1bfc9c287cb126e2394938938d16254ee637987c6a1df193487753b7a35624ec89853b58fd61f0a9d9c3e922614ec637e9144a75f099c20883a8a75b177c58553ab86220bec80053a9a2621a941c6428585f60a121c5c6a9071624529d3c71122c912d625a828690f34bac18d88788423093410853a5891e11529c3d38716154e8e2aa93a1891e113a9cfc6ff07c64be29ccc45d227e185c49b88b509cd4e1e9c3927116254e1e9c38b1527321ac437986f50dce2c0456e8b110a4e1e243f487df06220bec80b853b273b188c0ec8ac2a7373b5c5885399a70e2c549cbc7e90f81231e22e88c6952f2a5c211539585f6108a9c3d3870bc22c229c8c6ff0daa149c392538f84b20e329c3d38f12664e1c589877127214e1e9c789330e8e) (q (ReplayFast.packedGroup 6 0x2094a46804d008e068c7fc8f011ffe16a4a4d489f817e19ee7b48e431c8a4b42221c0e502da017c0848e431c8a03fc7808047104a15ac21bd2d11ff9088e05f8f69023a047c0178e431c8a11d4a968ff9113e3fdc23f8ffd0b3a4ca423740bf9e62017c0848027003200bc7218e450286059405f8ff90912227c7fb844308fe11f47fe8ffb29ae3ffc45290d903024ab441b885d086e3c0427a846d01be198c33982b71fa246f4111443782ca11fc7fe8019021200bc23e8ffb29ae3ffc24488a521b24ab441a881f1062166c02e8e431c8a10dc75e867b09b252fc7ca90dd82464c7a33dc489005a00bc236866b0cf614f41058293265d10de0438436914b06a423e8ffb00ba059407f81031e023af40438437108a206c41881df018a1804a66443780ba34bc69480a7086e04aa221c0bf1ff23cc40b280490072017c22188a501ca1fdc41787a721b922960b280490072017c0848019005a00bc86c92ad106220d4694918b114a08341988128a55b060486ec4890286042401790dd1ffe1654237949b0ce63c048de9511029143760a181a9299a05242c090fb2379229624480f701d23fec78084f50cf5110e7228e43017e3fe444f8ff71e6200b47fe944b114a08249b2865d0ca615ac2448165009200e402f8027005e390c72290dd0886215c46688032a2a0a4c05a92ad0b02170aa8acebd056203cc07382631ff64c9c78050dd804e12bc05a8ebd09723fec86e9000a6cb15ac0b2804900be04240728824914b512c3298f311c8a390c44f8ff70ad60594024803900be009c198820726ca20a4452918b0886039425780b701de3af2a25ce451c8602fc7fc889f1fee3cc40b280490072017c016820d06620ca49b2882923160d5c00c80e521b200b41c0820ca5c3009c0108019005a4b8244fc02700420064016802f2642197c2db820d06520d5c337c79d0edd02fe798802700420064016802f2a5a19bc7fe80bf1fee07c499040bf8b0e0594024803900be0424013802d084e15aca259365066208343298441113e215c454882f017e200aa25c5870092017c0848027104620a4454882f231602fe22f94a301ca136405f819b2a2919bea96866f005a512c0a1802d0cfa08b43d391bcaa5b11ec23b8ffd2a263fda337cf310cde54ae7fe95258f4e1e848d15513805a197ca25c20d06524cae3d383568cdf0594084802d005e4cac4188d290cde3fdc990865f0abe0834198812c8cdf4cac4188d2902ca512c9b286530662083202fc05f1fd608e47e88233005a390c722866f08c2441a337c05f1fd608e47e88233005a19bc11654e9a1420522a25c56b084e4caca2584408cdf017c7f5823d1f6e00b4119866f0cfa0832337c05f06520d5a02fce431c8a549479887a7024e008400c802d004e017c0f8c5b70af1018e2c385c280bf544c7b4802f0cde3fe40f883310652018c798835b26423fdc02f951680c707c41948233005a390c722811929d21dbc2308fd080bf161c031805f26ca15aca94c82d11a6170a230c78b045907c63378ff92a263da40318233005a00bc7218e450f4e3ff42c381f10ca619f41168fd1046a3edc9908ff7084e5494798856b0882227c454882f08c2085c99555258f3a441aa90d4010b8107c6a898f69046600b40178e431c8a08347db82351fa208b43318671220e3cc4a90842700c6161c23088ab1a52215c0f85517aa2e3ff2337d5131ed2018c02f8233003200b40178e431c8a1e7424487a72a3a441c7fe8fd11e6208d47db93211fee15aca92867d20fe53441989365104620b465988d30cde170aa92cffd2a263da4031805f00b6009c0108019005a00bc7218e4508da11bc26c8581238e16cc2e1876f0a0a232c0908f0119665492a93c7a320015476339822ca7fb4ff40ef466faa263da402d802f1c8639142c085852a3a11ac7ff866f09b2526c3b78f0102465496a5f8f94aa47190c31c8ffb1ffe1214279846a83e3018c02f93650ad607c2a90cff72a3f123c228551d891211baa8dc50501b9545e3d29000aa2708cca8b8feb02f2544c1c155179c863914119802d04723f44a8b822caa331e7c9b555178ce24daaa89ce431c8a544c9b5551581ba3c02a89c113023a1e741ab5511834a067c7b4811b1f29543e263853caa1b12342ea550b8112029aa84c7910c3a52caa83c5d717ed54160b3819d1a7a052aa49c2530109221e4438836a8f30594a499478aa0712340425501810e53fe07380c4a86f03bc0748ebd286e3c02a7ec48708d553ee0e09368a9f34da478054f782165232a7ac11b02b953ce04780fb016953c626c84f51ff2109ca77c58908bd53b697d840128b553ae12690d88fcb1c743f254e9847208d47f583511f6d539e0488d38a9cb00640108084a9c7079c19754e1802e007c04254df86861dbaa6ec47909ba14a2a5cc1bd2971536e215844ea9b3245447a8668a9af1244279859508d553563c6878b08dd534e02684272409437624990dca9a30d0c10654cf827a0d143b754cd83525132a65c34f23e14c360b6930ca993048c0cb4095869e4392049c093012a1b32a5cc5992971531e248817b0b321752a62c4e1035a0312990c48f2641530e16080c2a7ef09049fb54c189be0312a5fc1b125b5209601c8824a97b00e40b88481104952ee0df91fe9057045441554b982f64a3aa5bc0fb218d) (ReplayFast.packedGroup 6 0x5282441c0bf00f6009c07680e71105221e0908f6902363e54046804d109a044c7988039017e01ec02f8109004e22ac45487f50fee109c07680e71fee220e7fd93111d7921360908f6902263cc47218e4502e205bc7fe95191fd504867218e45024205940b4816b1e623faca8a8ffc8cb70df44438148824304847fe865b0f2e400232dc84d1fd602fc0a1807b00be04240138e431c8a091c1268fd1237a3edc88390dd03c23cc47ca833706fa220c417865b029206c4780484daa2e04864268581017e020c01785870b0a3fe47ff949b1e02544412981208cef021c44f4121909a16147ff85871ff200bc05f80830b0211ac2798ffb0902017c02492d121363e5408a8f310072462c41a8121024611bc0a181091c8639140a491bd0cee1dba84dc84d0b0a3ffc2c38ff9005e02fc041858108d613cc7fd848129363c0426c92d10092050c02f810903624b6c40e88330c5e052401d8fb7049609048de48a58dde426a44fc0e7014d217614986cc909b01240a180bf00f6017c084802f02ce21347ca812302420454798803910ba3fec07b859b231620d4489814d034e54447fa8f0129760b8412991bc90bb21347ca81151e6204840918167017e01ec0418109004e00bc44f944d106220bc6978d29108604ac2af88a50ada3fdc226885d095e131c7ff8ebd01de029c0438f0103820372452c167021220c4694812b0abe20bc42188351146227c01c8049017e020c02f802f1c86391426c92e71e0203a4452918b1fee11fc11152e7913e059c27c84f51ffe3fe442e8ff708ee53c242ec0bf010600bc22684c71d7a03bc31a81de909b059c0848183033a513441b883510ba228c9738f012a063feca8e805d286e136427c84f51ffe3fe422f800f109950de0778ebd028602fc03d805f004e390c72280df056e54aca1b8ff5082e3fac122824b1fa23edc1b481e1043954ae01380df01ba074417282df2a474cbc05a54f189f253c47ff551daa063fec024816702120674a26883525ce3c044188d2f017e020c02f802f2a0a54747fb803d231611dc7fc84f508da1a0499e551d817e01ec04186351ffe13e429e84af098e542c75e5503821203dc3209504a5cf03a497384d9011a04240ce944d106a207c41888571a5e059c05f8083005e4bf4a8295031ffe211c7fc846b0b2a18fc7fe4847811a01ec04194c11ff614f425780a71d7a131c7fb842708ee177c21f40bf817e045c08c88471ffa390c7229312aa0702340748167033a4b9c97e85fb2a09211ea9188471e0202fc0898f69022a3e54a818ff901d2059c0ce8109005e18fc0ef950510861604659846b09b24b6aa81c8471e0203a4a8e8ffb017e044c7b48167022a3e540ce804900be0424a51847b106a462ca4480371fee3af40819502aa47211c78080e92a3a3fec05f81131ed2059c08a8f95033a012402f8109090a12442458ff91ffa3fdca5194891069211ea8e8ffb017e390c72280ff2a063fdca958ffd108e3af4a91883110ae54b47fc842729e611fc2578567087d54b607f8027005e121427a94f308da516c260871b2682431aa91c0bf2a3a3fec07f952b1ffa044c7b48167022a3e540ce8109005e052ca5185810b0a3fe47ff84852935211e05f951d1ff654ac7fe95031fee044c7b48167022a3e540ce804900be042401780ef108e077ca4488350296528c2c095231ff154ae010801902fe12440424847aa063fdc01e80bf02263da40b3804900be211c424862f291211d47fe817f29c9540ea8e8ffb017e044c7b48167022a3e540ce8027005e122ca8194e51ffa04cc31f844d262212bc75e881181de022440880a6aa07008400c817f2a0554a62438084aa4f190c0ef54c1811a5302a8ec02f017e045c08c859b01ee044c7b48167022a3e540ce804900be04247218e452a4e1fdc417951d1ff2528c1115527817e00b4017803d00763fdc7db93210cbe04d4106551d8912042402f80bf022a3e540898f69005e045c08c859b2a4a3af407b8167033a00840168cb3105e05240a585812a3a11ac8de84d921fa52fc07d8f008b3711d423c859b1ff15496044803701ee059c0ce80490fee462c401883b109234bc0c481df0bc2029a2cdce431c8a12047fe859b0edd546ea6a876eaa2b1e7c883551381ee03a40778ffb1e0250d475e54f981d23c02a1ac1c72869512e24284f508d54b46968848505554d96a94812aa63f20c469492d4a623131c05a52d188d613cca4d8ffb01da3c02956d18b1092077a452c44d095e131c9828ebc913f066c01381a92a223ffc78084f901fe0372262c64103bd0ad60ce81de83e3157c98840bf9e620ad4a9580bf0b76549c7988fb7004e008400c802d1fd60d7419b81f1163d018e41688d300c5110e2628ff6887312bc23a86530872113c7fb42b5aa4a15a47fe42ab81ee3fea111d3131ff9054615586b9056902fe05f8f69023e00bc0a88ff72642544c2bc41519e6202fc7b4816d0446017c0848021003200b47218e450886227c7fd8493010a05ec0a88ffd0ad6229441280ef01d253e475e48a5809a012c7fc951d1fa1227e2218223017e3da408d8f951e62229444f8ffc914b03dc0b6805f0212009c2b58643104a523402680470336068c7fc8f012a363ffa221cf31017e3da408d8f9502da088c02f8109005e01f407284431ff6227c7fe856b0c86))) (q (ReplayFast.packedGroup 6 0x6429c7d0d310cf219c496521ba43644c2940d375233e4a021ddc31d07764e3aa6cc64929b14d460819350a6e71a449b952ef8c9a4bba854c61f215149b63dc926c9887192462150ab8eda42aaa7bc6d32a954b4623f92d0a9a7059ca7b536582e24d92a67c47729a5196e0b4865aa8d305f4a6753298c9a4ca25edc6b328d12f5e5eb8bdaa91b05b4a464c2b8ec230aa8e4c7b92391473e02a91ce8ff71c343fd507f808641fa9dbc781276d54961da9546888311ec2204ff78da63fdaa82c6d31f6d0bbe0d882eea95b0edca5653998222541297bc1112a490ad60b382b482a701cc0a952678226499a355c70b27310e2e355838a8d431a8497b4d418e063502aaac31f2aa9554e38b9552a7c71bfc9f1553b82f654eaa50c16f2941530607694c0a98b03b4a6254a382d6528aa3ac23528e9503601f940c825705b4095530581ce4c129b7c23d26dd556e3049284aab3178c97445c38202170aa9fc17b2a7d54ce2449532aa570934a954bd387962f4a155c4a705554b8609a92e0a9db03eca7654d184965342415c17f105549d63c89274a58f08d496348af82fa22ba4bac70712e94c2e242930aa58b0924962491f8efa247a489c16512251eae3be87aa921f1e44487490d84862432477c42d11dd23b602088ec95ff4ddc57f54b7811e52da6e7c0471b9d500e2419402a8b703eca2d53578f1e4d5a90cc4832431058e35a81628cdb120c33650f9808643e2aabc72101b20bc29dbc3f5276e446aaaac25907ea0e32aa9c78f27dd55461da82f92a8d553e0d281a91e1955361e182f91bfa4ccaa74c32929d1552e90d93e2aa934d0426182ae9a6705c4699554787be2a5ca585545860a49f292ac61324a945ee3c4917aaa8742b41c65541879e1f0a6abc0b71aad500634b869f25e9065612781948b87092414c8316888305ac2138587088250042e1553f8b3e0572a9ec91510f60db2a9dc59302b954e60be9338aa6f040c05d5535890a13cc23855338ce611b2a98c0ff09f247860e091e0aa5f1adc288552d8e42143a653c48f194d54ae32f820ca5ab04340b892d4801300f444e862f001210faa90c1010b35547607e91fea6e313cc2ca9370aa3309448d155118bae5442a8bc19f290d545635886c10559544e012844ea8f302dca3c55118c6a2e7aa81c17f267142ee12890baa9f3027c04e86cca9e3027c256531182064c42a77c0ad006553a61938032a8f32e9c5c385ed173d4c5e0f19316a8a313e4a1bc0ff0a794c7638984a325cf1ba436652d1aa4210fa91fc7911a7d45ee3f6917aa46b1ee491a51bd8e3e101c3f0509b864e0ca48ad4ff9859a03f483e4ff785f648847e8d1390e553ede17c87269f2b1d7c3d44f318c9e19343b4875d0b5e3c06242846c85df52fc08894e885cf0bbc36082e69d7b1c0c1624e458c921bf447f4e438dda1f1a5e9d105124f1ae43e348a9927645ba44fc933212a494a111c2230999221e8d98694910708040f6484da47e134a423c64f0c96114233dc6d10ca9166e04890c6816f02dc2ef85e31719110e1fa8b3c88731ba41288741231a133221bc6d326e90aae05782690141090612d892684471bdc86384ce83f307cc7db4121831220ec41140bf821651e205bcbb10bce2e2202fc47d084e1374a77401382ca4c72001ce431c8a04847b4843702423da40898f31002615a4001884d02423da40898f3100be042405b8ff9009a160c7ff9513104902de42681211ed2044c798805f021202dc05f8f01008e209205fc02f017e020c001858108d621340908f6902263cc408484f529363fec7ff86370256514441640b7855600bc05f80830006160423584f529f1000e0018ff902423da405f8083005e390c72294d526d5004e01781211ed2047c08e859b1ff6017442681131e62046c7ca80bf00f6017c0848027048e09341298fd11f6e3fac19b80131ffa15a40968829102a214c963949704ee10e4a85847f1d7a3fdc26380b68027048433d400382423da408e811f1c863914001847b0445000e0908f6902263cc405f80031fa209147f582411f6e0cdc026884d0072046c7ca811d00fe020c02f802f1c863914a508823105220b445488532316234c2218fff108e117c009842703f23fdc329888308a23c042af88870b86057c7fe859f0add211e05f807b004e13642728f01110e0372221c1211ed2044c798884d017e000c7e882411f6e09147f5811b1f2a52840908f6902263cc401c805f009a213441495132315000e05f8003049a3eda001c8471e02013444380bf00f6009c06e8443113e3fac26c884d02423da40898f3100be042419b81291052544c00144439ffe227c2218fea913f094c05f444382423da408d8f9503460dcc0908f69009a211c7808887004e02fc03d80db02363e540898f3101ba1c8426c884d00be00bc7218e45049a3edc1ae833729422f4c411882906c222a40018ff508be03dc16f842708863fea443c1211ed2071c0ab81211ed2046c7ca8fff0bae2e42423c88709b204847b4811b1f2a0234026884d02263cc401c80bf00be0424a8880e9231618bc03288491082204c40e88a703be211c0c4488782423da4026884d02263cc401c805f110e004c22f88a901d21fda443c04d109a04847b481131e6200e408d8f95017e017c443845f084e3fdc12682531f6e3fac441918b1052) (q (ReplayFast.packedGroup 6 0x4df6131937cad0f09641df92d3233e0e32b42c247045d15062a08e1cad071bfc70e5681a9f2065a478c1f3250e23c419f52f587f21c3412d92f491ff1c3c24c88feabef127cafb567f8fc21f8c38e8626acfb1b04158567b863a1a82b3cc6eb055d59de382866893370efc12c86e113352fce3068bf2a5a70efc969480b863a202c9ba56758da21abab39c091033132de32590f906a932b665b8cacace32d4cb37c3b9176132de65b851b196159b6a9b95c10e8959ae3c8876e90bf52b442f566996ce10f45d547eb8dce1fac3e056418e165902b2ec6e32cb9599e02280411e7559961a3876eacc742543aa9088a4cb095c17a9264acc31c34b20565f808601041ad565d8e16126497c565b8dc25582abdc1772af559661f48b3cacaf11a43c9871927dd314e1f483ed18a559561f6964caca73dac0d28f02aca3594457749018c921c2410d8900ac7b18646b74c3d980a30f417a8c8c997332e465183c31a253066b1e8c18ac6f58dc5d85651878a2ec2350c7af0d41593ea009560a9231ecc84a9490ac9b1c34898560b8a5e582cb18564b878232923acc88d2c951a863508759122e46acb25c93527511a8635486a0859302f4164564981a60282b23c1d503a2025c06f4cb987720ed465c4c3fac8e32e41e08c3eac8f0f0c1e28c0aac8b1c548bb5643a0aa41242b58f44ac831b841e2921aaabf1c54aaf563f8abe51e2b1ec3b9076e30fa5f2d4f917c94cd603e9334ac7718843f15639876a2c92b1bc3c3164958d62a49634ac0f581c1d856358d362cf2b19c3a10d9938d62978e34a9231d5448a52bf80ee011401f807129224afab18c6e90a5e40bab17c52f09461342b16c74309a158ae3209012980b0bec17c8c04a563042c0b292b0ac53101cb13c62329655896a7c95d8ac470edc577562185661352b0fc521200549e637a810f24f156e617c95b8ac3b123422a56158f221c7cb0a561b85f2586ab0ac6212c29586e381872aac3301140218660ac2f1c7cb0ac4070fcd584e0348032827b05f409e55d78dc2488417a82572bae24aab08c6490e0e127c357560f8e2a1042b06c3c3165d582ea5b850ea17317c42f38d348d370ee43d683dd063e1e1c34d90b90f7958268568754ac0f099c1ec47558d521d541c647f38fe6203ab02c1851751580e1d883ad064a0f62b00c3e515fd57fe32e86f8abfb09b420083acabf71e1433242c78096011c16355f9a33e4882afbc70f0d5d4446888837cabeb014c02a8678abe71b2c157485b843a216c41a422b810608aaaf8c3e519c14e5661b82f5190945a69109169272957be66681deabdb043409452b1a56205229fec10d02da4ff2885d10b03bd4e561e29394ab871924ae1544f80f2513aaf5d107027d362e01780311b1543fe3bb86d526f643faaf4c7b3063e35b43c38d4aabcb1b7451888652bca0a1c21a80a3099d579e0668106abcb1b7432a55e3a2961332af0c2130ccd577e0488196abbb114426755db804e04eaaecd0dd032d575e4328286ab871e0c48b5129858644a4333556d828616e254bc25b05f22a5c1c65549864e552279ec62f117d3cee79e8f3aaa930994ab642b38d6e1b2c159444d84c6113437b82630c96490c1039548889b192c37892432b861132aeac043007e0542ae9c8990845574628884970d5d12c6258872aab9f0edc57b444da486123c226502f8946134a5f2d0dd03312f365f283b717993e0603f8079061d3cf62b4856d205d3c4667882f918ad3b8e7888f81035a3b8a788c1a9034a3c4279dcf3b0ace3cf2aa7d54f1ef606b477055cd82fa4c3aae5c267064a0f241d75231879248c2309c54b0c26127c2ee517d8e0245f2ae4c1ad1dbd132e26184cb0d994a6e201929aab8f024c05a55c5a03e107c7f65485a90a0244159537ba6f61c9aae1c42b0d99570608080baab7f1ac435f84ccab7b123422855bb886a1332493c927075d56e63818726a29300ac8a455b7880255faad3cb2f07822be264cc065118614a2625cc992b4e312a0fcc3c103f156d6081859aab6743e417482f10492566aad8c6d127624dec94355af8a2e133aad6c8c1120d40c6128831699330bec17a8c989ef340ec7bc85892061027e04f809109a556ae028804f03a956a60828316ab4f0be460455a5a2062acc2dc55a38656551c1d855a18dae0a1aacfc4cf09a601148a5559d8f62152c48a559b81fa0c5aaccc66127da0822acbc3ef0c3245faacac3e927c5564e1368401076138d625186e91c6a52dc269559187de18548b7558f812202e2ac6d1452b1723fc4835589876e2ba2ac3c3252b0e045485392ed06ad561e192937f041601fc125813b06ad561604f8190ab071bac3a2487f86da0b0c437887ea4530994914558182f2056aabfc26d220924be38482f9125d55f6067850caaf7044c0ad5579a77a057c0bb8356aaef0c7c0c2854d1a96494aabac781210242b489886a5233955ce36c87710cad54163819504aaa700cc02a9552aae300c42189552aadf09b419282272adb07fc0f6556baa8e4d8a497c21b125e2752ab4c6ff07820beca5550d387820bd412b90d2aacf0f0457455658772096c492919f2339558e3c487e0aac30ee43de8923215a0f8c3c0919d0d4a486aaa1c9230d4a550aaafc2630dd61b32aaec615030a45bc3e786a50d461d44845554b891211aaaa3c029005a) (ReplayFast.packedGroup 6 0x5202bc5c75d0c96193412397898f525e1e24a8694af0b39742108e46af0712442a1578183b22b6a636d65f18d9470e24891c2aeff177c5d95607ac0e0eaaa97c6b12a5d5df61e3894caef7190431f9074aef30bd417d89e0a4bb0d3c1c150bf921222c4380917d217e0bcc92e50718d221a4c042506f9e3a13948374f1fa0ee41c426f8f1eaeef1c742518514a3231c4c02a804f09464642afac7170f1e57d2b9cc6e12e7153ae02194eaaeeb121c98a859d005e11aa8d2c25723495dce3c083e91ab95dc602880550b7158be1f49156ab4b1d84ad243718efa086c8af83fd126e24d48d3887d06e258babb7c0b501761bac049576d883e1064822552980aa54a247ec70f063e0f743c3821b224223d447e90950ffe220473e841b88364492a9ec4a3088a5a4aa52c17929490eee1f183ba985b0c6c3bd83752a7919a66168668aeb31c24bac576b877e0964b59c3f925071c344444f15833e3c521cac60d0a9a5acc941839512661a943e95769a2ae450c48f5767890a11babb2c74d0f7944863c19120aec715243bf86a0aec31df43e948d98f0a236290fc54b243d5a9e326879308d21c64b53876f0cf24dac6e842c98592145206ac4ab01aa1452b3ac6472ce95cde1ef9008ab1b1b5cac656098f661ef449589232c125cda843c6470db2421c492573b84b65ceabafc7712ac14bce1f1888991125d7c3a692f2aebf44c43a38888aebb0fd49f153a98da61ef2448c93911220c7c3c093a8aeb70f8c3a9442f8cf210bcaa5575987e239f410d8d5105855d5e126820a84e30cac13883b0ad63024c059554d9f060694789490184ae0bd44805453a10223542a6860d2d623872890c70722414ad609f9453256949ce1f2954ca3cf0f24ae5832524e6479c84e95ccad37024401947578e1a0fb43e9474b8eae1d443a583b92a870f8ca00969b2a861ef2baac1d1012e0752ba9d6d716b95d46021804106b1510e298944294bb2afc52e574f86aa54e41ad4bc785f62f1aba6c63b20bd467e8cf96d8a197099c1e490ca8443078411092c6ae97012c68c57498dee5882ba3c7090cc95516375954484eb079413a57458d961332ba1c3b3124959061f49640ae830fbc1f48ac6a79f4f3c49b573f87da45bab9ec3e911e549fe1f6927e90e321c48b7573b87ee0e42b9cc25721111d4e8b787cf0d4a1d4ab9bc25b2bed55b6308916a86e30dc422b956c9a971ebc18f8d4b22355cd637f916ea19f188c867573388ce4fba7a7c7811e9d59163749644ae63115c109962eae5f1c2c30887caaa0b24ac4729504ae5b191cac5572b8fd246eab94c71d0a155c9e243846eae4b10d42bb5723a546004ab90c09703315c7e3b89220a927124ca49571d9e3e06947c8571b8c465c663c487e9219d5c5e31190d0a72f1bcc9cb57158c06240e3bf8902ae27188c8bd571186361dec48a570fa1024ece3c093b2ae1b0ecc9dc570b8aa6172c2d9570986ea5532b83c7e91dad5c16285850f01b218a23f3c7890fcd346611a8d18a69f20cc42c934eae07021c0615521853a5482b80c15f02b21e349b556ff891a011402780fd03295bf62c9876eadf7406c79b856b20195be61e6933097ab0f9c5ea56f7883240aab24c26d2c915bd6251852f09995bce05c958f04e60ebab78c079027148e61369238a70322942259380addf10d4af1c1270af94e0e37393b9236a229422593830e7a080c2ab95e2addb23944474001942a0004404568d876e2be2b3bc10b104957e6afc8d6cac9f126c35751858a9a1a6a1fdc3fb230932de3b58cb6ac8b1ee4b2255a384e2568aae7c3b92b9d054e0358152ac8f1dfcb27563b8c9648d2b17c77d2ced54ee3c8963aa9a31ba4b1752798f6a49e2943c6dd250d4e4e08f953a83cf079ca6848dfac8e03f40ea48d9863e5a3473e46a984b64e4a1c9c8d911be245c8d586a907255bae28b84d2add317ac5b156e784ca4faa3f1c7df21ce1f8ab72c6ed2c315b8e06c90b0adc31c042908724adbf1bf439256c9811a5b22b6ed36b02b14c060859300adb74254b6cc25b071945f636a917cadaf0ee45e256d595f2550459756a78f265a9ab69c3b5163d5b461da8b22ad9f099411456cd876a2cb2b65c429089d4a0e84a914d25055b260d892fcad8f148439556c58a4e1b5439556c38dfe1c9250ac16b14295afe025804906e15ae62bb857908925ae2941d2830bb954ae0f1952a8db7191c36d96bead831afc26a56bf8f661c3412d86aead7b1ecc12c86d70d5d32ae2938caaad331ed4b4c56bb891a15f2b5cc13701095ade21a857caa831bd4aa056ab8e425aaa959c72101b2084c959555d8e4249ea8c2d185212e5572b5ac2630e2a0c1417456b3a35624ec44887fd0a9a18343e996b18d461772b57c1471eb55ab636582eaad57036417556a9870a0f42b53c4690b715a8612c96a0ad4b1c2c30887d2ac9f1c2c30b87d29e9f0c7c1fa964e8ac3158c2b08f4ead47098c17556a18dfe4edab4fc28b05361b32120c70d0481496e17b925aad3b099c187569ba802486ab4cc72124f15a5e08e8160a9ef1bfca7b52bf8dd2011401f962f257d5a1e18f9686ad2b1ac4b4a52a983824aa2b4ad34309aa122c2a1537f864a0d6c08a937ead2711942194d4d8dfe1c2c6a6569180a2013c0e6568f84b24edab46c21b111a21f41b6568b82f20572b44c4930a79))))) (q (q (q (ReplayFast.packedGroup 6 0x192c087862d0ca2083c6648e191822043c32597a098233324316810f18221fbc7334c118c5a304466382fb1c8233a6bcd903099930dd45974cc18c9a19447024c7f9b0231fc6ce8e6b1982332470186b30f86043c316876b19d2368c1aa4ce9995230446b687ef111e331c47293b0999336046ce8e6b1982043c3168cc919d133063168e5b19820dd43168b2f19931dac36283af1cb6358c326975106aa0d5c55b90c51b3133067018e291be618b472d8d630c961934328840d033606ec0e28e0928d65ec4046890d01d238c4061881d10a238bc6608cc919524bc43b88e1b2bf24b1a717c76b0c961944ba8835506ae4b14bca4e298c5a396c326865106ca38c4702c2470459380e31683751cb5358e02880531ac536766ce8e03021e569a701d60d178936d67018def06ca381a6cec9870ed631fc6c086c51b3a0ebc6da87bb2ea536d63b586c51b0231fc6ce83af0c5a0d546da8d23021e368ebdd946a9b3b36746d18db5ad1a043cb6b4da38c5a1dacba886c51b4631741d48ab70821368e316876b2ea20d5c08a9141012e19341aa90c50d761b1417597bb021e2f126cec62d0ed65d441ab81152282025ca07864d06aa43140f786bb0d8a192c1e28b1517722be417586d92a8a0bcc5e186fd26f655ca6ccd2671ac536063268651056e08c46cc840b1b0238ca6cccd991b3936861ba81f31c3136763268651056e08c43168e2f06ea1dac3628d9d075e0ecc3258bbf17722cbc38483c907962be45e28a112f6e21aa6cec64d0ca20adc118862d1b3238bc719839b083a38c26ccc64d1b03086c5df4d69884238ba6b1cdf306ca38c268ac08101060e0a674cb470c962be45978cdb9ae22ee2669c4d90cd932460be925c98ff19345df4c75971e2f142f68bb298cb2adcac94c59849e56a25e8c34f28512ade0c5818d22812a6ea2a8e049447070c1d7462d8f4619343288253045a1aec362864b0d66288c3168a9d154236646748ab715362a7c8388381287a32ec6b88c41021e0c1415682af05d653cc1ea8a9329d92a7e35d86c50d660c2417580ff0e892a6e316979b04a636843d18a9b18820c5c9df4a9b84a6502c1c183310c5a19346ce8da10dfa192c8fb849308ea2a84bcd918d1b322a7c54d87a30f4e19441168277021e368c7508e3d1d362f4407c8175083e346473888e91c512f4636887272e4a42e255bc62d19d2288c3d1864d0ca2094c11686bb0d8a0ba417880fd156e02043488383062e48c4bde8d14956f1aec51186c50c9a1944129822d05d20bc407e862d19d2192c6cc8aa1153a47dc04296b5070231046b88cba8c5b288c3d187a70c9a1944129822d0d761b14325862d05d250ac24994568c5b288c3d187a70c9a1944129822d0d761b145e8869118b21d04175862d2d56072c0e28ea7156d18b651186c50d7619343288253045a2f4462c874105d603fc34887a30f4e3194a228ea10c723a9427c862c98cb05e4a7291f898b31e8c3d3942a97a31e8c3d3864d0c9647dc249942a956f29747524a23956e19343288253045a334c3d187a70c9a1944129822d0c9631945118ab5285638f424982b923ee1d0472a4ab598b20f9c5e84a2398ca288c55b89e9156a4d324f4c6c50ed6194432789e718b227a41ee8c5d22760ec2632c7a31cfe2ade511840b08222ecc55ac6c504a61e9c3d18ab507061acc3b4876b0c961934a15849323ee1d0455b857b25c249741a882ad075e39740c696131b692ade3d1864b0c9a1e9ca15849323ee094c3b4864f089e14e4a1c8578956b1da40be85789447288c55a89e918ea32444f38c650f461e9c2088e3b1cf231fa511cc650f461e9c6748a231442336c2088e3b1cf2337a55acc650c9e192ca8f87a30f4e19343288253045a10446b18e3d04362adc55a8d691c76360473cc5bd1d4138ee3d187a70c961acc326942b092651148fb817903921d048388a911e61358e3268d9d1ac6086c71b85671c753196326865104a608b46328cd39b3a324467483e52839319673c83810f461e9c32682530c963194a15849323ee5efc5118a2119b6021429c85eb19a55efe1f28e7e98cb39e41c087a30f4e31d4632942aaf7b0f7473f4c6593d2279c32582530c9a124c8fb80850a7217ac6324e798c9e192ca8f87a30f4e19343288253045a1d741c180811d1a05f4bde942b288a38f4bdf8e791bd631d2bdfc7a70f46193c325951f1bd6336a73cc64d043635a46c083e50b7a39e2bdeccbb1b3a32446bd8ce8a9c353848634db59b6a27144e39070af77192c3289790af7336cc25d8e84af6f1fe44925439930e43f26f5d4391bd5584e328864f00e2584abdace050842381abd9c1a51b79504ea09841d0e7e399ab36c07500e20c3aa09c73f1ce1387e7208e1f1c31397635d87690d66504cb364e1f84fa36c26f0ce1f1cba0cdc6f057b19b8610746e257af8eba1cf43d457ad855e0f5abd5c4c7089d5ea63208e8eaf4f0f14aeb57a58c9a193c2ce846ea1731b0c35984cd21715e8e2ba9796a17342e45c74dfd9bfa2492433d22110ce434abd0caf903e62ee2bcfc24d29d65e7624a84d69aa71bf43808d52ae4b242c47087690ee25c9432a4db59c52395413e8db4af37192c326979980fa01ec34a5797891a211abcac113237d5e4e3258651052e5e46124820aaf1f043c1ea578d8f5212548bc54818236) (ReplayFast.packedGroup 6 0x4a4084800b021a00cc70680911b66029413b9756929703e441480511556397c0b7894b1c42010ca408e0d021a04a4198943c929703e4414894b1c92201474280f7154201445558e5f02de00e419b94a10252383400380112902200c01f884f1b6609f40fa494b80a22aac72f816f024e28ec7108337294204a4706810917ce520207cc8051d0a214c4a580b381f203b40598e491b8e38dc13fc24305a209fa4a5c039100a3a145508aab1cbe05bc8c5804b1c6e2aac72f864b1822443c710833712953046093876b0c9a43141ac4aa188ea120423c8aa11d0d201655581270ed620141ac8a3b121b39242108e5e900b2aac72f9449100a38340868aab1cbe05bc60881291052214c0938a3b1c4224346e3808d183d24363268651082e3a2c73a8743121a0b541888e3704ee4b1a60fc8051c1a04345558e5f02de30440948823196603a4a8b819f056e031426c8e8b0e864cda608caab1cbe302619b943d1c412ff62f68b24900b2aac72f816f024e201407a80ef01d239246d98dc7147600fca90804f2a625204a328e891bea2ad40d49300900b2aac72f816f00721934328841d082e10847458e6d1cea39243a197932a4224347108db31c6e0cdc0f08805056e0c4413b88172e9527a608180ff1b66371c4f4808701492f9e03981b902b12f5616a94ba93d3192c328827704fa4bb471049a3821a268a059ce850c96194407c80ed01e639246e38db301664b144f48e6d1c4209dca3a4bcf87d2315255ac5810c9a193c2c285891d0e5c9c7414aab8f463a2a4e3cde31ac638dc3b5864d06e6201451d821b1c420d6419b8b28900b05cc4e38aab179e08e4025864b0ca2201496292f11b660cc401b9110900b012c710946303c22012555cbcf1556010411c804b0d861b14325865106ca0d846fa8e7500a2044c9339141033607140dd80a11b8e38349628173156a521ca319258979f192c3268475138a3a2a55ac0e901de371c6d981c505aa023c07280da95570dcc51d8de31c420cdc0b794610096271c7458aab1a3209dc26d4aab8c96193423a89c495435e947414a3b8ed65e4c1ab92f0938f03d44e38e4893d3023c9fa49c7883a03a40778e6d1b8e36cc059c08f01652716128873f0d29268e0b681289237021c326864f298a53fc74284d909ca3c04741421d84720d9410e462daf1e0f4220ac19d033e36ea098cb47026210541f3978117f510560988b471346246c20a862d07ba32a469183c306ea0f5472d49a3934604c41ed89e912361054362876b0c961acc32683a918ca01dc021803f07b235848bc82ae93472d1c1f2813092372d1c09883e5123604c41ed89e91569246e20a813107b61aec362864d1236431417497bb060a1fc4700491b8c5a1dacba88415168e04c41ed86bb0d8a1944327835506b20ecc48d923107ba268c51d89c505da034c019813518e927163258d1b082a348c3b886d90c9a2d5c17983051a421bf439391392751246e316876b06b20d5420a813107b61aec362891b00a6358c1768d9907620f5a48dc62d0ed60d641aa841502620f6c35d86c505d20bc4027891a93470f9c1ee8be6882b268c5a38131138a0d8420a8e3d1ac639524e2c9a30c5a399a4d1c10f168e04c41ed862d0ed62a8460889c52ea20f2c60f83e518ba268c4e397931b39271e26d86bb0d8a36d417649c5821e27145a3813107ca30224e2caa1168e04c4316876b138a37846548c6517a92716328810f0c96083c5508c510d8a1dac09883db07622d1c31683e7155636844e38bcf138a2ada555c64b155631945fe4c51968e18b43258d1b1b42307a608cb4702620f6c31686c50ed6192c32883a91a36307c1f28c5d1822083c6d08ca898231aec362876b196e0d54bdd82e8954304c454fc3dd168d246e6cc891b07ad268e20b813089b71cfc6744131968e304463f84db134604c465d8c511c01268e65d813118fe136c6c08b151c021acc0338c65153e2a840ec89a2953f380435983051ac62a7c3ae862d0f525e4c3b5937302fe380e1ac83d89c0318b46d1c75d0c961934bc64d638c9a1944121822c98cb319402986bb0d8a10048e28c64997704c426d873f0fe1314618283d68263136c31686bb0ed21b143b586510c9e304488a8d631bc231446d1840d19820bac06681bf01a607140e59415006604943f887a10e7a41c4a2c8131197536d6a5b8e1e98cb1dac6324da3982236d42008da29bc35d445014db58c5a5e126cec6c50d7644543b4876b0c9a194432790c506a60bac174840d01a607140df92ca9ac70cc426d8c7f1822358c6ce8da3af022eca6b1cd6303060cc426d8c7f0d8a1dac1d883d49b3b10041ea4d6386621b1435d8c11222a18b432686511ac650146ce82eb045a01fc87483751c0d36766cc8e0b05c236d26ccc0410ca2193c04b81150065358e1988c1109b631fc35d86c50c9a358c86282e90c5a0f541cd97b49ac70cc426d8c7f0c5a37847008cc787360f52649d60515b5314635d86c519820ba2608cd8116293026604864b192618b4328820f1b42314226dcc7f021e30441e58cc709b6102c62583111c8d136e63f8c11198e358c1e5810f0d8a192c3268bbf15f22f0c5ae8bb90f0a1bf412c8d6d05f61b5c3d9888f1c8e469c4729675081a330433287292d56136c5c14d63821e33a2664c6b30f81331e35993dc9823)) (q (ReplayFast.packedGroup 6 0x199c3168bac8ccf35a4716462d806e30440ba80110916211c2af804b23a211ec316941f0d761b1432689c705d62c2a10bc1750022122c423855f0c96193c22786b30c9a1cf429787c10cda2f9c31f8b3d17562de45d88bad0f0a1c1c36c87710caa23ac460866712ea199410b847b1011307e29c979a94f718fc0ef48f189b6004424588851c9e108475087a31cc9232ebd7869486fb12ec1be44db8022192c32786b301f21b0c26993a081f30044022880501f2039407b80f515563934027808f2282192c327951f09b60944099918c917f071c0af48bb833e29ea07cc011008a1d7432586510c9e123ca8f84db089e03e40358137026605f4a058033216a02bc4e287ef07b251aa21cc77911e103e6325864f0022123c22784af2a3e157c26d8805287e193421c817501f2015433690b7281e13642c085c71c1e4e645cf8df90bae16a474b45c7890214a48e585c081f310e4325864f0022123c22784af2a3e157c40280f91d1e171c12982510c5b39842108e4a81f310e4325864f0022123c22784af2a3e157c26d8805287e1d743b480f91176171c707862d281e16d46fc858714e922ee036825304a2503cbda40f98872004426d8805287e03e22e3c64b0c9a22ec34a40f98306192c3278011091e113c257951f0abe2014022864d0ca2171c45f86950e4603e4028811329de463245fc25304a2510473145c78c96193c008848f089e12bca8f855f0b8e22ee3918c268b8f11ec02681750c96193434a8233049a171c46588d11a8632cc8c588bf18a200ec6df44398c96193c008848f089e136c402943f0c9a307ca078e1111763a4421c91f722f2315245dc0110c9a42dc2c08b9f2732175c6fd85a91d3d10e6391801109b62014a1f848f0c96193c2278c1f281e384474a84af0d8611e429688bb196631446e680fb231a10e41298c559c9e10847324c51833e530260fce95009e015432291911b9a3a4426f8a5481f3309c7078e8f01f237e250ac19d1429304607a80ef1b5d30262c3880897cf01340258e38956b067caf79516955703dca3f4aa19b7237946f38a7b89be14aa538c0390076375a51dc363017d28560888a1493d31da42bc49c58c9619344e249e584a643f24e3c4f50cd9252e0b2930092370594b3b490d8bae162497e48858c9619343a0917888a71da4325864f08a6113c246857890331b643b88dac81db03b405e86bb0d86193433690b709b2144429485a91176105440c484fa142244a402c64b0c9e122cbd5463393ca29ea316c0510236304226dc7690c96193c2bc951e82634c0c05240f98b0e4e62059c14b1072234c2e240119d1604c407c80b30d861acc26d87e90c5a50c418980b71d0613542e5801089b73a2c31f87a11d0d004626d8131016600446f1864d175a25c45c9940f08ba38345bc862309f255ec20a8ad28c5b1da42bb80b689b704c426d87e91d15136e07c86c30d661334189437d8c822d9a0fad5db218d04c674581310fde03e405986c30ed21acc05b85770b961e9431281f509aa0c4eaac8bb10bc22dba0face5f0ed202dc2bb80b328621aec36186b303ea0c4c1be84cd29e6143a1bec74328d50c4e14e944883eb1aec361960b296e54dc28741319d161fc408784db0f46243207ccb9f0d861acc07c8131014613540dbcba70bde2d92098c0b301f251e42fb8ba70bde2d944b480111bc601046d9940f1c1a192c5d0864d17461b143b586510c9e06dc0578033022604d46fa8b23033a2b441e18e6d124a18b449183b1080a42048cb8130836f36cc0088de312d2503c70694b71b8e067c5688aed0c962e845d387711b6600446f18969281e1dac1e295d71cda2c24ac983d681f300446f186b3021e1f043e386411d0a03e46d98103218e009ca658e5f0842136c72440f98c7e3a1c3208e8509221acc3e3810f016600446f180410d86028c26a896916ca51442f58b8701f204d41e5834f237e064c72f81c3082e39d207ccaed0c962e843288b23041e07cc71040b39d1202cca888e0c81671b0c3b48e890022378c3ae86bb022a03e40598db3281e0244028805519365dc40cb8df50a2a0c4c55a8abf14e102ce0088de301f2028c05986c30d6613546e38e890d763a1428897b90c66138469240b38022378c07c8dc701ce3a2405981051c9206b431a891b103632cc697884313d2077c0b98e5e816700446f180b309221b0c35980a309aa03e46e380e7010e3a2435d853d09b21454bd28df5036e03146598843029b18d40b381de81673a240088de30eba1da47438577016618c4a3385b3172503e60278d98816716042c18e830c9a193cbb3401180222aac72f8127047e08f47248a3b1c4100464028e851556397c0b780111bea042c0a68db303ea04a441480f910a602ca0facaab1cbe192c3288331066e0cd47108e6d0546083a0a6c0111bea042c4028e851556397c0b780f301f204a41988c0881f3042c0248e851556397c0b780390c9a193c4118829105e462c23a84791d0611bc2c0814d06ca330471b4011900a3a145558e5f02de049c01c8051154203e4442882901ee252c6e380471006213c5f38e21066e52840948e0d021200440fa8c111b6609f472489c706f93046328864f007e5a6a5f3c8051d0a03dc01c8aa11556397c0b7894b1b8e011c4018d2f01f220a4028864b0ca2193c021943d0662) (q (ReplayFast.packedGroup 6 0x17a44db491b8092246a461c33b03b6010c0228a0b14ce1a1c53486610de226cc45fc6ff228a44dcaca433b92be0cec45f8a13141e178450389c70bc6287245fc96d03b61e043d788bf1266230c4be89c712ce26762f089569187191c02080450ee224942f183b30afa151c3b689152cbe0c6c4fa48bf83b6011402094951502267219dc1db14160cec45f899c8677282c4af8935126621d484a833b1366230c5048a2686770cecb8f8a6a867735b451f81f306361de41e0833a9187230c4608a6b27b627ca504c1db007e010c6b689b304c6358453486ff0da25d7c53588950dea0f3c1d982af13e60bcca55499dae7a076a4afc95f03b628243c08045008252544919081133a19fc52b86ff15021f2a52bc1db0f02248c8408a79152a180c546499d83b601cc038807500ee430c54081db0f021f2c8cb899d0e16295a540ca8114e617f4537499d83b61e048d892850f9e465c4ce83db146609b4aab4a8d87d21f3a540c6030c1a29f2504c04500825254491908103b600fc506913f14122a0450d94d1140e284c2f08a0e95031bfc70e8a0e91f323e44e04a3f93e6289c51f8db6949f248c8409595142d233e46789ba949352ac50e4a3f93e60f2c51349f1808601143728660938f01c401f804500ee293a0edc9f103b62a34038803f008a01dc4e38a49147e2af4527d1b50de6133c3f78995932a135251fc9f103b6178c54e49c793e2076c54685e1153926363238d5e919f358455241db8e3e1e244c68407237a58a4b0b87cd0fd225f403880770a8600740228041292a11ac2af8c11119e29f45278a870e0214840ed86b904c658644db8a810ee23fda0edca870a4217dc0398041003201144e389f517ce05745078a2b07ba3d1c7c2905920b6076c08585ef267d271e2908701007e010c3ba93331fee24ac3fc89b711ca42fc3958a3f05e6271a608c6cf0db21b4cb0c8aa497cf09b40388075064a2304ac9831703820bb2467c07100ee150c01f80450bd2133c467498d93fa264c4cb85e313421fa48da85e113192f56020804514e25d42555c3b92d992a863af857c94e31db42be4a518bc628aa525c1d914f927f60ec896c93e3257c4b385df12d9271e37b82ae932b128c2a1498f879636da475ca2f2dca28da465ca172dca2872461c3cd112923061e48db68263021c07381312e0522fe52f85fd14c5185e30b8a4b0c06294a30bc6070c2e29ca45dca0313ee17f44fa48a38dde586244ac2630dea51c2442c6bf05e1186e44286150c362942442c98f0c22265242dc247091219cc34a48218c8214aa241c4832d9519d607f88208457037c01580290132026c33a822b08d920b60c5832d2b25208624284f50a8520169b79307294117ce3da87b907a9142e2b8876e89b717f45a844538bc62d4202ec0b7173d016627c933c8097016402e804a84ff13d4326864f1e01052624988848097012c0a540f990b60522025c8351146117a008c0f90022012c3d0941480971e9c07c4011802203e4bd18453091a1b0c359804b110a134a076c0ef261a0186951950a8097012c3208011100a23ac07c404b91825484008880501f25e8c22984af2f2e157c02287690ed6012c07b8aab1bce383c027808f261a45044168125112a05ec2f985d71d2e166445f404b91825484008880501f25e8c22984af09b6379c6ea804b1b72067c13f88211966230c42181df00c214a407684df1bc909fe0cf801101f25e8c3268c5125b6334c6f2404b8ca2192c962801101f25e8c26d8dd7100a379c460952114e2114c257848d008a1da43b5804f011e09fcb7f91411bb23774092804b046a05ccbd28de508f23cf226dc8c12a420404008880501f25e5c2af848d2f46011435d86c30ed21dac26d804f011e45040848125291a05ecbd2819b01ba142c2cc815e89b72304a9081010ca2192c9628011100a03e4bcb855f091a011445d81951196136c4788def002203e40808045091a05ec4e2c251010923c6086819f2919136e0b6801101f25e5c2af848d1b8636f46e58dbf1b7608f4bd28dc9009a11e426d48cb802203e4bcb855f0286232a45dc16d002203e4bcb855f00a201544e288bb1197042ca4684152f6522ee00880f92f46114c2578df71b7637bc23c88ba91830404328864b258a004440280f9091a5e8c02286bb0d861dac1ad88c111965bfc0ca8aab00a2014c02a850f11e227144e38df71b7637c46f984df067227c24e3c01101f25e8c22984af2f2e157c0858013291a20a441681a510a622546df8dc11b8a51d41e285f4938b2aac00880f92f2e157c6e58df9034a534a478c6c30d760154287805102da004407c97a30ed60d6c32697a90c8238947378dcb1bf20ce40d2930113fa11744f848eb891a271474d48cb802203e4325848d0c9a504c8bc48c1802203e4bd18101091a01146ef88c100a20654a4148c1802203e4bd18ddf1ba6520c0b3801101f25e8c4028de70c82040422984af091a0114b7f81951b7201540d28de508f22a82404c0fd17a9200e0cd91f88ccf200c697950a8c5b066c9de44db821a209210bc64b0c9a232a07cc7690022136c24588470af2192c327844f01f219344788c1f042e18fc4b8862d0d2a43f4bd7462d8022122c4428daf04a610846d8421781f2136c008848b110a304466088f10c96193401b82170d2a47dc119863f0c9a) (ReplayFast.packedGroup 6 0x185c43383b925ad219e3758867076651c413383c313d9219e4b3861713721c3452682b30dbe486c3bf8781141a010402294951415185e3b88775149d0f1e3bf860327150ace4b381db078e185c4338a130566273c4f789af07da27c452186d903b6273c386803f00864a045128267055e0f0c17994ab140d0ace4db8a4d056526e60ed89d885670acc36c807300e201d403b89f114110ace15989f70bc627d2159c03f00861dd44dc8a3312661fe43de83b305664afa4dcc04500821dfc3be89b9292a298c2f18a5e937319fc53b48678c2e0f1c4b38041008601145348a4513fe270445286f7154a1b644dc88670efe525453c49b983b627841fe8a1a90cf1dd40ed89e10e1a4a0490d8a350766099ca384617878e076c02180450c2e284c3308867139e290c4d783ed0ee21b644dc83b307924b5c51249b99b6e283c1dc8a2490cf010c0228a130cc21eec01f89b710ce5754159962d00cd219e1d983c910ce1a7c34b86d9145e4edc50b486783b6219c4e9825b13b126de4db85e31371262612d92828c2f0f1c0ed807100ea29144e0831512ce29a402188a5154a1dc460881db13c200fc0a890cb076628e451a43c792ce076c0208043078e185c53489e1148a22945528771133628d4853832507665d4417a83ed1311185e30b89f103b6010402189f3214e0c941d9975106e628b44e78a4305ea0fb46fe4a2d8dd21eec020804500ce1e942bf49f390ce1b841df825913a75acc4e9488987f222224e9c1db007e01144e78e2b29a2222438589d0917727744e689cb0ee2596a438c3bf1111219e5288a2c8c2f28f44518a670ee2076c4e983c505ea0fb44cd8dfd144e0dcc1929750878f259c0ed8a570c2e274c4f9870d078e0bd4a558a0a8c2f1f240ed89f10c2e27244fc870d078a0fb445d88711249185e4f881db0eea0f1c30b89dd244207cc494887525d6272a30bc77513e2185c4338a428c2f1c34020803f008a534484c89232102525430b973e94af259c0ed804314d2278452289ff04ae22941e1909905ea4e3c5524a4f93e227e2519c1db007e0114b269131139e1c2ca6889d09457086cbb94a138dd21bac4d7498b8d0e262a4b3c5e712cd23ae18d898c919f284c2938a06912b2a944518a448ac324dc47296c2867716742ea41db8676076c0228561119e358492188c1112a23ac50e8ab9154e28dc3c095950c8e1ddc18f8a8891d7158446788c11ac20cec0ed8773182223ac51a9561143523ae467856103b62304131833b11d6248c8409595129d283e02080432baa0d74179898986e637f2475c773007e010c9d485f107660ee49f58a24912b233c2b083cf1129233e4a085610676076c46787770ee6232c4c48a2b11d6263c192895f2ea20dcc5074a2b8ac226240ed88cb07d25a3caba86ff0e0a241c52b898b154926261d983b71b6e23aa467c9410ac2076c52783251312233c1db8952919f250452783190ac20c9446796e50676076c519894f0f025a3c8988a2f1266191cace8a2a946715840ed86ff0e0a28cc5428a1b143319fc50c4a33864a28d433f8a32950b076c3c086ff06320cec350854b153a076c3828a84953b19fc54348cf919e076c50e8a37076e5a3c37f870515722a3e33f8ab0949f076c4a088cf0ac2597c4a7878107660cec4be96e5131e25cc4a9864704b2352c2a58966941f0fa417d90832b29233e46783c50dc2076c50783e929ee36b4543867f1509233e2f3833a8acb420c8b745618aca2a742b2856103b6233c4d489c12666248c84095951355233e46785610db20cec3bb81db007e010c022826317ce293c54783c30dee133c3de82af0a2e24ac17988e5183e1bfc3954c1f8676179c5434be78ac217c419d4a8f83b6293c5229333124642045474a9d867635844dc85df136d2a3eaca8a06951b1bfc3934a4f8676179c4fa456180e601c403a8077129a159452788cf0ac22ae450e833b0eee191c0ed878107d20c6c8998a899266567454445618676010402285610dea1f043d087a315063cea2b0c565149e27042b2833b119e1ddc32381db0f5e01cc020804500ea0e0c4d5878107d20c6c1ba91332cce24d43d08561122d2a0e1ba894e949f35849ef89c28acb233c52783c103e60cec3bb864700e601d41c1894f0676076c3d78041008601143c0837510f23cac2b28fc0949f0cec4fa85df13ed271e3c685d4919f0cec0ed88cf13f25b9434388bf140227fc4d487730dfe4f22467c1db007e010c4e38a831376233c13186ff149e2a9c44a86f507660abc17994ab142d293e0ed8a4f26652a0e19d8043008a5b9433086ef117e26bc2f889c2938f076c4e38a832dca257cab48a1c950701cc03b807500e22a0c19d85df151d295e0ed96e51186257a4e3c043008a426449588e5138e2a3433086ef14ad2a364e381db154a55a450b4a578676076c2f888c31489271e3438a8d142d230e37f9144917f010c0229240867701cc038807500ee0cec4618a57117e5b9454189c7148617845474a578086285c46588a5140e17a450748bf91860cec45f895f14ae25ca546c3c503b60fa437087751b5a262a535c2f32259295e02188a50d0e291451fc5e9150d257e5538687157122fe0218045117e257c55392411385257e039807100ea01dc4af8a09951e178c54148bf917e076a4afc0450086229433086f1135e)))) (q (q (ReplayFast.packedGroup 6 0xfa00bc017003a006451f8ab8802f01c403b801d096612bc29f88bf002e076c06f80190036010c03a851b1196233c7118e271dea03044d088d91f8e52bc7d9831505763eea46cc6d5057a0afc8be88ff120d233e00e88cf03b601c40208075062a0be479a48cf929200740ed807100ea0cdc467831505f23fba467c01d03b601c403a831505f21e8c80b48cb8a361b540388077003a12cc257853f1292010402180450eea232c3de803f097a3f3419c8f4c807f010401f80431d520ce475948cb8a361b5438793ba896712cc45fc035003a2aec00c8abd03b6279c4a487d1aa0a4cca259c1db128a12cc17c87d091173c2c15d8fd88fa3076c00e89e10f121f441ed962707d6267a3e8c01d0f12006455c81db13c212cc4a49779138222fc55286d9250228d49ce89fd133d12ce4a4801d0032076c039807100ea0c5425989e315721f441c18a1d06ea0f947f684052aa228da3e8c4b30032222a259c949078612cc999892d11361f4454184228fa31e241ed96270fa2076c4ed83eb132d1f460ec85e3132512ce3c48949078600740ed89e1152a1f44a9284b3146a0fac9ce899e8fa300744a48375143512ce6fe85ef1129007600c801d14021eb40ed89c9006a280c02286870fda19fc4fc806713f61dc437486eb0e721c244f789a904ae0bd41e295d7210e12cc806461787aa575200ec687006a01cc038807500ee19fc00e86171442361c556461780321fb403386eb0d0e1c8c30b8863131635ec50b4617935635ec47c401d83b61a1c00c803513ce27744e587ed1ae2019c37589a48033076c038807500321f4418a401983b6185c3e89779003a006401f80430503400476182811f791f4600c884a8c2f006401f804302a2250200ec7e90875006621d87e900320f2c21d81db0036007403b87d10e2e1e3c91191b30c2e4fba460c3dd11b122ee0ed977905f22692444c7c10dea0f4230bc409219e1884235457b84b65d6200cc43b0f6a076c038801b00ee1fa43c480190af61f443268717244646cc1cb867f27de24f486f90e121e6185c525899d12d91f46b72807500ee1f422bdc43b0fd25b9403a8077080a15ea443c77924ed006621d87e92dca076c03a8077003210242bdc7cd110d006621d87e90f1201d403983830f52006c00c832f2dca01dcb8b857b0fa34f7c34a457b88761e243f487b503b6006c00e80770c9a1c5c91193ef220211aa21dc03513050a2610d9120806b10ecb7289730af6222412d83ed0e1a076c0388075006a0c5414495d50766468448393b7007e010c21d86f5055e1b2c3e886d12c36145c4678617807e011437984d0851322242bd87d108765b9438682890c2e241c45d89bb1182232a45dc6d12b71185e444857b0e1a4204a568616911315ec3e8803508761c3445d898f111226b450293cf22bd22ee2bd87d105f2076c0388075006a0c5421d870d0086255caea9147076622ec4a44957928210ecb72894912e6218c2bd47d183b601c403a8035062a10ecb72857b00862a943e88a35131e451c4ff886313811f4601a857b0e1a255c4ff94b1235624ec54387d11529255e21d80350af61c3444489c1143623061db968e8e7f1b441f6870d1f6e44dc8ab443b851225f2163d6190d9e1c9a161ccf303bd0a0e25d900a806b0a242bd88c107da1cfc12b870d05ea255cb2a893710de0b0c4af82c7234a09dc0ed966d008200fc01a8043008a212c3f783b31f7a3cdc8068ec31ca6329411e828301ce021c0b7908d0966029c409882710a218bc097843b292d257e33f8ab1043628724abc77d0f022862460c73f0af60bd414488c10efa2a3cb72827703b659b402187ef0cfe3ef40f98aa2918315ec39f87230512595449b886521a6257cb7289728e7f2304144884b13865754375873f00cd212e373884a918315ec386828907664f7c4e186eb1182096c9db8a1c918315ec1d9870d051200fc0218a3704ce23041578a0105e6292245dd4ab140922260ed807100ea0f3c18a95d490971fbc3e142b38dee00fc02180452c410a260ed8945129e0a2417c82b305121b4c37f803f008a457c49b88e52b5e1caa30bc1db0c2e26922f8c1db00e200fc02180750dee099c18a82ae8567255c15985f11095219e1fc898885670acc2f485ef14f90ace4eb8041008a0acca4a8a808567011401f84cf0a2e0a243698041292a5b0c14489072102240c53985e314dd0a261448a3f05650a2634382890af7076c4a242898af60a244a04617a2be26aa144c6170512293c84c89232102457c50b428980e601c403a80772efa095c38682b30f5e01cc038807500ee2494843892b14620a24259865912990a2649289232102457c49588650566095c36f828903e627aa30bc57b03b627c430b886711762692433c57b056627c430b86df0e1a219c4dd8a2f04ae0efc44448678af60acc4f886170dbe1dc443389ad077228e2433c7711336254a30bc1db128a25cc1f6870d064a5d441b980410086429c1d987b905661b7c4b38771103237f490d82f50efe26cc4de93d9136915ee02080430c2e15ec1e490a68af7185c02292430dd60acc36f896703b615ec43389cd145e1c341f6877124361e045024867808a490c15986df03b638ac4c489dd2ebe272a2bdc7bb0082010c02283b32cbe0d743b680670f4a15ec1dc8a268c2f0acc36f8a4d1372) (q (ReplayFast.packedGroup 6 0x16de00b85b69403005c8a049ff802e43aa4fec01721b100ce00b8032810b005c04249fb82d63022141c9fb097a0a0a4fdcec1096e3afa4fccaff05ea2b92372c6e5041527de10d89ec93eb3b2c13e8fc493e71c44b0749f18ed25adc00849ef8f6e59aa4f6d1212286591a4f5c6470ef20c6c48a49e7802e12448d649e38356464a4f0c78d2df927763d8921e829b03bc0a649db864a31b24ecc7ad210d0e563bf839493af1db4ad249d380765d2a21cc6dd087126ce38989b293631b444d840d58c3e03523b3c7650ecd185e28d861693a31ee491c42178926085a4e7c6d92ebd22461fa8890885f1afc2174221846a08824e6c4a32885272e0c6964893934e8ca53400982ca00224e2c10d28f923de07f88f689670c942594073895601ca00ec4870039270e074951693831564b4949bd8ab254f24ddc0e72e0526e63d99576936f53e484f49b58d7e5a524d9c4a32c1526c637e8fb6908f211c87649af8f6257da142c6d7050924be1f2892e935b124c9b849ab807a533a3fdc7810ff50066a62863b199a23fa004c10b0251001625c80091026029c002800f003122be2fa855f115d26a633991ce934b12e443149a1979a0ee41e28bc8933f105c812499d8ff2425418e93750d3e0e324cdc78d27a5265e378844b114a07bc100833f132e578a4ccc3cd1c85265e00b844b0aae16dc8a580af09a9264e3bf954293231bcc8774613809e0154309850d0c5225a44b889910bc225624c8c9711322264c4c4c5531311264e4c985e314d9264e53085ed1515264630984a3009e01544c584d3130e01ac0348021003e1f1c1d990c7079a52a409c898f1322177c4b4499194c226441fd8a28931f154c2e5857893171ac435b850e9313015402885cb0c371e342da4613809e014431589870c3626244cc8a7f14aa127c4c5916b126645344c98ee7131e06743098a649327015402881a51f16137c7c6498f94fe266402a804f00a23b9c0ce85dd0a9a3e4c53a498b809e01440d581a71dcd26260ec893e9307403c210903292fb19fc862480583c22012280c5090a021b320adc1c902b525e604680e90346208c6948cb31076211496d81890bf623fa4b9c59924a125b60ba8a7a92cf05e40ac815f0b564daa488d1af122118f638586070a9a127c2c5863d09cd026688480e101ba150c29e80990e2a4b9a4afc0172925256e1898b9e92af16249cc450b82fe142c99c4667806e199a4a9c19d029523c607488f0929f03a455a494987860f1456f49458216528a4a0c245120924f60be920691ff06b40ef48f9a62215fa47bc4f501b9236628292fa919f154c3c68a409197199445fc8f709cd22ee00b90bb0e8241ea451c0d90e42100490040d5802e1c843c984690cf25b8c06a822722b6471c0ab85b8912b1e6486e486381de542a3b3c17f0ae24ce236fc70111ca146c392461789321c0427345f18aae064229fc0170ece46dc8bb44b5805600bc0cb44b387920d5221dc4212ded0b1e07f9326856711fc21f41db8dee09a405782ae81af025c0cb4077837647ea03ac16b029501ce13780d7014101c6293851b19f901160a882b103ca0832021c0171389010600b90ba806b005c0288d44803b167498a802f08dd006e1b1947a803300f425c847d2409005e0ed8945003200d400d89ad0876007400b4019802e10ec00e80170e46006c21d803503b61f348bd89ab0812188431188f9136a23f44d840178032005c022804100860be40388a1b24865594552404387be00641dc825b002e304403989250f7a1d343b996d9111e42b4472889708460dcc5ea8a6914ce1c0c1634041806a254a00dc03500360f7c1f28a04803701040ed82772cda0bd400c83c5006a010c51787711bfa281400d8a350e064f2200dc07503b6006c114843b006a1f343f6917b081207248eb8fd48087010412b82f500320f140218073124a2a9450b857b131501ce00b8923125a42b444d838d08460c641b997508087095c00c83c50dc2005c02191690f7a0dcc4919751215a0c641c64043808200641e280170e9a1dcc3b88a9714ce0dcc5ea404180860f7c02040438086011433086e51146095c17a8019078a1b8401a87ad146a289438182c7279224243a48861096a5ce2020c043008a19843728019078a010403995f9143501ce02180450cc21b943a696d9111e19f48d38a1b13aa2aba020c2f500320f1438182c7279224243a696da806b00d4020898280e3076cbbc88bb1381010615980170082010c85383c903b601cc038807500ee50b417a894085670acc4fe893c856701c403b8789273a005c20287cd0a86010402190a700ea076c1e4966d00e650b44a7895b12da25e4033c3e52c3d006600c897c807f1e249ce401d8dd600643f68066802f007400b8949007e12cc52282b31382218c44a44b3807e005c4a480190fa2291c15989c310c6228c55342b383b601c403a801d062a00642f88616807f076c00e80170966252400c89e313c227444e787750e024f244d285f107aa0aca00bc4b303b6005c4e8801d14b21c0c00c8a5b0dbe252499982f912562394395852714a5005e0ed801d002e278428d807100ee12cc257853f129201cc0208043008a01d401f8fcd1e9a0cdc1c1902c807f076c00e801713c2146c380801913c61b7c0388077096612bc29f894927761b7c3ba87bd097a) (ReplayFast.packedGroup 6 0x6740d18ee69b872b4c76b8ad69b830f2c8734dbf958a07645924dbd9eda3ab46dd8f20814b5c8c0524dbb8ada12f45b04db1836202fa270c4e1097612dc76744e1a0da12f476944df9e12137c80844dd9e3e138426e8f189b0346f40cd8aeb1b622bcc5708ae311fa2b725b5c1ed141927d66be8b6b1b010a0611e823f1f79001623e800484f70a0413d89f496d7307c5fa8c2304b62db45b582f92eb136e694e85d4952352a45484daf8fde5502548c4db0f661d846d78db9167a2ebc57789710dce212c33f868704b235b41a08bad1756223c44686dd234e27545858dbb171242d45cf8a332c220c245488b789b770c643bb92610a962e7a6dccdaf1b6f4f7c8da8db596da36ce2f08ba49b632b048678ae69b5f136c6b887ef0fd22d0c57a8baf178635b484b8dae868f52a41939757068e390a6d7c97b0f0246c4aad964d22ae180c3038ad716222eec5cc80d516fd36b650296989b4317f45c84d778fd25502400c7b304b61c0cac5961a850b09641db8d6d10020a1226dc3251aee2d6c5a98da10fd21fbc5ae8b59064a35c459884db126e23946bb8b5b118652a45714da1864a2d445a983251aee2d6c8da8d9d8bc22d226ccc4450065136e3c0964d11e6556c57f86031592136c5a74d77864a2d4c19284529ae30c946bb8b312c020c946bb8b311ae21d841f48b5d237a2d445a985e30fd22d6a26dd61509b62d726bbcd771b320f7459e8d878bc62cea6bbc7611ae235dc6c387e9237936661ee8b449b0f0f741ef8afc918f1c1c4634d81966a2cf45a18b3916762d0429088b29afb2c246bdcb0b0bc22c026bbc3dd07c62d1a6bac77f167135c66b883e107ba2b1a6b8c32515920f9c59843bf92aa0efc4bf4d69877e096437097650719300617d8c009ac717f4b9e878113d624ca51bca3713a135860e184089abf280c89a4d4b84c6351632586f10d9914fe3b5853e90e309644384d438e3649e2143c86510de293c1439305058934fe370976a9a4709641df93b683fb498c8af41fb822a4aaa00bc04f002d016e0048829102a214c0fe81fb00b600340524d2189164d52059c111090202ca35ec6bd0d8e143a68dc6c30d76143a68cc097013a0bb262dc1030916543a53cc17518b5079e32f81e70ede154c53c4cff83c60b4c029848f0cbe43e4b4f8a0329b533f608d958099f3042ca66480b8f5a202a4c9c31d076a1dd44c94cf582ce05d42c64cf39dd606947aa4ce98e425c12631c02918c5334e0f4822c99832ccc5b883f516910fc61f88b4688df473c5e6846e9977020409c8a7c996f2e4c3068b9e995307340e880d90c4932963218fac98ff03f40424c51a1ba314263acad317f72d4c0c28b9e97e72fc45f98bfb1afa183c6c64c6d8cbe0842632ceab1d8a0cdc75a4c63804e0cba62ec053048e0212628d21d032d2fdea4a8483119d2fce5f9963d17ed2fce30a8bf2985b4d6483b4c25991a146c6344c238a4e14645bf4c1f975e2d9c28d8b7897f31e34b854bf580e233fc688407180e233e42908cf497e32fc430486050bfe35da5f8cbf117f217e45fa4bf18c0617f45f84c119e3a26ec7694c098c7618e483a4be7845e1a0c4ff4bd5a93208a255fc78106d918ce55f8632979b00bc018832e979317f43088c24957b17f46114abb9eb606947784a5d810601fc2ea46338c6629746c64ab985be44243664ab7864a0f2c4934ab59f86407c19b8f4095630c9c1054aaf8a9630b2556c31d076a0e32553c76f0aee10d40084aa58fd2473244fc89f2eb92a8eba7807f04964ce41ab4a9d9a2a4cf42a18a9780f20e0a48ac3e706361ec42a68147122a21ec94643ab865a062c1d544b18dfe096417d83e3076e52b442f92f9120e12c254ac77b063a5d8a547c3c504b24bca545c7891a7e46ccbc44a8981024922543c24d04a60d62542c6d50a4e5b7a541c6e3225d2a0618e898c94ff180c2fe8d7494fb5aec2bc4a7b87c644c484b92a084130d34104488384ca220a53cc48f085a114253bc1c924cd29d6044818694e7098cb674a6f8126548a4cec63f02ea4b42059c16b01650ef61de899c94db04440d8818894d30bec17a8c6281f3192c3b740c38e464eaa005c237269e2074061800b001a03e2533c17f0aea5432532c1110b0a254a073c0e72bde26ea531c1d125ca073a52dc24906a918f649c88c9235e117431e49398bfa24e43e785fd12725cd42f18a5b0f022d0a530c48509ea50da52fc5950c49296e33f93df0bfa24e452c88f319d92966382976090bf096437f82fb10be5682529c3df14a5295e1dc870305f21b4c9bc888f12565b6452ac74d2751294e1dc960894a3124c2a246718ce24312527c7b12c9d279602780fb13c929363c487a89497092c1c14a4987be2a5a523c789237929164ba9143227d290eb56952c94830d9c2c749f787fa27da51fc6f104ce0f24ae5820723ce52120d9c1110366061a51ec2bd138528e61b292b091671e0c22e87070c16127c2a688b309cd005e00b91c2946f005c6324a35802e2ada519c01720e128be00b9528945b005cb5c4a29802e4e0a513c0172aa5289600b909a9443005ca744195802e065250ec0172835286e00b922e9433005c916468d802e1a3250bc01725dd284e00b90a8941f005c9364a0d802e471a505c0172391282600b91b6940f005c8554a05802e456a501c0172295))) (q (ReplayFast.packedGroup 6 0x3ece188915107ad3e7670390169cab39547cf4f938f42505c0db4e15818e189a20ac4151c2927d63c487a12cfd10c66a8912480470214a72869500460cbc07c40c78f425c5c2e985d10f120ecc0638f930f4e31747ce81c9080a1f741e8833108612436342808488631e848de85bb086219e44fa8723237a0c4429d819b1afa243417b8d8093eb1c8c4fa4f9d818e1e843c487e10d621b043e08f8c9f27031c3c487a10e463e4c0e587e123661b04bcc91951f193e4e03d80c70e461e84b8b853b0f1246f42e887b72f363e4c20287dd06220f5c08380b9005600a404994fd295e1bb426b4f938ba61e243db8f889f1b580c1eb40c78f121e848de97170ba617447c6804f28b6072c3f086b10d82031c04280432875031e3d0971723661e243f086c10d6246f4a2d804f0e4603f406382af2f32197c10085b70af93e363d08f8d1f261e842028f9c9f1b174c3d087891f193e76a0b83d49f2755040db4f8d8f6e1f840e68f8b8d764db27c4d36d03993e1625191749eef128c37984d29d335e5c266484d899e00ac253884c9c6f3a6471b4f6f894e02827b6c3252de53d9ebaa819703a13d8e1ec917126ee494478782f912923d867ff81a91ed1133635986c309993d7e35986c309a93d5655883569293252457b83c1165936665018d991cd53d363b58c509d5327c47544dcda7e20eac6e64ab195620d727a3c39b07ad06de18981b7173d3d06601828316c93cf617c93769d7f1edc86e8ebf2c4928063b5876914013cee51083569e6301bc03585d49e57043ca3c4f2982fe4c3a792cacf15a617b456c4e6f9cde06a40ce8f9c9d073a0c2674e69853e39a2791c3c316b53c2e7858ac29e43142c1a48ea49e33094463f4b27962e2c9c57d8b192aca2cb2787cad9158a5c245634f0b95b21f445624f0795962b442f08ad29a3750c468d4ef59596149c5694ee795a22b4c2f18ad891672aac45983c31631088e05780b104453b961a982ae9dbb2d7c7304ecf82a23b3c7624ddd9bba47aa76cc64b0aea3b143304ed3851e0a843664ecf8d661b141584ec582fe441c98c850a9d7f10140c84eb5812204540cb4eb38d6e495a756c6b12cf93aae3db817b26d92d7e3918c1f184614845af42a5890e11c2148c29105493aa62b784ce9d4b05fc8f54e9b8122532274cc4210832409a74bc6f709a5026e04d80e29d2b53d40ea4e418842105c8034d5384a2566a651c6ff1aa5029604680a499433e6c7208f0490bb32842908ca2854f0a9c42e4e918d6e57ca744c2f9184939ae01985b7086520967449027082640820b7c16f104938867358e209a131b4c9dd8d018eea4ea2459cb571a1234044598d0e9d1f0a5c1884e8b8dda5662744c417083a4102656ccad034206747b54cad9f2e069c7aa4cab8e4632b42908caa9d0f4cf4ad44e3b81ea38ea62fc2f918bd3a161d2876e9d0712444ca4e7f8b2a19e21b0c361204e3e141b28fe086c339fc7bb83611ec539fe1b183691fb539e6a39862328b5193e327846c9b171ae4ba24a01824a2802327c64f1b1537e607d808f1bf24bea73ac1ad1db939867309021083e3fba5e3c2f9178d389607a8e249ce30b341884e6f9eaa068c7b84e6d833a069c0d48fa8900b3d547b38f211ebe20147b04e6b8842106479c4e2d82da38b2733c3970edd39960d4814c9cc70be40984e61883a10847fd44c581ee131272fc0530486021272ecf29033a3c8272dcf09034a3dca72ac19d1ee530b631d864320310276204809d0331278e4f18f17034a3e22604cc091859393699189a285370a6caff4061a002405c7f9900d1e6e3b0c7cf89c501e612e4030490d921a3cd2725c1810ba227fa63fc04f18fd26967cf8ec3134a40326e3c053010908760f0821c85770aec6e381ab034e3b72724c771230929f62be8a7d2a260212723c7f114731e24b13490d9fde3dbc51c8fd2836b06d44864e4183623dba71ecf09260a3b0a124c249049e0d7271dc0ef01ee3b0271cca05216138de7f784172005039e31a80e69c6706940d48f069c633d9c20b8f6a9c5f3c740d28f8e9beb37d476c81a91db538b60b981671e4538ae02780fb010938a66e28cf29c4f19048314e2581d203dc7824e238c7e58aa710cf2f082e3cca70fcf371ee63b0c05280871e1126e63c389b88e5f1f8c5ff86268e5b1cbc34b872c9bf737ec70dc641202d37ee7848f371ee603a40d28dfa9c33405c3208e119e123cdc4788f9e98070bec17c8c029c1f123c21484830cfa11b24cac9950a891b1e35a86c709a52ffe38e9717251529a653482f917fd383606881069bef3cfc7be8ec71bee3c3a705c2f3083e468a704cfad033a3e3a703c421207138063db871729f2289a137c26f23b20baa612c72318be30946304dfb82da442c0974431a43211ac218857c9bf3585c06f49fb809227ea6fbc087014937d60d681a51e49269e17d82f9134d37ce0818544813b02741754df18bc62ea26f7c6e92de9379e501868c9bcb180c2fc8ba89bc718d43208e989bc3244c95780129bbf00f49024ddd8692142a28cc0f30fee18bc65988132a0214640534dd99fba08dc7f94dd7866a0ce47df4dd5ab82431c37780929ba7090c1144dcda4be00ca3c9c7930b69372e5728b49050a2cca6e4d2c316320edc56f4dc79eb2069477742bb8342067c0ce8ee480170aec0054dc5833e) (q (ReplayFast.packedGroup 6 0x4aea237c00d0f6e092492888530f4e11ba429c04f26d2023c500446f8f420a443ed80c7236a0034313822124a217441ed8d1b08dd092611085d30ba20a443ed80c7001a189c251871d0f421edc754876b0eda3a5c42992bb17fe217412482cb0d9a1bbc3d38f5490bb38343d3835d049a53ac69b808490a71e9c00687b705221f6c0638ea90ed6494411085d30ba20f6c31387a1236a11bc78c885317fe4d9c782485387b646d41c289df15fe3b74787446f89461c74287846f070a277c57f80d11e1d11be3db8bff08de4d9c33e82111e2d205e38e89df22a60c42110c2910fb6031c00686270e3a1e848da87b7101a3aa440b87a124a21e9c19887b71d52174c2e891b50abe1c8c1ac8a870442170c71583d701a2277c5e38dfa902f128c38e83d507b2277c37b90f11cf2346a406c4a30e3a1edc3b5839707ae20169a08bfe852300344fa40a5ab7e2a843f040618dee0ac2021c6b12d8100363d08789237a174c2e88623018e46d43db8723014a150c00680430aea15c42668d8b099e39743b78ec51d4a39e46128d3905560a42021c00d014a1e843c491bd0ba6174431180c70e46010c3ee840526961e9c39185d10a86174c3d08805101a0d741ab824d15620214a70844b134e0182406c7a70f423c12402c5d30ba231743d387a1236a1c8c402909d06ba53ac12684d6900b17443d387230a861e8473091a315563c8c42e40438f421e24b4887e1254a010c04287a7049a0d74a8a8f04843f36046e480c2801b1c8c2e88623014a150c2e98789018e1edc0068575099a3772006c7230ba2188c05285430f421e248de85d30336031c8da87b7043e1f740e481cb080a0f5c1ea87a718ba08849a5800c84430a8c14a83590ed6132c538400daa921e9c84e8331055617443c4855f095e1e843db87231c763aa43b58329001a0a9434a806d1b31087e3c491bd0ba617448da87b72d221f8402180850d821aec1268f8d03b6037c7c440a58ba61e243db87232f364db43d3821f0f42031c7ce80e500d201ec3c491bd0ba6188c2af8723039a101411089e702020c4413b80a50aea133a052cdf7083a3d147898f831f4e029476542218e465e6c3d387890f4246d43db82210a163a9440280b10521201676782919d5e136a110c7a700f61e8414880b1044219f47aa8f04844302b4058872300d21e841529799114a3c141ab820304410a463d380e500f61e842af85bb020e145c148867d100a3d5413b8e0b1c3d20168d18dc90dee0ac40a881e527e50a468da87232f32468c459909d06ae573c26d42218652366210fc5d30f121edc391979b26da1edc3c487230f42031cbcd8f210f4e3e74072806900f646f42e985d10c46066c8da855f095e07343ee840507ae0f5437b80b10662427434a821f13ce0a3475486cd21ee30aa10fc00d14e64c5c157400d8cc609dc71687890f6e10bc1488805001a0bf405488171cc502a611c8fa2801b0884731881705f200349348f3e801b208c414880d102a214c10f92c7001a02a475848179f6a3cbc75d81e1102e274a731cfcf1df6398c75c42219f460d9432d8221021604447934fa388423f52402c805084237da7cec07b0ba61e2400b81cb01f63c769a187e08017405c7f390391f1e002c78e40eb86ca0da47f6400b81d605a40054f9b86723ef2655c3752a4906c67898f8303623e9a612c101223e01b4021407180e2309465582f9076a40027ccc7c515313e4e16a90cc9e83382c8d1841d1fe53cd63b589f106aa04e278bcdc912c636fa782cdc923453b767058e549d831c8c29d8edc9d5f573c8d14e5da3d60d142854e198202010a70ac02b2e4d384613d8ac0818f1e840638dcb8f8a06da6decdbd1f56069c7ae4dbd83424852650c19f1e2d031e06387890f421edc0bf8ddd0d66317e3e081b691e33c1479a8f9b201615b44784c059e6e15b48064bd597aa034497d8c0509c20bec5724c05850636f472e8b61033a15b47cc4bd595a22b3c2f28aca94d30a74ae040d194d23bcc0d28f5c818f031c3d0872314ba42cc0688317053e3282068c0c7180a1c8c85987890f423844b3f871d14ba2a643e0919524a21bd49d28c5f01a21414bce82e117a9034605d8723296a136406882fb1f6d317e3e086f50176465439194b50e3a317c2828dcb05c25e726e5c7c10dea47f4b548dca98bf317c77a4e11980a189a679c2f91d79317e2be8a690f4e10847d14c05818e1e243d08723237a29748598315018e42cc39187a12e2e14ec3c491bd0f4e2a643e091950dea4e9405d8cf3180a317c7034cf38e4614ec1418f4116c2177c5b34ca18f822a62534c19f033a3ba22beccf3033e067476f437d8e46301460185e114d103467608ca105064c1478240c78ba617442be804f018e03f402140c78ba21e8439194331c2a15f427c80c71f264944a5b804f0f121e84b3f85d30ba238448a880d107a202141bf8f9d06fa190463a8eae9c2338441eb91fd07a138462e987890f6e0e5c2b794b71e820e1418992a71b9650447ce4dcb9dea395427089f88afb1e2406387a11c2a59fc7c985d10e4638449aa95c106223ecc8a882cf00e60b2c3e0919513160154241857d14e216dc0f681ef09c2372a708c7a1018e49447c9855f1c2254dc7db82fb1c3138467db82fb1cb63b0c79b8f9f1c2203b42f08ad09f6f2bb457785e115c9) (ReplayFast.packedGroup 6 0x15be859978282bb073c792409d8f121edc0bd815d005e047c08e809c88df00340e787a10e46370a233ce332b923dc2219c4051ec5105652e90b306290d2e6a892c882a31e84006807123ba1c8c86892230d7e1ac426a8433136901c600687a1082a4772006c7a10e460034038817f022a05441a5930f027220ac2b880910f12174423393532e2e0642233c4cd2b7e48d43f081c32ce50d2e0a8807102fe0d2c53385d50922133a1a5c7b70f420034038878902a215d42b88f5f00861dbc3f083a5284d088e91a819282a30034038811502fe1edc3c48151012204e4a06958f1cba3b14259819682a301c4006817f261e1c8c0a887b70f420034038878908de0d2c37c82230fba0454233864d136d11be3e087c50d663c82233c071001a088c1a585d10e461a5412687dd0f4e054408a817f0f6e1be42338f35136d119e006822302a23d1a1a5c00d0446070c03885710f121edc39780f885573e3c7f383652071088e3c487a108cd0546038817f0f421c8c3d382230fba0aac0a886b30d8a5e6c6d1978b2f3e0aba0a8c7a1001a01c439182230556070c2e885710f1205fc3db876f074a0d2c790815122f20944afa8085060610221a5c34b049a4c6a155c7dd001a01c408a87b70c961bc44db42238f4e17443c487b723661f8435886c11db22a2c8bc943a8423123424194db0a1d08067b981a7201106663ed8e84813b03e4ade40718f1200343d087b70e4601c4248809d26a65c5c38e87e1033206042ea89f104010666006809d0f421c8c038849126a65c5c3c4871d0fc237cc26494210f6e066433082010c9a27c452e869483331e2424893530e3a1f84b8b81031be613242e1824d033108066f984c926a20e9c5f24199a48a02448638c9b17b63afa04ec7a10e4601c404e90b32f061c74b8b94b5001a064c3c487e107360aaa04ec7a1001a088c04e89df0325029625e8ec2813b088c0068193014a02743d0800d0f1201c4111967f0f4e0e6c92382110e460c44a9894b90401027603880a50e461a3cad48789001a1edc32590dd0cfa1e84111967f0fba54c431384ef08de277c0cc809d00523812237c7b70fba54c4a5c81930e461a3cad4864b07360e9c366865d040110ce225979884471e9c0388789001a1e843918623038614ec99e87e11516112c02142019c224ddc17c8e5a814b1e9c0388491001a1e843918201014a4d54082825104460c52052c7230f42003403884910f4e0804313871d09e613bc0528151049a064c4ef911d262e5e72052c0710e461e8400684910f4e08043c480a484031e243db8623038614ec2a19407267a46cc3f08a8b236a01a4bcd8ead2a6a229484e820121ba36640c683d4814b4914b3f407180e211bc00687890f6e1c8c24a80a50baa502c110d0dd255502963c4800d0f6e27c486e846f255601c623787a70f1200343d087b70e46188c0e191bd23661f8415286bb21ba01c47988a5d2166447c545859b0d761afc04880a52a2a197c100803308661db491b8196814b4c94151931311de4902038c00d08de070c3d080712b1e1e243f086bf23661c8c8ba97990b3501c62e987890f4200340e187e10d76188c8d987a7237a11bc24a87b70e463094110856f014a19141ab923700e238da322d30905464904bcc4221a64a10ec1108417201115f6ab8855c88df11bc3c487a12cfe00343db8723092a15f42ea940b21ba064c1d29295262515f62be846f0f1200343db86451d521cbe1d281928c8b15f4237800d0f42064c1cd8dca8afb27d4237c46f001a1e840e187891e3911be3c487a1001a070c233c7e1082b1ac462f43bf899e1bcc8ca84d3094a11421d1d5cf15c60f145ad42ab954a51e2148c6f7052a1b32124c4a32a59088e3db8da3062e4d9c31342219c163fca0d8c4171fe5031e2ae80f8801b031c00687a1015b46d4a3c40738dee008e3e09478801b0a443ed80c7001a189c251871d0f421edc39185d1004601cc27984f90a6202b426481b1026a0884391943284433b642ba85d1044201b4029979c84434d44049922b04ca39aa0d8c7b72af6174c2e887a1236a04e48f580211c321b143d094151c960bac20a8f0a815b15d42e985d11d063d7c35c86ef23d6441c2858f6f064e39ac62e806d2f3901ce2ba85d30ba2128c38e87b7099e13341118d8b1f0a52dc8f591070a16143c193805521f6092470c82eb0159008e14887db018e003431387a1044213cc27c802324a20aac29884a30e3a46d43db83a30ed620341948327064a2ffc03993671b32250c49f83bf03610e8e2e985d10e4611bc7b7872318ba2a1c233867921ea1b32011c00d018e189c11084f909e60a443ed85310f420aac3d38022855714c4251871d0f6e13244f88093218e43c440240238e3a174c2e887a118ba19e439191b50946494415587b70746277c011846f05d6368c1289367062d008e3b5876d26ce008c6e49518874749443d091b50f6e1c8c3978f0b2ad60e8c1d7846f8d721b142b78e8287471c74391876b065a0e8c8a988171ede15f44d38d9885570f541ec86f721e20aac233c6451401092603d86851c2a431a056c9fd0d2a02b42338a268443174c2e882910fb6031c006862709461c743d091b50f6e0884124846f066249444298d1b0a1e015470c80d11c4a21745ff82b726ce26847898f451f4e3934a43485d9432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f841cb819317a90efe2e58a988247033c3d091b48143172ca3c87a100161e342e585cd0e461ed48ca8cc9236a1f04b0e8df30a8a14ec35886b70d725e644e0806901fe048c2348679220202840f4839705da483a050c09d03260284510429181260a421d0c5cb0b3218ac27c840d073f0aec1becacf03b72b442ef8ad281cf46d42f28b6681bf1f746378c3918e5002e3d385cb28f21e843da8cc901be002a056c6b10f8101ce5af880d20ed002e00587a10e4601cc2e691b51be653cc05691952c3a2d7c7038e1b11e1033e2e5947880e7172c0678a990f4201cc66487b501bf1e34a8140cf8b9601cc06f878d019e05fc95c813b0232198206fc5cb0f6a1e34a8180cfaf2e3d7a039c5cb00e502b630f850d0b3a073a039c07303b6033c05687a10d9101ce0738a99015a173442686c71d324d7426780e703b61e840058073009e3e341ec81cb038a037a073c0ad0f42076c3e086f50c8a133c36480cd01cd076e3d089e7015b1e84477872303b6033c05694b483b7187c391837c804707342cc81d280171e8400581db296e0aa42e5802283b722240ed855f001606e43d081bf033610ec39741db80161e8404b804f03b6033ca3c87b50b9a173c3c687c1010a317435990dd049a0e7c0cb41db80161e840df8723116651e432284cf0b9a173c3e086b10d721bd407395e718ba0ba206fc78d03b60d643b692ff1441002e2e587a11e52002c310953b22ca0e6c35880df264a1f0421940df8f42002c31091650d821ac4a9d92230e4617343e08cc701be3d1a1cfc7b9031a0e841cf8a3516d64c4a005c7230f42002c30f837da8f2048e3da91950f8246d435886b30d6e1ae428885150e6e11a4bcc400b8f42246c00581bd123a16744fa819b06fa1914270812286fb048c0a6c4af1531048e23786f91369039e1be8b5f202d002e79487a1140207541cd800b264a02442198197024627c2005c91b020e28042e785cd1e521e840cd858101ce1f041df8c5d0d621ae400582eb1d120532073c1d50736066c2c0814d102e09dc0734a0192361e842c889e713eb4c94a3c89f18f6a1f04359931293cf041c36449b5a02e137c71e40e785f2039a0a6d01d1ee63b0c79b8cf9189a0532073ce2d01ce4ffc21081311d8d039e80e8f0901ce3b0a4d3d0091ee60d8c7f949a1837606c621d81b12011205e0cd83d3066226844d388172079269e7b9894b1e6d2686198819b038610ec710894b1c61246e3d088ef8e4602b429d48b381fe5e0a444c5cb1e51214e30f850c90571ee49374817902e0bec4158607157920ae61d85df185d205e17d8c41179230d2406c63517662de43088b9e900b023453647dd8fba177c2f68c868fbb32042f38c8e8e5f3fcc79b900914763dca37cd3ff08424c1476346c9a8f246543e086f30dea587405d84e116c22d9c2ef8b648d6b177c582466186a63c8491a86b50d925eb2148c291218d197653f8d948c8b465424683bf2c39170e7208ff1083240a2265c43500220b9416f84ca8b3744cc89b8a8c8adf1ac435c82e889bb54fc0e7441586060c040424347868e2ecc6f28b9c868f32dc6f28da0865f0d741a3835683d7538c19781eb0559088668585e91a2501c636886d715e100363d0800d21a201c210fc0ff23fd01c603887a1001a1edc391878923be477435d856f043e540c0bf85d11849087e39187a1001a01c426e856f2af6477c91182a5082a477c391933523ba087c2ba804327f608845af8e2e8adf01c400687a10ade1374abd9223054a166c8ee87b70f121aec6fc87230ba2441c9a98221255603422cdc07102fe12542ea456f80e200343d091dd0d761e243db9503001a1e848ee80710aea010c3d3800d0f42477435d878900e205fc3db8ddd1d81137603887a1001a4fe493584050f1213746fc8eb5039d137600687a123ba01c49fc817f0e4613742b7859b1056010a2cdc7230a7613722b7c1cf267a005a26ec00d0f42477435887c1268606da038c07102f61e8400687b70f123e2c8ee42ab835a06a4774422188de3b5c5f64071801a1e848ee86bb21a201c43c48df905561edc110872301a2370a237c4dd20de3c7a219c3d707aa0a8c1ac42ab8f4200349a2807121a2516c0e791dd0d7649ac20287890f6e0244aec400b8556002a216c0ef014d087e7c991db219905be55c907c82bb0e6c7a040f181e203cc80b4151923605bc7be409d91120f52038c7a70f420034868815100e2477404e835d0e46488c24a824d0d2a197c0ae91df040e0c4476041dbacca10b4990407180e21e8400691df03b643448ee81510f1249ac35d809d1d5642cc0708dc11e8e034423740718f4200340ed926b00e210148da83d683b71c8c3d0800d21a247740a8809d00e2057424686c10d62488c8ef8db901bd038e36986d516dd037e1578205040e1a52063c6d31fa24ea204ec7a1001a434404e807102a21c8c8ee815d091a477c6dc409d801a1e843c480c70fc6031c00687a123ba1b04358809d0562477c3c49223043d031e038800d0f42477436086b1013a0ac4552926b07b610ca04ec7230f42003486891dd02a201c40ae809d216649ac86891df018e037c01595bd0cbe076c1e840c78f121edc1cb840501c600ac01380c72b79057635f86b10ade134204ec7a1001a47740a886b124d6477c04e87c1198e05741ea8f3d1c51) (ReplayFast.packedGroup 6 0x44d45bc87210e322c2c4d88bac852706dca3c8bb10f720f141e18aef173e2ecc5928b93068e1dfc14995cb0a9a2de40c1849f11ae5cba1cac49f11ae5a921b3c1fd06ce1d2c3f883470cba18941c4c7130f7251e40db8def263a454c222844904e6286c4d98a0729aa2a9a1b3c1fd06ce0e2431a85db0c52178c1e283c315da18f4591438986ce178c0db8b9106ce0f0c1e287f103fa178c3dc94791be22bb4591826724620e241ed8b770cfe2e8c4f68213167627dc9bb84010e2a0c14aa2936905d50d9e5cd8ba7178a0e542a681fd036e0d9c3f885db0c4a18a475b84a328f22f043b28b2d07822bdc89a84f7168a3e146b18bb68ecb0e14adb8aff05f218f4188863f203518f6ae581c32461176e31f9078872b2f141b381fd1d6e1534a3c81b70d0e2edc1ca8b2d1ac62d121cac38917020e541ed83ed2afe4dda1cac49f0efe153449c87fd0c7a17745de81830f1621721c4c3250f7237bc98e8293088a112450d951b13650a4e3758def263a58c42228449052609a451085db06b50d9e53f83891b0907f61b388ff06ce18d41b381fd136a1d2c3f88b9b174e1a1c2a68395178a2edc59683e30efe1de4b3d465d8c7e414a1cacbc507c61dfc3e78933212a0f8ca3c81b7072a2bdc6b68b44872b1ba41ca80af01622d1488d8e7d04aa2c4c1829229055a16dc1028a2c83fb0d9c4da8b9b03fa0e262fc865c83fb26d45d381fd0fe20d9c4da8bc517362aac1f19479036e573c37b8395015e0e2425187131bde11142248a210bb615e41ad8765054d176e09a81370066213491443898efe0e221cac77f2c620e265c0863d0cfe2ef20fec367136a2e6c5d38eb7178a51e41f18aab0efe1f3c49a854d036e573c5a2909d063e2edc1ca86470712176c48b89c11782058c33f8bbd0c7a2e049b381fd270d270632386d1210926d61b385e316a2178c5d485e307721d2c3f88b9107c60ee42f1860322fe24cc34387f9124a2e823a5c63f20a90d9e5d88bb316a659c45cf8b930e960f8c3bf860d22fe24d449988c50ff233d449283670fe2264e3438baa86cf0f8c8229057081a189426c83668ff7514c4914367a0ae0f8c822908f0392072c7c18f1328ba03a44a7877f293a4bd41b387fa92a70ee45a9493d97262c945a98993176524767a49029066e3f2239dc7350e75143e389852f0a1e2a4a48dd6591765240658d85e1164523fe2298b5a91e3308c5b648ef93f20bd4465c5e115d90cfe26987350d990a1e4d7828683e724d443a8937146207cc32c96ef067d026607f80988e771cec36641a59eae069477648b38bc634c2287cff90a1d22a68d588a88a1b013c02a850c91131fa44ef484f98e23594ab28cd8860f0c1c1848084909b0c2c1868084815b02b43f048178bbe17b46c94767880a54ea050c0a11ad5048e0ea839b039d0336066927a819f048c9ef80ce8e6f1e84549464587be5b621cfc37f01090a3602881ce8247002c5d785cb00165092050c5e31ab5002e050800b0b9a1c8c325864d22f102862e5828d019e5cac146800b019e1ed42e6878d0b9e048c2c885990c3e440405092131e320e7a146c5cb019e002c146829f0f421f02146c0cf0f6a048c2cb95030b320a3400587230b0241ec18885cd056e1e8478c91b514d22d7c71787368247172c067800b051a048c53487a10c8a1d9a27dc4fb09a51f7e33b930313751d9e27083a116cd17ce2f98e6707a9164e81c841720c513ee25295dc8743190431a9076851b002c391849126aa4fec25180cf0f6a1bcc14684fb1cd239c2146c723001612449fd935509460a3406786f30ece54243da87df0b2616442cb84f722020284366839d0741164e391800b09224fec9aa84a3019e164c082804100da015485883148fbf187c0ea47678f6a1f7c165c2cb05ae1b322c9d07b2d324a72146c723001612449aa93fb0b26167c2cc859d019e1ed43b7936b13ae164c3da859f0ede128c2cc859d0ece1bccb718311051a0f3c1e684f118a2008a3b3c7670fbf0c441e6840b0f6e46ec3eb8e688ecf0b5485842bda1220ae415e8efe8e6f3d44608884f1f1d1cbe04680188e0f03fca5a41e983d2483a37ccdc5157606a473a466182221982364c4a32e510e3e18c84db1ae20e3a0d3c5ff034d0aae155971c8d8f13e445945ff8bfe2ecc30a8b9e8bff17fc3048ba881e703a447f400581e6001200cc0f700310a6e39c829a8d8303bc9cc46b782ea2992258c6d50961199e08b893c8cc3059c4a9424b8da65b82104c24b041114463af8766899f12a44e0446f8daa1c9221dc70326f100060b580008867187cb5343bf8e0e232a1bec0ef0ccd0aa61f28900834f2b4456d85fd15a501ceb2981ab034e3b7a005c5cb0f1a002c3d094790f6a3324a81400b80e61e8400584332b1e0aa43e083be8017172c0918a9902461e8400580730f1a173c3da8cc929e60df4b6e80d086fb172c005837c886746d406740cb8c6a541a039c1230b9601cc54c40a19056064a039c7a10142172c39187c1232a1adc03980cb244e5e6436440cb80161e843e08073014216544c587b5199244048dd86130b96191435b89c108660cb419580cb006510ce00591bb0c26172c04e8a210197032c36440738f42028409184330f821ac43c687df00e510ce3c687a10f821bd435880a10b96191466487b50246002c2cc862b2202)) (q (ReplayFast.packedGroup 6 0x25c45d98b530c4a2e7c69f85e916162d9c1838736865f2ec45d98b9312e217dc5d7890312661fe431281b709460cbc5d59651124918f65d8828d0c7a0a343128b9f178e4ba231ecbb117262ecc2fb8baf120624cc3fc8a2d0c7a4ccc5924a2d8bee2ecc5c98bb1175e240c49987f916a610dc5928b9f0bd22d9c84e8a2c97bb1e1c18f8916978f17442e98bc70e6d2f6e38a83052b052f561e692b69793084cbb948a18dfe4a62426d12d1146014c183468d8a2e3dda197c44b0d190a36146800d061745ec5d7428d8b7622845c98347173e0c2c14690b314ba2e242f38bb127be2ecc3bf8baf062a1bfc8528e1d02864572146c5bb0ba6174414693df17661dfc1798baf0dfe387449b893510de23148c3814303a2073c85283db017a0c4458592c90be90a365d9877f12e20bcc0cd8bb1065e0a341838aef2ca22c2c370875704ae1c34143c3ed126e4e2c3a48286865f2ecc5d8854d0efe25bc4b582f303362ebc37f86d3120624dc49a88e5118a1cac8c3858b01ee11e40a1816703a2073c956823328bd0c2e5c98b9f1142060c18590b314ba2e24794832f0bce4f7c5d8432f97661dfc5d783170bce2ec419785f5a6620f345a9430b83062e4c5cf854d17661dfc1a3897111420bcc0cd85d30ba20c2c426830715de2c2c3ab82570e1a0fb449b8933229a17749ef869d0d4e5944143430b83062e4c5cf8bb311420bcc2fa8baf17621bfc3699453120e1c9a146c30b109a31fc1464bc7a322213253dc99f208922861a387a111410cbe37f83e314f644cc5928933212a48ec5779541079e1e941974b6b924a2eaa450c7a723d117d63dd8bb317261dfc0c1855f0b76066c5d786ff068e2e7c3e5854d28a624d44998907118a45348c3858b0bba115c34e8497093e126c5bc85f52dc6228458588452c36059c2624ad18c6647a2158c2b10dee06da567ce9503a52a3e3b68aba803b1e2c00e40c9a2260322516ceb7145a2eca500ca8f204610847ff46318c62280255ec19f2609201e40386e721ad205e2db85788143205c0504abb94360ec2553c76b0ed22a9a558c08100f2150a552c2512b511a2e1db946c8d131a2c344808483cb0794bc84aa1a43243dca474a938c7e3eba47bc8f70056512a547c41f083a3fc2545ca8b03423c52545cfa903563bc2536ca6d1cda3d6c0d78f58950704143a08a508243043409095ec95035db48008413201129fe82b841f203929b60d0819d1f0d299640293d7297d28ee66692da945b2ec45c98b53167a2ebc5cf8bab0a9a1dfc18f89030c8e1dc490147438e864fea513c49f2785280631f901893f318fc76a49f58ebe15da478cb5f11e123fe31a88fe93e31dfc3c08b38936b1b4c36b8af68ac31584b9a490182064c22217c78b085d157631f855c84eb190476840938d9a024c13a455d8c82417a061c0c30d661f1c3b4876b0ec61d7455394788a7318fc75040c38a722ecc06185390aba4cc43e386e715de240455b88ee920314e406193b9030624045cf8b930dfe153470e860d126645342ee849b16cd24063e386e7175d157699887c710961bcc2ae45418dfe15042ee428385f60a0a477cbaf164a2176ab48b3c8abb2d4c5d98baf16ce12c457745398186390c3da89b5140221743e386f50de623bc1c4853906ce27e45448901156e4dfcac3930f006200b4923855d0f32537a480c9f513e123be3e386f30dea1ae431489ed11de27d44fb8b8e91df4ad41c28a2d2bfa0c449bb890111de289c7fe4a2d8386563c3208901144e3b248268f43208636ec20c90471a423ff2513c9f1078217ac5724a018f8e4cc43738a01144e18fc4fc4a278f8e1b9c35c93b91c8618945138ab7214628641d781cb0aee15e4196848302722a244c549f98a720d1c4fc4a27831a062c3e386e7277218940e181c117a64fc401985b7237215e44c58a8921d128063e386e726622fc431485390c7e27e620f841d06ce406462c903a93ef2ba459b8b1f2ad22e2a4fac5bd2dd127c6ab38b1e93db2adc0e18bd293cf0c741da9490936b030c3e393b926621b9c4da8b5d1b3a34346828cf7182e1bfcb8a8527226e2a0a4dac0c30f8e1b9c99893b9136a27065d485e116e126d64da89c113af17845b149c19ae634ac2588c30936b0f8c3bf86030f9e24cc84a89b50bc22b946b68b32936b2d945d284b115d926ce3d98a8091ff18fc83248d7af32294221ecbdf17c610f45ee485d9096030a3b2c77327511cd636986ff151d19763708a8e8bb70f8c8bf8933212a1fe46b4439f87020e7a1b3c63506cd14e631a865c8a6f14e429b80848b8f099401944458c7e419a1c4c6350bb50d9e31f864120e50a4e0ff974e83fb4a748f940c385260d9c0fe9479036e58fc1c487f1088a0d1c061862920ad030e5778baf0186100448d9044888b11141a39056888b1bdc133905502ea12bc3dc86290c4a140426c91531e2613dc28180e920a24d0c82585c7015e161c5038f83037a0eba1c4d63f036e0a4c0fe8445071217dc71a8632871307f414981b706ce58fc5d8844517662e4c577877f0dc20e243438b7917561c2c3b8938a888b1ee4133931d0c66189482990570e4612bc613904f0e861cd439d932f1d650a4e1b381fd036e0a4c5d883c507862bbc5cf8bb3164a2e4c1a38baf2b9628fc2a6890303062eac49b893311ca45342ee8497093e) (q (ReplayFast.packedGroup 6 0x30e62108ff4986b49e4878840a94734b8c31c8a3898631ee4b19400180920002617c155070530ae08082d72b8d309e2e785cd01092aa61f4878115524eca486c6831219309624185b48667375c79683331e712f1e0878bc69847190c059415384ca283209fc141027e4ae40a9464f8912193a60bd3f126b52fb62428542979f2fe4a3c4bc784ce1bd47568eb30d992a5e03d8a96808b1bdc0224abb830217524cbc7850e12265a52bc3d11095290638a83050fde560a4f6c3cd13d907ce3bc81f29473190c8274a3585e61cb2454c3f911525b622a0c54d0a81289e1f68bce93db5a649f88a0493d702f475e49998f061e1c677499784360f9418d837510fd256e3c388ea927b0f94384926492371c6c17648ef87c62a5246dd39f0e56028c24b96ea8fcb5bb4b0d460ba53a0102291c25b07be33ca1c8c39f0f510c2e0bc936c85ef15243d9831d0ef64b7a146c88f0c8907b61098882819b1c6c066405d851a0174311871d03da4f945a941ed8c465c64311830b167a07b45d68a39080e2c2c17c966f0af507b63c7962912362c2a02ecb93051a017420287cd080a23bc5d78b7905ee2eb45d886d3173e182c24f854d0f6210144b887890722179c5c48b3d0a461dd43b88b2517560c94b1d8abb1436060c0c685dd0b6e236c10191a7178e07b2291c45d0f061ef44958929234e2314ae18a4122410bde5bc8b9f17622ebc202819b167a0e4417b87710a3f19f45d542f78f0e182c369849f0a9a1ec44b7896b0cfa2eac32387bd05ee24a44918b0b122e235418c85dd03064a6a17bc3e505f21c040638dfd0a3e148c1bc8377255901765bc8b93051a2d4c02e867f175a0bdc3e6405d96a62de45c9828d127a2eb417b88ef00b90bde203895a80bb2ebc49e8b5317622e4c02e8b890ee658d202ec28d0f1259bc5d886d316f22e4c5d6845d0f0619243db805d173e15340db87e5164a2cf41ee918505ee1dc42aa8bab08e64e0481f495b961623f459e493d975e2d4c146893d080e2c2c48d895b173e2de424f8baf05f2096c38087b3236a2d9c60f86d50cfa1ca4b968baa92b71fa4146491b92362ec249ec28d23661fa45cf8b5317262ec433e8b3d1c922eaa48dc3df14ad23be3f488a18f1202b23fdc30523025ad4aaf94f3218a3a422edc90b2b7111be3778bec872358dc9189650860f0dd493942f7954e1dbc2bc85770692486481f428d85ee4f7c14642f7860e0a345d98b930efe25c402e8baf0dfe0e441e595b716160d1c3e587fb126e2bbc43788e50dae0bdc39583ed234a02f428b83cb277248f44f6952f183d0e461468baf17661bfc1838b93164a0d1c5cf83910efe1f2c499854d0f5e2cf44f5899917550e464778aee860f2ecc5a98307051a0e441f18b930efe0d1c3e78933212a36bc5778d6d16790e465a98b25063a0c1c5d98b930efe1ebc1f196390eb22e7c2a6898d13250c1e5a9828d17262ecc0cd8baf060e0d1c5cf854d29520e44577430796a62c9418e8bb3175e1bfc14687b517261dfc3d78347173e1f2c2a689351266263484a8bab0c960eeca588aef16160c1c33e9367259d0c1e5d98baf0dfe2e4c3bf83470f962c945a98b9f0a9a24d4462963919ea24dc472896f12d6066c5b38b3d29560bfc17e92ad0a4a11ba146cb9f060e0a342ed832517662e4c3bf88a12ca2246c491908128a659540c195931615246e5d88903924a264a450c5db051a25c402e87fa860f176c1468bb3172625c402e8baf0dfe0d1c481893711ca0c1c3fdc3c90185176e5d88b9317662d4c3fd8aef068e176a3fdcb53051a2ec45c98bb3068e2e7cb3783e322fe179c2f4893317122d9c3fc909d16d50a365d88bb317261dfc59287fb127a0a344508aef17622c943ba83d92bfa2c2c629966091431dd45d98b930efe1ebc4b8891b167a0c6c1a38b9f0f9e17a42f3854d126a2d9c5c48875131a265c5d547fb97622c945d98b9303062e7c4508aef0ff64262450cb93127a2e7c2a6834712e228d43dc895b03062ecc13388a1263a289c5bc48a18dee2ec4592877517661dfc5d788a10da658dc9c54c1196ce17a45cf493d927a2ec25f8c3752c952fb62259598946f1c5488a853e9143353445084a3146d1b7e36a86de877f11741df43938f660e4a5f1c09d0f892a9e3ae8aa6978f084c8904a2d924a1ef43708af0909b145c396480ba13a06da3f2c77510151d5e3118e470fc91cde0e684f903a117d6136969c851b58dcae59650850f4f7c5d7405d851a017431182870f9a1014203867f17262de459e8b53161623f45d6428780ba00345d7405d80ba4f7c5c982871712152402e8bb3051a17dc0cd8baf0bea2bbc1c8873716a50e463bf86ff0f9624cc84a8935118a09641f196230962217c1c88cf5102117d6146828700ba17d45d98b930efe17dc5d786ff0f9624cc5c4854907c652a4592863d8ef6279a143c05d27be2e4c14685f7050e18f239bc9ed11dd18f65d78bb30dfe1dfc3e58937065f2394183d14515dd0a1e5d98b9300ba2ebc37f877f051a17dc3e58933212a24d443e85d10ba625c4b7c933129522d4c1d98b2507c624645568b0b04aa105431296ab04265dcc59e405d80ba2ec45d98b930efe0a342fb819b0ba6174431e8aef0dc20cbc1838625173e2134585870d04ae59443ab82f5050d0c1e14685d30c7a0cbc5d88aef0ba2) (ReplayFast.packedGroup 6 0x2c541f18b0b0bfa45ac49984d90bc62c4c9c385810a9a1dfc31289e71afa2bec9dc83b30d51251e2f08b010bc646d458946dd928e1b745848999236a35ea4a3d3cb0dba1884585890f27351b769e38b088d534eb4582854d15fe4e1ca548add0d522c4418882fb1ca257a457e46a995fe52a43548add128e38d43f58a2916062c54586849f0e161b7497c4dfba36607249114df9976617845d44ac3830a2b0a2e3c2690b8d05ae0b5810b263e244a6fbc5870b0a40ca649cc9316b9333e4f48ccf16292a7e54f8b5c94db1dcc3b88d648f3b29b40d7879c95371bac54d44d18c8e1de42684def82862aa2433c3b910cd37ae7468d9c9bd31e345068cb69807300c9ca4de58daa1b8c57a4c0185f230021a0c341217937765728b1b2ad22cca4cccb13160e2bfc9c38afd230a2c223c1c3d513320f5a1dfc783077d34861728ab88d873f5c12986c280230044690473180221cc2537c01114dd346e0088d1a8137004404d4d2b802234aa61ac011186930c60088c308b2f00442cb430b80220c2a3fdc0110ff5201e00888068cdf0044337429380220a4a287c0110a1d376e0088ed28e77004439d40938022024a2f9c0110be50b2e00882ca867f004419f4dd980223c82148c011052120ae008882a9baf0044ae3416f802205ba111c011044537560088e689b9b00449b64dcb802258926e2c0111d49370e0088e009abf00446af4dc180223752137c01104dd2ae60088ab899ff004467f4dbb80225a020f3c01103cd2a8e0088aa292cf00444b3489580222252280c0110a01274600889d09b730044b224daf80225a7a04cc011013127be00889ee8a230044288450b8022142a4cdc011133536ae00895029b470044bb74da180225ac26cec0112e01278600889e097cb00445f24d998022454a6cac0112bd5364e00894f89aeb00449b34d638022557a684c0112a713326008931c996f004491a44f1802213c2166c0110599320e00894fa98bf00448f54c558022437227fc01109fd30f600894de98570044a344c1d80224ce22d6c0110b59303e00893d297ff00449b54bfd80224da25f9c01126c12f9e0089340963f00449974aa78022441a550c01122012a6e00890f0936f00444db46cd80221b323b7c0110edd2a2e3c68390950f10243e64a378dfe1c146d549fb8f96465c3bf8b9693d30fb49c449b987d22d12362d4f30d89066600887b7033126a64ba8c82933b4fc465b49998dd6098c1828ee52a891b1636282ba932b00440be92090cdd245600887b9246a47aa454d15126ed02e605d95c100f602e2438c3e31661217e89993e31ae90a8600882a08f3b29b40d18e6d1eb10326008879d2a7102e6a7980b901760b9c01480c88ed71dac0d78a8a8ed72a2c0d181ad1ddd0a86ae082a118551da61f18ac88ec744c48ab878116811d76b698b4c8e8353cc37c86c582be513c0b046c399923f5a2a0c60d0a811aee38688a88d6709b451b46318b7618c2328d63115411936b4b95788c171d0430540cd860603322aac555249507d638181f48c970edc42f428b8efe26620f2c28b03c914660238518848b09145f3456b8f62358a161c175058514e63c48bfe89a31e1c48a44cd891226a21f9c47b13f509fe1f989b8842f1b8443841f587be44620cac5671339052657783b716a504ee0828491032901665968bfd163d0046008843500b204ec0a484cc821f178c5d2405980b21e84087413b80b21acc3d08c5e821f50543d38059821e016429c8011086a1b0c3b186b3154e4c3c09d807f281e085c268864a821f07d429c876b021e0d5ca1e94651649043e02c85390766004421a876b0d6619344f48517042e5ebc249807b150e2654ada8bad175e2c9408786fd1a122ec202cc539183a0524a35805903eb14e460e81490c7e315202cc011086a1acc60e85392f5e085c03d8493132a01fc3b18aa70ca207d429c8c1d042e5ebc328933d048e05243ae87a90d761da4362856b15361fa461e82eb2d56016413f8c0f0b5e2fca328c763154e3caa2b5c6510a7315ac29c4c1d802210d43b18aa7099a192ea1f864a8a731e8c29c8c1c9b17189c202862495372a6c0084c0f981e384a4f4c011086a13344f4864b8022192cb348b889b0b07249de4c1d93d2004421a8deb1711303e0088e9f28aa37a25e8cc1d181d2a6e7278a9b1bb50166bd78059042d15ae3b186b3154e2f443e39478825b15ac09646518ed6192c32897571c053606ae687a894871c8452142a780de01a42a24093854e024a09dc02100d604ea6b4c6e7276909f67668fcb04fa40226acc63f206d34fe831864320cd34e60e192449a6f13e429d40a981523762698c1ab03423bca04dc6cd0a02026a695c7130d9a13bc3a241a5834a067c0ce8ee09a4313bc39d4ca5994a3ec268dc7330e7253e2682d1b5232a484267cc029005a5bc405a4cf380f601fca23400b80160032677c7110e2618aa3c9c4690f2533265fc88cf091200d265bcdcd031a00ca640c155282131fe1cd83d098df1e343e18c5d819e1ea262cc1c90361288e51183a898a719847d342bd857a40247ea82c11e11314635c8d58989b1c4ca9787448c9f3ccc7f683371f71169e23d847f20d516862d385a10c9d31062da8c3b890615da2cbc5971d4929be0818a6e827f1e34a028bf9027d2826a02898e89a74d742698a090761)))) (q (q (ReplayFast.packedGroup 6 0x2ac489947b0b020da454b8d151faa27fc0c0901b128a18fc68e9011201a19cc85b40ab9e6e05b402d8045106220bc6948843002613142af8569202e406c0c084910baa02a60678a808117016c19890e51e6e05b402280771ee6022c80e81c3015220c44178d291086004c262855f0ad2405c80d849103022b4c2ea85ed019e1f1456c40a9808a0cc402d80771ee60f6c8728f3706e6395c729891328f61e1c05485630ad25c4480d88990302108c5258f9a8153016c02290e51e6e01dc7b9808b203a05b40098d29108a131480b95311e1203a40ef863f014d022e02d80771ee6439479b8045152e022c4898585014f1e9c80d408b80b601dc7b98f3702da3964418882f1a52210c0098afd1cca30147848ec329e6132ca5d405b80b606c41988f4118fe505c663405b83623d0492281b11e820e6c7f98173008a06fc0dd81c31e123dcc80e8afd0c6a210c4228d2900123cdc02d8b3d0386488c9a281bb1ee60e6c1b28fd526b608c202dccb308160adc4dd8eb51d8501160ec81a31d8603740cd80a91caa396c0ae8f7303524074a989017023e025c584804904022c1425d805b1e6e01148c58c991052136400491e106622a5a022c0a90336395410092450152080472d80dd1ee6066c5828e55009206a480e8097161207640d1805b1e6e042c7619531202e12ec08f8e571ca64004022808b105204aa02dcec32a62405c25d815d023e025c08a80952b9a23b40c790010be23ef40cc805b046a4b647ea405b8c5e349c471827b078a22ba022d0011e6e042c7618e571ca6157c02281291052022c25784b9035a40347de827b091e1154329805a8117205445680ab0a5214b405382790e02022cac641ad895e12e4653900c808b08cc8008f3706723ef4198855f0f4e5bec32f8c6d008a329a0d1c0a91602396a06ec0a91ee606a480e8e5501ba08020aece59006e2ff4761411f890211e423e901b202240342828595243102a60cd80a9203a06b40d181af1e123e7c804811b23f2025c0ae818e81532c1c08f85ab0f5202a4401411f8152066c0b040dd9a723d02054cb07033600bc01381090226046c7cf819f03423c248048b0901ba142427c8505202e4044026811f277a057c79b901b1cb2020403c80db05c20b7c05494bd0abe211cb7d411f9cb216ac5ff40dd82363e7c0cf8f0902263cdc08f811d0212009c0178b072036066c72c80dd00fa01e407f90170c8612040af85810b5634cc2af96fb01f21142583c19b12e62c1a584c0e501ee037427c9016960f05ec0cd901d0346459c7cf4b0582ce05b47b992671e6d2c0e5fe8f089603066c72c8bfc95ff396408184c71b4527f612989fc95fb18d40794a51895e01fc03d806d1466294257dcdf71ef10fc61fc83f094eb1c7c3f0468b897620422e0c5690b810bde046810b10862114659882f107634a4a438913030e0024009878705ed14663458a74810f021c02380ef006e14649564ac39b260642167c0cf0f124a2485e831104a25e1c1678ac295bb1c2410d912895672ffc559472992121ca2561d2230e2e39fa529c19301a128a60e59116935f1e345fc8d092069221e5ff816090ef154c4f746dd8f121fa443b8ad3237a2d4c32a86dd22f647749118baf0d622cf45d682f90f860ecc2bd434b87be0d2c32248778fd22b4c3b3c76700b91a5e1e090d310ee221a32ac62100b916462c8800c87ff1ac4637438b8c9a3e0a17fd4ab06ea0bfc5549399113d0cbe856908107721844bad428d8772096c52987490e9a26bc14641e18c3e0ffc2fb832f173e2ebc5d58d4d07c65cd44999095126e191c34b87bb07161d343bc81e12d7a2bbca548b2487171b443238d4d0caa2de41f19735126e1ecc24f86af07c65cd4499914d1712152c2ee8a55071519561f19735126e28c42e586d1242e10d432a47658da25b0a34bc3e32e6a24cc3fc869717620ee49d446978ee22ec231ec5470edd0cbe1978b9e88870ee43b2432f888618f45d78d4d07c65cd449b94a9065d18f66a68bb10cba17a42f38aef16ce42745c44443975e1a5c5928a2908865cd44998ac30c7a2e22561c7b50b964cc490b89990896383a31ec54b0c7a29563c08b3c94530f8cb9a8933077a2ec234bcd4d0d2e32c4605849f07c60edc12c86d725f11a5e1f19735126642541dd8aee87ff18845d941f79bda252c6ff41e18d5a126c24f838d1a4a5c346a7414587fe1e043d6877506360f0c1ba89471452488449287bd0d2e1a648988aa9126a051443a887d122e4bac19e9773047607840fb8563260e04aa514c3ff0f0224a4491887d21024a340d49284928f0dd41e187752956108c34b938511311ad684a87f914aa1912354c7e925211a36584868d128e2c2a346cb0b0d6a1aa458186dd162a2c2c57f85e316261ed42fe83e326ee1fbc5889735126a24cc43e90950d1a2c1c2a9878d0b9628a457d92a1158610cc30f8b0f0b661df40a1928d15f928a636e8b15161617f457f83e32e6a24cc84a85e316262bf46b694a915b91a3636e8b15161617f457f83e32e6a24dc47289330dfe178c58993870a9a1dfc2f089e716022beca548add0dae0bec325872b01461a32354c6dd162a2c2c57f85e316261ed41f18939235e17f4385849f0bbe2c143548b071afa4ee432084e708ae26662a9878d0b96263c3b785b506925012354caff0dba) (q (ReplayFast.packedGroup 6 0x1c3c0c180bd028607341ed810d02da00e404680e9008e066c33080190f0e0c7c65589a310520054892887f10d61074a1740158b02136410a82192316005423a8459084a020e235901080973cdc0b6819b104e20cc98695ed0cc200642af85bd06620dd42c0901b1fe6060468a85d4806f060c05e819b1cae394c4e1881d1036209c419883d006e084c0258f73039a059c330801907b61e1c0418f37261a57b455788048107020c7f989c3103634bc01b841d200202541408fbd00963dcc0cd881d106600641af86610f0e060c05e81cd07b6073c2fb811102ce20f404680e9008e253c402818706ea1534043409586a64fdc13b82a328de3b0a043c58110a200ec12f862f071a16fc446901b118a299c2c584772019020e4e1881d1066012c7b986610b0204440b38183017a073c01b894f0f4e01ee0cd901b2946404432190170ce654d2025c9c31966210c72c804b00f6072480e80831fe6199c043901b02ea18e4079408782264e4ca9f876e810732cc421817315f901ee02589c31966210c0c180e9017a074c0d8811303365a2c2cc896d2035012e4e18f3702da207441395ed066200dc00789051fe652847de910f0cfa431201bc9c3103620f440e8827011a02f4007819b1faa1a34173840700963cdc0b6810d2bda253c0c3818906620ed480080371ee60724482901d1fe617e431c85fd06ea406c0678cde806f066c79b816d103a209caf6881b107a04340c383b5261a1dec0c4854b1066395c729947b06d600dc43c404b817a1a341738fd51386206c41e881d10a20234074819b00f63fcc0258345069e0cc41a890011f7a4b1c0418f7302220edc0c34083833639649fc81c90b0216b44f0901d2022406c31c847b058501ee7ea80bd0d1a0b9c4e1881d1066060c0cd8173083a253c800805b1ee607240898e59071213746ec405b86ca0062025c17d001e0e0a01bc81b107a2074413819b1cae394c79b816d021a4c34af694a1030e06242a583b52e220f74ae9401982ce4b72009c5850c6e02ca007c00f1f3e08041b9805a801f003c03d80830032004c31f86352036407427990df0b2a1a042384013806e004c00c84c7201a00f40258f0901d2373c1008173001e08cc0cd805d255a160423f9399203616747b9401980963c241008173001e405c70d805d0b0203a40468019273240742d48f72809708040b980370026003c1b9823300f6066c72c94b70dee012c80b8095010e516c28382911e81025607b84c3201a190401e847d12de4ab2043c20106e639645f382e50361012e04784c10cea358c1634037802612bc100837303363b0c044803702e6218c4088813101e20cc41d81b1038a072c7b9901d022251342fc8188806f3c246e78ec3002612bc0078201046601ec041819b02e62af4408837d09b2147480b8bed0d0219b4238900d121e11fc406901b135a4072009c00f040201ec041819b00263c240b980370a7a1364279901d0c6a06b201bc0e902e608cc03d8083202e00dc043804b09b24b6c65988430989021e0438ec28097405c0b9808d017602d4015846b0b02012c7b985a90b3a407480d8c09298a35542e2404b81d20444a268835083a4cb480082a31f7900de23e900d090646540db4013801e298480b94f31d860804119807f00f601b40cd80370c7640740e38012806f53cc0b98a611d8603c401b9017102225bc25c92ad201a14942418689175d004e7b9811f25ed003e0258ec3001208040b98f9f001e404403d80830336004c7848095202e14f426c8a511579004e0258ec300123e7c044820102e640440098f73036a105c80e81cb2011004e1008373002502562628ccd2981012e007807b036e505c05d400fa02208041b9800f009626847cf404b840205cc25783730466012c04a863518b2407204ac19b1022077c7618843109232cc4568095201a07c480b94c129ba3c240e3901c812b013401e84772559012e0748f09002707140d8400f895e4044100819b1cb23dcc0b480091f3e0444009901d0c6a16240da881112ae003c76180f70096405c26c80948027066c1008373095e3dcc0b480091f3e004c78481cb0361004e7b9823301d2004c330945d2d924e6441884d91c36177c69789ab10c6403462d8ec280273dcc088804d046616042c3901b14ba157c4d5900d002615d44118f371966054422c92da8403094c7f941f198b650843898afe835f16147cf81c12039026627c809882e33cdc23a84910916121480d900d2df640440b8842709ca160c22f935f115506b60748a3b01e5068e3619466831f01140ef416b82da1cba0aec4af29e504ae26c94be81bb3154aef40138abe15d40098f36812b07440e7945b05be0b9458f408b908621144178d29122607c4009400980121e9c02d4009808a396480d863f01ba3dcc0958009203a161402e816b135e3cda004c12b01ba3dcc80d863f02ea022c02d80450386070478480e903be211469480091e6e0254540412ba036046e31f804515a5037680d863f0116016c0228e5900ee03748048581164a35c42d6901108f62b4c80d863f008a06e478480e9058502ae07b80e9202e005c784408b8662016c04580ab1ee6046c09594b9203a18d4b4580cf20021f14b1b412b80b602ac7b990e51e6e406c31f856901ba263c5c440dd80ba33f2055d00900b6439479b80450216) (ReplayFast.packedGroup 6 0x406c0238f73001e066c025805f00ea244c3309009134e0da40848f371f3e3f54a6590d529ce29cca5b401b802e406c0238f73002a3c240cd8831003603ec02d807b00ea244c33081091e6e3e7c98490e521aa035c86594b680f720c40259009008e3dcc02f83691faa006c42280172036059c00a8f09033639642c28587203a4044282945b05ba0b8c03d901701ee549a03dcb1f14c1017e00b901b008e3dcc0b380151e12066c00c81af029d016e41881b10097005c80d80471ee6005478481bf03963e7c35b901c8037211476180ef0036005c80d80471ee6059c00a8f090336077c0d886390396407200dcec301de20c442280172036011c7b98167002a3c24007819b03be18e480e81c103963e7c8048a81003202241ee8c910095005e00d80171c35012e0d9804b107d005e00d80151e12003c00b81810362005478481cb2675006e0238f73002a3c24007819b1cb2016c80b801702fe060479b8ff300be006ca3d900906ca3f54170807b1226072c8088589203901ee07f8a610cea13d4374822a80bf3cdc7f98831105e34a4421805f01de3b0c0f8807b1f3e3014986407b802a3c240df81b080bf011c7b980151e12105c15a9009037e3e7a02dc0471ee6059c0cd80f700b63cdc02f8d3d1225017e0238f7300b63cdc07b80151e1201ec0df9009082e3fcc0c0805f203a059c0cd85892022063c243808a80f7017c80e80471ee6016c79b810b01ee066c7cf93fd291a52744ab93990abe40442c0848715760dd47f9405f802a3c240e59009082e01ea02dc0f7008e3dcc00a8f0900b640740e08f9f006e4e6202dc03b02fe011c7b981670336016c76186c11022160425c8a672019016e0238f73002a3c2400780fb1c5628bc2469011201a162402f85130cc1011e00a8f09001e011c79b817700b6020c24a8e2a8107005478481c7203a06e47cf80471e6e016c0bb800f002e405c31d819b1d861a2c0b9807b8f4e3fca02dc0151e12071c80e81b91f3e066c80d81750c72016c80b807b0d163b0a03dd01b002a3c240e3901d0c72011c79b80fb038e068c02e405b80b6005478481c7203a18e40238f3702ee013c007819b01fe021423a84852022160c161405b802a3c240e3901d008e3cdc0bb804f001e039407b80ef010a405c7618485091640448068583084e05740ca4047802a3c240e3901d024e011c07b80ef202e3b0c04781f100b6406cb7d863911f22e2202dc00f02f602aa023c047002a3c240b681c7203a0714007819b03be06c431c863b02f2406c00b9016808f005478481b91f3e211469480bb002a3c240e3901d038a003c0bd8017202e18ec054805c802b005401dc0091f3d00de2c0805c802b027405a8f730222059c0c180bd039e025401b82b7011a03a4023800f0336396402d883f108220f4419881f108a198400c80c503be16040418ff302fa0d441a28fbd007600547ea822f00f61a0c99485710ba9020e26c8581001e0dcc1b28f411faa0d4c1148fbd00624cb423a84590105016e04e8331030602f405a81cf0bee3dcc088816701660f6c04a8037056e02340748047033620140c3838500b6077c053945d25b60bbc2c087870a9a207418f883310a2102c3ed80f11fe63d0420e837706a6021c7de40f19cb22a9c198800f06a20d141a78fbd0ede40041db92c71faa08bc03d85710af9029e0cd80b51ee6059c074805b03be00dc088808d030e096c1c2809d0662060c05e81cf01660f6c04a82b71cb21c3c0788ff306a20d141a78fbd20020edc1c383b901e6102c3ed8621154e1dbc08f86610f0e21fc4e985bf014d047e007817d033620dc41888551a5e4b1c28c8fd51d8608bc122857d020615c471140f3869e1f145a240f1806e1c3c04e8331016a3dcc08880b307b602540cd8373083a3d041a982810cb6096c1b284312339016e01b80b51ee60444046819b030e096c04e816701660f6c04a80e9008e210c4248cb3105e031433080190e1e0c7c02d87870e1e3fcc43f8351002a00ec7de409d812a02cc0788405001e483404e8f4080b7006418f805b083a44946a896d881e302cc05a8f73030602f40e780f3022200dc15b808d01d2066c31284d925b603c440d40f3830602f405a81cf1ee604440598037056e02340cd85810c42198441880f1907a061c1c2840a816b02cc0e49511203902ce04a8183017a074c0e6803720120b047ea82b7001e4fe4310822904e2333a04ac037011a066c79b816d021a02547b980b3104625e441d901d030e0724b9b40b3812a3dcc79b810d02da03a4007819b261a57b42af833101664b6c05a8cb303922414421901d1e82077c0b58639202e406c0b8817b019e1752059cf3702da57b4198930d0abe02547b980e9033602cc0ef80b5039240740b584e50c72405c808901b090a05ec19d40b5801e24140d840b389b23cdc986855f030602547b980bd01660f6c0e980b509be405ca6380bba5aa406a05ac5a90c4a48646fd82a52df502ce0cd808d1e6e0434421883b031202547b990090392175c80e40959e6e04340b68039030600dc04680e9008e02f40cd8e53028607341ed8095108621144248cb3105e20ec69480c50cc200640c3870f0f0e0bdc18f801504b6271443f40959e6e04340b6808d01d2066c0ef804b103a20fc0628187031202544188d290bbe4c3204ac03704b6))) (q (ReplayFast.packedGroup 6 0x140c23284fd0b8e1b32054c5cb1c864ee42a99217249a120c933861a813b1e4404e87d9236a46542e58014814f0bd40074015a49a29dc00a40a59e06067c7cb409d8f221fa4056401180221e4443b809d072e02b43f48010813b428c3ec87c481171ed44cd40118f6a266c55b87b50ec200449dc8e43131e499c2cb80158aa63102008c01104e618ac255802b065a2adc2a987b5011632ec28185950d9a1efc682401186560cb43158011137a2624019401186560cb43b096f9156e18ac2a98011002a00cc2678465131e499c2ba85b481171ed44cc401580da01a4035891514f90046195832d0f6a1bb48ca8e432b32111c1ce80330c26004400a408780ea005c5c9805d010e2d4c1f0805b164a2cf4949887b212a31d4950405b810e016caa0814915de01d400b8b5307c201745c98b3d028e0c7c3c38d6d111a46ac43e88c512760dbc1b9838b01162ecc30c959514b22ebc04ac67f1759022e3da87890fc629342fb85bb00161634548863c810f2cf40458b6700b64a4457786e3173e126c0438bb30f621e2444488a905ea0aa45d6867f011f0c44007408b80b646d2043c075173e016c02e87c90c524a44577805b00ea01745c980170c1e2cf40a38087164a0f2c3268f90810f55a414340758116023c03a81a7173e154c569805b0f6a1e347eb8373132a52540f3809d175e02541d99289010d027603a805b1fae1ed42a9878d132a52542e591b501162b4c0478bb307de19fc3438bad0906310c4b385ae812b2ecc1f786ff0aca0fec17982fb16a6451c577408f811e01d603a8b88811f016c8dd91b510ee0c643c8808b0fd62e7c5bc8ad300b62ebc60f853b0e02023c454819318ea3eb2047c05b07d6030492a88b1117242543ff8931234a2d4c9488aee8117066c36e805b00ea2e248da855317661ed43c685cb13363f5c18c8373132a5254045861f16f2383c38585b51bde2cf2045cfd704a61ed44cd85cb0f1a46d42a985b3119e30bc1a0848280eb2e7c02d80e680bf0dccaa8405b80be016c03a408795de05241e08cb71649016e5cf805b010717945c4405b80be4ee45b3805b16f212643f48bb30106022c3468b5307f22e7cab689370db6390c5d5405b8f6a016c02e87e91766020c4cd87610632022c34685530c3e021c5d683711679021e2199155064e483a041c05b00ba154c045868d0fd22ecc59e878107fa457c49a887d0106187c3c68bf9196e050c9468b2481072de404187e9010e2eca045c7e91766017c0458bad0efa1fbc5d7808f16f22e7cb97893711ca4ee460f8e430eca2eaa047c7ef175e016c02e87e91766017c4b88b3d011e2d4cbae893711ca230c9988aee811f036430f8401105a4fc44ce84651c71022e041805b12e2017406a87e917662de4043c70b010e2d9c36f893727662cf2043d3b900bf017c3f48bb280bf017c1e58b25167a0f34577956901071fbc5d7405f96a6017c57787ef04b2016c0cd83b3175e1b745d986ff00f74edc59e405f96a6016c1d994a90fde1fa402e81e1164a0c745cf8bb307c604fc4c78b890a961dec52a86a080b7017c5cf8ad30fde1fa45d78bb300f60ecc1fd8b53156e016a03dd3b915a617fc5d983ef2e6a24d443e8b9f12e22d9c2f28b8900f631d4ab592bd167a48cc5928781251a0cb4ab4929302862bbc5c98bf917aa18ac6d6841080f72b4c1f78b670bca2e2424d97351266453403d85dd1726151c3c6898f0b9615dc72192671849017e5cf87b515a6060c0c991490fde1fa45d78bb30bfe0fbcb9a8933229a017c03d8b930f1a31549dc8b67093617942ee8b890a8e172c2bb8cb71c8632ec227407b8a82126c03ad3b916cd017e0c983cb00b70f34592885d15dd012e16a8806808f2acc2cf9250808b3e9c3ec8fa48077172c0064037a33e1ef200dc71f08061f9a00cc6a727cd005e02e8ad2802b01a403785450c25003e007803a8027204c00988330031004e409882706ea268a007c00f001201140ed400f8012396400780ef01d20052007c009008a2b4c007901b002605fc00d8575201a011400486351c36005c80e84910c5200dc00691b527be37cc0528be8806f01140048ee6802f18d480e800f2036004c0bf801b0aea403400b8f09011a002458280450b0216642ca8f73202204440a592fd084e11dc41885e123c5006e007901b008a00245c48e1b0922175406787c51e49005e0098017202e003c80d8009160a011470d868b17123b0c2ba92fb201a136423e84b70a55005e007901b008a002472c84910132032c80e4013808a3cdc086930d291a208c659883b002500565818ec28027003c80d80450012396470d86350922407404c8f09011a270c0c382b707be0e142049008801f046c004c03b002a3c24007901701fe0024761801b1a5e005c80d80471ee6218c2578a612022161c3608639203a13e4b44400f8012006c69780172036011c7b980151e12066c0078f9f134a308c00985810b0e4074a459010801f005c80d84810c86002476180ef008e3dcc00a8f090336070480e85850585002600b901b0012405c321800e8013005478480090b02005c80d80471ee6161480e85872022522c806801b10ae2984a2584af084a159c159400f806e0026007883911a6005c80d80471ee6059c0cd80091f3e308c80b81f1201a11fc31f85c4801f005478480fb002e) (q (ReplayFast.packedGroup 6 0x1ac03480530042013c028806d00de254418f818712860f3c4a6813907060dd4716818f130e102c0bc878104c624d4499887d212a4a343aa838d25421a941308183039e17dc2b282f32d5625740ca90db148a25da0cac96525fa26244ee8960831f05a4afa840712ee2304346418792a205c40a9895502d235b444791ab10de24ec0bc95f5080e25dc49e868c82f325440b483db130e56544bd867f22ae25da0a9c16902ba25fc035806900da01bc2028401079a0f2c4c3868d12a2250c4a682f504ae55a44cb815282e305a4010801f219224fc0b8806900de01ac036894d009e01444a8838306ea06920b8c93f02d205744bf83cb081a05744bf8051009e1fa4068416b8fb203420b4c1690042007c0cb804f00a20aecb48893e82d305a449f95ab02ba25fc034806f02d625ec0b889870c42188c4b8800d0a861fa4bbd417180d201bc035806d02ba25fc5e9894d2df2250cab4895082d705749ef897e82d3013c02882bb0336326a0aec9710bc625a20a9c9770cfe25ea0a8c70b0cb9053e0e4896682931c04b63411f8e461e243f4811b0fc2003400582cf1e81046e3c487e90f51039e17a8af481bf2eec3468af51bca0aa206bc2f90d19032e318863520310286391805481275c4c02ad71b000500fe1dc8b308007000c04980a12246028406596150126000c01f80d700aa194c2f3884f1a05035e6ad85ed1b11015605080931866032cb0a809301be1c7431189cd0946028401f80cb218254241ed96150f22024c00187b702aa01540738a6d1a2e35946d2831f04b6152c06b40e7939a0554251814f0dde1b3412a80e716ae359cb438c4481cf30a43c282f515b9028604980030142367a06bc7090f0a086ca6c926108ae21b416440cb8126000c01f86230e3a1edc3ab8055080e035c3c786830cfa032c64b8d1f19e2360c6b58d9f1b521ecc18f87870a92191c2f58777122e57a469d888d1892128c4e694b11cfa05c40738cc507660522065c093000600fc06580930eae101c06b867d0006213c08d8c7b19ba55946bf411b8126035c33e800319ca1524536869a81af000c5e08757080e024c001803f0196046c06b85ed1af1046e1dc8cd91ace31c473e888f234e275206bc7730a921a6c67240cb9a0617b468840938c461c740658003178200fc00180931a1a00fc00180930bc63442049c003007e1c743db80d7175e046cab2811f0946178c0498d8e823f17bc459411b8006338400180e58bc62eba06bc0031621024e377844b114a024c26a40038c461c7406b8003005a039458586230e3a039406b800324e200b617c802c81cf128c08f40e58c461c74065c4070fcd00b61dc86d30f661c0c12d83df005a1ef43a4874d0696191405e888f11ca1abcb0d8497227900b612d87030f6624ac491886f11ca42b475e961b0eaa02f428b95d08007000c3ab83db005a2d14079867d177900b63ab84071625000e311871d0f12585c02a800301ae00fc3db805d16262d145db825b05f232ac32386d1125e2c9c5de86830876223c6b68e7d15ee0ecc5d3815316de128c4e686f702e20e7c877973301c9000e065950907b6188c38e96150f22035c3db805501ce128c4e6815502ba115c232802d02a21bdc08d86cd04d2171c50981810016172cade8c1b00060ed46278cc3193e03c465f40038dee1b3412a838d111e469c0018f1105f2325437e95fa8007000c6d78ddb2e910546b0a86230e3a459407389cd02aa032c0a8950907b6035c01f831123aa05a41db83d70f4205e20b4cc07188e03cc60a402d82ba1194b0a86230e3a032c07389cd02aa054425180550f2200fc3db8029005a05a40b891d502d64c542d2818107a62f440bc418194421dba0bccfff0c723ff20b8c6f704ca1b320b5c623179d05a61888daf1baa376cb73415dac2a188c38e80cb01ce27340aa8da709460154a8483db0f22035c3db88cf0d925ddc28b81c50b72046c8ea807102ba1f746394155acae45542348683044a371c0aa8e1681cf039c54c415d84b61c0c400872b092e241c28a886913d505466738c8f1b3603c46cb40e78c46032c01d85531876233a065d50907b65854311871d0f22035c3db815102ba0c7c33e8055029e05a44cd88cf17f2115c232814317fe171c6a28a2501961bf43c280e7189e4a348d4866480ab013c02a850d2eee0a9a0b4c7b70e3a188c3c88151029e2a62065cd9b192a032c661415d82ba19f4676415d81ae585462b86230e3a338c0a887910f6e192450f8ce7029e334436a8152829f128c4e6814f1a890546b0a815101ad054e293849b100105468ea867d16262ef4ae7857b1689053e347826904ca309c5094149ae660e7c072411f8dee1b3208dc6f70d9a09a40a940fb8bc2343a072c26901ca171a079c78505f2275456e91270d3e176a06bc03f01ae2d6a078c9d52b5a26c2073c785043619a2072caa71e75035e06b803f08a5035e01f8b5281970be40658cab19a1032e36a85270fca52c2062c7010932146c27440bb911e24dc3a940b58dfe1b5c17d8259295a0edc325890711b502ce0439478815f129c01385c7015e0cfa056d2671b8a16ca00ac761002902aeb0d868c81532b24aa88ac4813b32847d540118152027437a85cb249a00443da83d10692266a04ec5cb249a02a404e862b00221ed43c6899b154e0d244c483d11332) (ReplayFast.packedGroup 6 0x6961368b17167e56c432c8b4111c21c6c0d2890b03e22d7c8cc420f810e1004138882d04da1bfc3e48e8b0896111c05c8ddd00665b147498907101a420433e919727662d020fcc16f079a2adc9bb83b301ae07cc36b83ed03f22c5c104c7810b3507e637f95691676021c2fe93cf24fd07ce37f8adf29562b820b7cab7174a0f3457a8b2b07662d0c1f4831b06ea05345888401105a0914138816f03f23e842eb88f303e62ed42378b6d0bc2021a0fcc7a523e215e20b7d1b5205602e410491f504f904f655b819b2bfa04f45138e4316224d8c9dc87c72662249c3678311041e0c640b78c9d182633ac17a81f882df1c343d7878122be24dc49a887d2d7e05bc61b8c0d137e30845788d5d251a126c32388eb04321abc2a7854d0aa209743fa8831289905be8af89370e1a095c0a68cb5197a32bc3238a4e829b1e045f8413dabfa1a3455b86ff2772021c99882f91bba5b142f089072e1e2cea07fc0ff27be2e2a07fd6f9027a22243f480fe827b2e3c09e872313ed04f65c383cb0f8e1bcc0418b6081ff1c8c0b740fb82e21b3203ac4a313a1005607f807501f61fa400a40ff802a01d43f48d1280eb17bc3dd822080971c7c3db80291c0a09ba00ac789237a01d400a91bb00960764683404b809600548dd8789237a1edc44385e11996051c0c98c751eb9020e2f0808281a3099404081da80eb2b4c2f08be080970764685401580962d5c38f87890fc246f48ee87890f6e12bc313867d002a19fc9d28bf50a7641b421e8deb1c5e382462a9720802b19f42e580151335012e38f91dd0f121f848de87b70cc6012c313814d0aa63f5c2e5899b029e16d42d0866d068a5252025c71f0f1246f407f87e123ba1edc25780751ad21b9c025924518de00440a780d115a617ac09e40758a761f14067977b00e903fe31391dc80971b9c02580ff0e890b7631082dc85bf1c8c17d808e85bb064c00842d596462d44b688918859f06542dc42c982f25a62163c64120c10b063f4928882df300404740ff81fe05ba15ac4030f99008637f802085671fa43e242a78da60a8c48486412c350a8e1dc86b4834f300c04741818fd2291a04fc09f032102d677381a70d1a02d456280a915b60a9c0c08ac905230c741da86ba834f02a40d382911582060456480b5158a02a456d83e307760f448d5893b10965cd456b429183021ed40548263054e0a8c56b8291159a3324206867f0ff50a4637a8263054e0a8c56b830505221ed415996b505d62ae452042b3830202a456d82a7016a2b143b4916b126a21f41099773158d0a9e05481a6854702a456d86ff0522098c0c080b5158a0a8c3b4916f126a21f4563840d1b225dca151cad301522b6c37f8181159202d456287b505e61da41da80bb22de239449996c5212a2b2c5568d750d3e0524566429183021bec38d8ad50e422b3438a8ad701522b6c569877d0c0e1f2c49b88e5016a2b14564831d158e0fd41da8287a8025b820c0c1812df22b020c0c0a915b602d45628ac72ad2060205ac0b529522b0205ac2771e0e2b04379818101522b6c91e8ac9016a12c456542838f1a09ea140cd750d1902a60548ee684f7154c7eb8995131d02a60548181a7be2b5a054cad30e461fa476b827b0b2206047ca868d06e60be400783110d5235dc054427b8fd21e243db87230ede0c6413d86b10e3e1f0c34683b300160be408d800f06e60c4452486a9159109ee3c487e90e461f840c0868d08120be4948808e83031fa4563888915921f0437a86f315823bd417d8d6d2dda1cb209ec13d27be2fba09ed72b17d61fa439185210e0204f46bb8bcb17b20bec8cc800f12120c4484a88891ada2f7a09ec27b0f221fa40c0972b0b021edc09e427b8fd20ffc08f413d97d614843918967152e34542a18f8f1bc23d44553813c8303502476b8bee803f007c0c040af803e02ba13cc01f0b8d09d600f8de884e7007c4ce413b803e04ea134c01f1515099600f839084c3007c269425f803e2432129c01f13d9094600f860a848b007c5474235803e205a118c01f073d030e00f80c2845f007c29b422b803e1052112c01f2b3d085600f8d5e8403007c6f341f1803e14fa06ac01f01a9079e00f88ba83c3007c4af41db803e28ca0dcc01f1441010600f8040836b007c50e41b3803e276a0d7c01f143506b600f8a18834b007c50b41a3803e283a0cac01f1419063e00f8a0a830f007c5034179803e28120b8c01f140505a600f85b68067007c0194085803e0212035c7ed00d5057631f827482a730b4809407d985a4052037c06f20ca190c830406f8c725d32035c71123ba01ac29793d50f9a1f6c65b8d8b00db154ca3c406b864a1edc036806b15424e9a035c06b0f6e1f341cc8cc91b1645ea036d77b0dd21c443a2825100d61edc6d083c9064a1f34202840315a60c3c036807d0f22303c34384fa80db1edc201839907364b047c08cc902be362c37c406b803e0c9437487110f6e01ac487879113de283c2ad8ac280d70c9437487cd080a45ec92787b70f1245ec3f6867f0c4e1a448e7850e80d3142c1ab4053879a0eba028cf651fca161c7f4404f802218a2012c9072d890086a5689071185007e010815d12fe212c4bd8069003e0094036806f0f8e390c99886f31286431c18b8959089e1514141402182e2054c4aa819b076605a41ed815d12fe))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc4a9832f1246240a187c017173e021c13787b9061e0c944cd83178bce355a187cad305ee19545d98017167a1e0430f8b790e1617dc592918915a62cf417b865517660fa41378b9f15a6005c17b861f16f217dc2f3887306361dd432a8bb30f021c2c2c087d3126a21f41e18375251a378419e42f7802e0bdc3c680b30aa62fe417fccb714110bde8bd8bb316a609bc59e89cf132508163c68fd70d0e26545fb409584360252058c55d03860d9a030c22b04c61bdc03082ad0162081404242179ae2085c26d42ef82aa2c92171c2e3095e06da171c7bb04de0b8c02d893711ca4e42171c2e10f821fa46fc427d84fa2be2170c6f50f7612bc391853b04de09fc2f082b395da0a8e10c8ba884ff1fa4159800b2ef509f637f805b04a74e3449b41f58bf22dda0aad33312461fe4840815480b7055484a95950dfe07d459883e322de094c34682a329622d1458b805b0bfa0b82129c6ff2b2a07d459883e3226227c43b18253166a03541714253ab2a07d459883e304f907d610c959515c205543fc81f50d1a094c59a9225016a10049188b1726665be45a2425383ea1a34aca821915c205543fc86ff04fe1d8c1ed9741246220b458b8253266626e213fc1f50d1a565413f86ff01aa0bfa0fad59504fe086457086ff07da0be493f87630bee07d459a867d0e3211a46cc8b3f119e2ccc87f8b3683eb49fcaca861116750556484815503ea1a3417c872c83eb56540fa827f04322b841338155121222c437f82ef0efa2d0417b82ff816a564459d42f78dfe100406a8b3b166a127c30884e9017a28d448d42ef8f721bfc89887cb07b65d044168b3b0c222cd46ba912d04a60bcc071872a83eb07d4177427daada2cea0fac27d10d6565437f887105c2564405a82f71662455406a821303ea1a320aac1552b2a1bfc438916f167617f459e42f78dfe1d8a177d59505c20bbcaca861116690bbe438973482ab055437f82e3816a56441704155ab2a1bfc1708e1d1672145caca82e111ea0554b2a972f0d1a2cd406a80d911462d04b98885282ab565428b877d1682055459a85211679055630f846901aa55f40aa42e1ab2a2cea162c7210d9909f6aca827e84af082413742198dae0bec54680211216242448388e1229a1fe4840959504322cc459d972f0c22127c3a887470efa17749108b4103062d1455b867d162e4a1c59f421984ae1b5c17d8a8d120e4204aca890b224e008437f821907de02d413e827f96725a0c59d427d966a03545988b4111461df4af0421984ae1b5c17d8a8d120e4204aca89090ff2166cb9a91570e8e1dfc910826f0c12086405a8b3501aa2d02137c0871761095e36b82fb151a09f448390810d1a0fb4b2a8d41042621a437f8257058a49fc3d7874f2b1a138caca826f0ec509f648390810d1a59543bf821884df455459a4019863e2e7c5fd860f0a9a09fc1c9801880bf2e4c02f820f848a2e6a02fc20f173a1fa45c9826f00be0604104405f8e461a3417c805f011d09be9ef8b9884cb317c2bf420f841e2e649ef8b9b172609162f18b90841f1bfc5a7820f044209145cd8aeb1a462ce2107c6ff169e2c84107831d07c60ed417f8b3884c30f8c12c83b72cb9046e38e8d9880bf35dc590800d0d52046c02f8b4e84bb0eac1394245848a48c41ed825d126e217a12ec8e5048a48c412e840104122e4a12ec245147e2e5436895b90d1909165c98b4f04422e6c39a8aeb167217bc4e785ed16c62e5484e8b8484432d3c10c8933167242546b694a915d5083e5908b39043224dc1108b9b041e1a3447286ff05f252acb6283b327722d8a110c219279a24ca10cd5951671083e1108219041e2d8a110c7b5167208848d38b97123e084c472939116c622d410486ff1aea2dd429086072dc21cb44fd869f0d3a1b44179893309d22e5484a80bd05ce0f6c2008b4f233a2ab41d9937d1641086610c822195d6239446142198f6a1f246ba8d43167218cc8b1893510fa4ee41e78b21179210ba107c5e1172108260ec80b483e707cc5d441f9860a098cb3c41f3aefe2e3a0d2c88724a2499c9a34067a7be019a0b7c63f0c823c6a06fc557065a1dba05cc84b00cf03fc0048067277202e420280c59bf22dc205cc06727720eb435c87c3010e1fa44e04067879a019c5d28bc30f6210140498b7f093e2d0c3f48889236a46cc06f8b6c80cf0f2c1e68067080a10046258b2f15f22d1c9bb831b06ea1a5c12b8bb9132e19f45df406784e20314033959311120f2c597882d04da0f340b78bbf2b622ee4745844b088e237405c803301a622144e5416f87962d1c597867d19b5019e06283cb26ee0f3406b8311034a019c0b78a9d0076046a0b7c25702dd069612b809302df2cbc5a3831b06ea265c34b813d977e19f45dc4067810e019c0058e2280cf2d1c0338b82818b0f2c1e68adf15f2024c570837511124ddc18880d707ca3fb468a8a970fd200ec2a18d3f0ecd002607f8ab7027a0ecc1e6816f03f210040048aed15be2b840f983e90f0256541798937126a44b445a887d15ce3574308849f042615bc17380bd296e031445b8ddd0a2e0982004cab702de07e420083cd05f606948da80091bba41ec8f980872336149c2c941a582de0bec36b8ab703f220b420082452b261d8413886ff079a1ed43df820f0412069421a8a711bb215da104c3e90411) (ReplayFast.packedGroup 6 0x4be0bb811302b2072453d412da7f23d12059c48101664c2c82841279ce603dc07a80e920a2400478994f3296e1bdc260828f09e20b34a2d40f1a04a39cc11c823f1fbe400467f802f01e1042612881e7150635d4a0340f1aa564c8467f8329026a0d5a059c47b08fe412c214904880c719c40f182471ce6018c059876f20fe334a059c1e3048e018c10686530ce239cc5ff8f83154e009c21a876d032a1e9c26690552c86110482540639ce619c45538f4517fe3e0c0b28109004e078c21a8331068630f40ca87a7099a4154b21904b0b4e018c09640958316070c1394087884e11dc21f407b892614c4042404b8dde112c9f684a309aa463c08190c70926538401485d32b3204dc2bf40458c7e000a01ac24f0069001e01c85690b8234cc46688d1000e34a48c5837b025d00d62458105006900b6017949a800709bc043807b175e1b4c04a8b530136012c346802d00062de41468b9e805b025402280b501e2012c346809516a65cec447802d15de46ac496803704de01ec5d78087016500b6437809516a6012c34683f70032026c137807b175e496c5bc871d0c3a00b2025c019012a2d4c137808700962bbc60c812712464b4c4928d571756154c2e58577089606da025c08700f62ebc01b826f0096049c49180b3924a4ea45d587730165049e04d80192c2a03c43c887b7006e021c13790ad071e303c18b8b9e80970254022c95304dd006604a8b5304de2e4c00b804507662cf43c3804b17561dc400c404b824e1a3404d826f012a2d4c59e8789002e0f84022808707ae017403d8baf076600dc369867d175a1bf40258909212a03c4929404ba4861c7c3db8d4b0856081c3788263110e1c9c179844d00960abc84e801f29e63a6c3a0816b0d89049e137809516a62cf400b83e100f62ebc07995650a3e2eb2022c01700ba026c04a8b5304de03c40c9812712a60f840224127802e2e4c5cf860f012a01740c980f1006e2cf432696ae81e3025463a409b812a2d4c03d8baf04de2ecc04d8b3d07ea254c44f409b967a01ec5d78bb30dfe021c01b809516a609bcbae8d2312662bbc3fc809b1756110c059c80b1aad026e03d8baf176602545a9975d126a1e0418f826f0f5a191c3b889170bb22e7a01bc09516a6026c3468b25063a09bc3ba8087197201ec5d786d307be00da04dc095010e32e45928b5300f62ebc137809b0166340449190ad07c22fec950409b84de2c943ba8095010e32e45a9809b176502ce5699615002d026e7a78b3c812b025457787b900f62ebc04380f105c62d9c04d878d0166154c4cd85cb131e485c65b8319024e112c5928c3f08722eaa060c78d0aa60bfa04dc07b175e03c45bc870104de021c04d8d570ee601ec5d7809515de4f24137409b8abe03c402e807b175e0b8c5b38b9f013603045d940f1812a2bbc03d8baf010e2e7c0db94792c7e03c410c8bb280ff1e342a985cb131e485c65b8915280a112c224807f0f261a52078c789273a03042a9898f0c3a32dca028bf881832cf405483e7012a2bbc03d8baf05f6021cb28803b0f7209bc4b5896f172606940a387870a9a183c06083d927022eac4928dfd12520de41bb81d7118a16348e9858e81833dfc8b68f6881370254577807b04322eba04ac07b175e09bc04a8bb3013648c4177409b812a2ecc03d8baf04de0bbc04a8bb300f62ebc37f8b3d0f020f6c898893711ca28c413786d3147e2eac3b8809b01822eb4b6f867b0e4e195c25b82f303de432c5b340c1ab961ee4043878b0e3655bc62a8144813701ec0438bb3175e1bfc59e878107b644c41928937234e1ee434689d5175a1e2c208805d181e51e204acb3d0f7201ec5d7808704de1e2404a83db0806101434680a92e120be45928a3f2b962eac62a80f1175a1c5c04d837f018255240a2c215036d0306aa3822881371e2465b84032ae21c5c3dc95cb18aa0f241928405096601a492381ff149a499c10a80331b860a6c3ec809708cd025659e9231164a0dd41379231164a1dd41338b3d0f7201ec5d7830707864ccc3468929125a1c7c00d887510fa226c32a92eb015207bc94983e71726108c93a82f305c649ec1748b6717fa3a445f9407b80f61a3404a830504c61bac5cf82f70336021c137809b17661edc8bd87ed0f1234ac31385e704f6355a04dcb9f05ee09bc04d8b5312a60fea04dc08704de2e7c17b85e71aae030404d8b928183025403d868d0e2a2a6c24b826f173e0bdc30a82630dd6565c2a689330bd245343fc8b670bba1a1c0f8818317565d0c1d7409585ee021c137965101822ecc04a8b932b2e24cc34387f916d5025613782f701822ecc0438b9f0bce355c04a8b530137154c3c68cb70135030603d868d012a0ad45a94095810e59441c283d705ee066c1c28193173e06141fd8fa70fda2eca03dc2f7012a2ecc137807b01372c940a28b3c80f701ec5a98325012a2ecc38682f7056e066c043826f173e564449987f90d0e2eac49283b3275e594204ac07b16a609bc04a806b182102565cf807b16a62cf459283750d0e2eac18d869715de1bac17b819b0f7245ec38882b704ce026c13783c3012a1e243e6808709a22e4c30e8b790182179c6ab899b0aa617cc0f48efc80f701ec1c282b705ee066c543407b84b609bc1dc8bb30e1a01ea17bc30f16a62b4c00b82f70c3e2de432a8bb3173e)) (q (ReplayFast.packedGroup 6 0x34dc27988d70c3e0bb49f795470f821ac4ab187c50796000c3e086e7236a1ed45eb8e27151218d42228d9d20d21b1c01c40df8ee20f1a05fc7b317b902ce3c0964081330f94079408d833a308a044c14315f5021e1dc975a80cb0fa44a340638f722f1a02bc6e90d6501363dc80de80931ed44c8403d8f72373201cc2bb016900de2e885d3010900d6301805e805f04746e8402d86662ad200ec15902be156c08e89ee80331c443db94090dce2f9400840178f1a1dba009c1b9003e303c1498194800f1e3462e4001800600043a5400583b2000a000c00120a2190400140018922001c7d380051f0600047a2819d000602d400e863520ae1e9c8128417002641140e58f13011a005c2b685df0bd64124532950b005a1364a0c8eca802f001c7d384910002000c31a9057000a3e0c0ce80b50f4e409420b904503963c4c0468f4502ca36c41b28f4106ea3f7c08287c50242397c2e980b6800f001c2c080011e8a00147c180171bc200bc00c8ecb098e15b48244019895e00147c180011e8a042c0b2814b105e210c4188d2f0cee0062017c0070b0200147c180011e8a005c6f0855f1f31006678995311cca415a00bc0051f0655340d4953120ad001e003953109220014aa680b50386411400b855f1576267a00bd045000a3e0c0008f45017e0d8c812813b1501001e82b86350031000601b802f0abe001c03180010b02005c8288035209215d482a91c1090229e201ac01720a2000401b8007007200bc2af80051f06059c024805720aa05fc2ca85c92096190425b84270099005e0008581006e001c01c802f0abe00147c181670092040c01a9049007a015c00b905502fe16542e48085209608cc4d587f7095e20bc4808c52806b00040318039005e00dc2ba8c5b20aa187c31f8ad2802f11fc23b90550b2a412a000c039005e00dc00090550aea412400b864120a2040c01a8477135a412a01ac00120aa05fc01c802f002e19048288103092202141198575209200f401b80070abe00147c18167009218bc032881d114e00d42578087087e412c21294d6806b000482a80170c8241442488037000e00e40028f8329e62404a0c8f1302563e9a00bc063002d00060318037000e00e4017855f0b76015c82480c30c7e00d456980010c46120462d905080c700e401b80051f0639cc0ce954d19063e9a000c0051f062b4c00086230b0e4864825403580ae412401a863f0072001424789e52a9a005a02bc5bb006e001c01c802f0abe00147c1816708fe015c800810100c60224812817d13fa078482591c10b0e109c50a92d11f4e12bc984400781ee03a48288f1309f2001a044c039020239cc11e82391f8a3f7c14c81e305a6370487c405781ea018c11f80572049018e01c802f0abe00dc31f80051f06059c0249489109200f41f981df2096066c46c954c80af08ec11b8fc51fbe0d4403191f0807300e401787c50abe00dc0028e7302fe15d42b8904900061904828849100ae066c04c954c80af190482884911d9612f40028f8300ae3e9c088808910c6204c4078833113a20ec33080870312160482585e3062613cc52f8651001a2f0202bce732a623c4c3ef8677056e204c44e808720961654a9a804126522a041d28d60809b11f421f8ddf10ae08cc45e80850a5a040417e800e805f00bc01cc04520a900be0018e7302fe19048288491005d00de82b8635000500be4e38daa805b12bc263842d1d95007607781271d95001e73980f501de03a48008ecb1e2653cca2d84c109920b32002c003000a18d482b4005800a1d2c00381c712e5001ea5c8fa702f6001c789819f003a412c0268f4502da04340168d85208a1064800813b20a2530440e882702520cc48f9402da9723e9c789819f133e41140e480b4803b001c739802d003a05ec0038e7317fe056c53d402d8f3e0c2a002c007028a00dc8258005294a3e9c316802d005e3c4c01c816d025900e60ef8843196603c2016c007000a52947d3862d1b0a41140a2905502ea077c4218cb3005a3c4c046894f147a530c15b90011fbe093c9e0968a805b071c05a4005806e412c0038145204a05cc0169055016604bc28281c7291623dc97d957b2092590c8288ecb0072015c002412f806e412c01690550166001c0a28dcf27f200e2016d02502e600dc8258007028a52e47d3802d03be210c659802f1e2603c696d84d92ee900be24381c7293600bca4f402da9723e9c24380070336067ca4f802d1e2500de01b80f1033625ca078c0f1204a00dca5c8fa7009a3d14086816d02f605149fe81df291a258c421855f1966531c8288495049a530404284211e2603f480040f18f4e00da026c00727f100de00393f920aa11ec0268007028a3d1401c94a51f4e18b49fe8331006d00e67a2905501e2590c01a8038822709dc16f4035a04a08f401a4039a0aa3d1401c8175255a066cb4b8357006d03c601c9025084240040ba91d1204a08e411e8fdf1f8a078c8868a7a806b03c47e24007806a044c2cc90550b52412c0a2863f204a3d1482a847b02ea1604003403582263d142cc90550b52412c23d8581028a04bc0cd81bd03923e9c82282c3021a10648e09001006a590c9b2412f9ce6259a089c1130b4616ac73981450b02166482a85a9209611ec0978c2b0abe499c0cd863f14f1051607b80ef01d2414476594351e25) (q (ReplayFast.packedGroup 6 0x10419287390e66076c343830902da44144db917b0822059c0ad416d864a1ee40d781e50cde0d52064c3250f720ebc0d6866f0d0e07941aa408580da0c943dc8085075e1a1c0f280c906a902160368077064a059402087b9022a3ca498795cd00f202142fa8d1b0256056c0c84077864a1ee43c6899b0ede068c2888d8080db0c941ab806d0d2208c2036c06d064a01dc0b2816d220a1a1c1ad8405061a55ac105416d874e1f3203bc32500ee0d6a036c32506b601b403bc077075d01b6192835b00da441403bc68703c901b619283a702e601b403b8a230f1a104418480d080ef0104036832506ae01dc4048c0902da01b40208c0903360bda036c173064a0d5c9ea87b900da1e7c3b7417382e60c949954173874e0c941ab80410256302402e8c0900ee20240b6c2ab15a504ae511862881370c943dc81912ad62a8c3728d92808305ac020808100f20e0404281730e7a09a2042c7ed14990106349816b064a1ee4117816d0f1a063c0d1899b03661dbc2ac804102ea0d5c1ad8077010a04aca988cef0cfe431417584110c3a53c43984085845e45ec2d88485010a14d4a78873b013505d63c687b9183905b60b6917b02e705ac061416d82e60214299816c82e714d40b6c6251b161f320b5c32526561e6c19287b90a15059e3cd850a82cb093c52d415b981201720a8c79b00d1053e02d8b8a8297016c5da414787d22d0a0a2c3d7000104361ea810c82772a7c1f48870825f1a344f483e5168d04b617382bd0d190276698809c82570c940c78a22825305e44e8406384ce018c15841278c6a0b1a090c64106c1037e5e28b5b04822d1205fc76b03a602d204bd2a9012e551c08a82348167112c377917509aa124c9a9404b800601ac02585e315ed012e025939715f101fe8a880e6809701ac02585fd0005012e001804b15ee01c62f1806a809702cc57a86ff0f6a1bcc9dc83b300962bc403f87470e9a1de43e58019126e24cc91e88e5212a2b8c00183e325ea0e34346825500e22b9c25182c480e301c4b70407f80962bc432380b315ea4ee437987b500d6000c02d893500fe48f40518ae30442153405f407f81662bd403887c900320f4406f8aeb00fe2b9c290827c81bf2bc4035854d0ad62b8205fc0bf15c1012e025867d15e5012e22591b500961e845739217148a2baa059c06b27be03dc57b40a393360d244c7406b80d62e9457682a3014646d40358aed01be000407389df07ad028e576806b174a028c5bb80b3056504763c08b3a81671c0401d87e900062e9c06f82fb0a42031c3ba877100322e8422588a5040615fc97081370401028e576806b174a1b5c0258ba101462ea43f48ba701be1dc4516892b11ca047400140a380d6021e5d2821915d901ae57686e90166128c2978e352c6245d42fb80a3174201ac5d493df174e1dc491097a712461a3484090ad00ea021c5a840df87660f149dc8ba6816702cc9ef8ba681672bb43708b7700d62ea43858151078a2d443dc80b3042e1a1c4cd80031742037c5c840b395da00643ba80b3167501ae57687eb174e01ac1e287ed000101ae1eb806b07b1047657682fb029207645bb8111812602d205dc8a5174101664ad8019800604440018b230032178c59640199656000c02c82e316364ee41d98b1d02162c6400c8b2f164618441f180bb162e23943c0831f050d042e0858019165e5be456f821927be2caa02cc059000504060608bf880b304740808b1900b22cac00c8b2f04325be456f4101823a2cac00c8b2f1646000c0908b2d00b608644998adf212a1bd43e383b30bc21ed458d8d75020104760018111823a4f7c59641018d1a39f458b4019964600643f48100821b2aac00040199b7e0064b8b8b1c8033000c58b8a470d1a00645908601021a2cac2908701024e2ca4088849f1645049e346810d16561c5c8d9840516320be4153800f165a07f408f411188ba22fc144410d9b7e0434523868c821b000c00c8b211b7e5c4c58e8b170cfe2ca414488fb235e248458d91b500b3047459640198f2204340908b2d02222cac9d3890f247e01642a9801903320042088c121165a043408882e3236a2c6a090c003023b178c5914111a37604363f4810b9646040659680f78bc6000a02cd3df00b103d62ef800281e318a43ce409b8712026a077cb6f05c62f02074d54b0cf102a6165831080735dec569403580721f0437386b10f8a0f2c8da94a90f6a000c073803523ba06040548db7001609fc526814f01d100d6a5487c10dce039c00180390f8a0ecc1e591b5081a03bc5a18b6d17862d6457a8d6d04c25a3c8d58b7f0e0a24ec5dd91b101aa00d2077c7c5236a1f0435886e700720f2c00183b329520cc48ca80ef05c24b9407896d505f6003c8cd8a692ef6084427040f18432232a077cb3315ca2dc4b508b4881d334dc52940e78622035c007403991421f0437386b90d621f141e591b52952026c0748039001e039c06b83a10e0e0bb201cd4a9236a1f141e587c10d621ae437388a1013603a401c91950f6a0c448cd8a692b66389c6608d7109c22724533876f0f3e0d62073d4a9236a1f141e587c10d621ae437388a1013603a400780d705da1b1c20c8e2681af1a3406b80e681d35dec1c4919b1a6e0bb4667844480731f14a5491b50f821b9c450809b0d721ac48ca80cf0f1a5dec1c4919b0a76) (ReplayFast.packedGroup 6 0x4d3469f84f709de37540d889410259045e08e802f0c4a000cb4c84ef027634fa083c11d005e18a40cd862500061bd413b87b5020e1a34b4c8d750e42557427783031bae0572083c7ef005e017c08e8347269a033c078877f0f9e0a4449a887d251a2cc2078c2f9023a059a029c11d005e18943148bd5000606541a3814f0dea1ed40e68ca90e6e02f4280868d04aa4d3469f87ef019e0be475e886b10de425449b94b124fe2d72019c6f50f8e06541989405023a00bc37a80530c52189401984f709de30d439b4033823a00bc0298629079a065419894050006053c0198ca9199e1572019c11d005e18a40cd862500060cc413b87b5039603c415b96991aea057425484ab09fa0a846798cf90066290c08b8119265208b2078c11d0815014e1e6819506625014001814f01e20d9c0ca8331280a0744083814f023a4f7c20580d9033e2ac429d8053028103c608383cd0006053c08e86f50f6a03c41b38d21081d067e08e86f508160b9461a40f1823a00bc07880b4832b52a400c417b9b66000a0abc003023a2d445ae856b166101fe08e807f1771033e017811d068e033a09fc13f16e104ae095841d082e30e20a7c7a1282d04fe1488b48819f2f0c1488b58815b4a445f140538f6a12fc55889f504c900be067814f015a5be4a5481730006066c02986f504ee1ed45e6802f14be4cc409f840b03960adc0ab8c6f091254cc2d090db053a1d0c0aec15d026205ba0abc6f50f461f0209fc14f019e02b40178a5f2df252a409d8053179a000c09f8a971a2a11b433f90df0ab904fe998814f019e02b40178a5f2df252a409d8053179a006400186f50f6a31bc3f784890b4219f43358685263604fc0ab86cb04c609e414a868d022e4934327940305f213546da4157815a5be4a54813b00a62f34631814f00061bd43da86cd055e12b4260855c827f1d0c2ae402f805e014c3b0876d0dea06cc2da402f815a5be4a5481730276033c0a780190006014c0ab94050392067c2cc81c7005e538c09f82e70d1a05ec54b8d150a8615720bdc64f0842222a09fd4070ab9033e05696f9295205cc00c80530eda1d8437a813f032a16bc2dc90af019e05ec0ab928929c607ac09d87a5005a08ac2054195832a1bd402992cd0367033c3e34195a95205cc0a796f90006014c0cf9775179a063423180ad2df252a40b9813b00a600bc0a7800311fe0d9c20581c527f6436a0c6cf0106cd053e0a794a902e6187c09f80ad2df20064029876d0ec206342d785b9019e055c94494e3199e102c3d2802c831b52a405681730c3e5be4029818d0ec21ed47a68a62831b11940a781730c3e02b4b7c80530ec252a437a87b502ae09e47a6840b09fe074a0a7c1730c3e000c02996992662033c88184ed06cd02b6b9581730c424f84a54800300a61bd43f482c118de033c54b8c0917da440a008c7b5015a00446ca405380a60476a5486a90fd22f8a00bc7b5002d014e3da899b295205cc00c811d029e2e1c3bd805327be2e92029d4a900321ed43c6876f0a8e2ea43d7805b167624d449983e906ea1e0418d887d13ce26341b68b511742084c02988830319053e0a781f2831b06340ca414fa952006400187b50bfa4f7c0d780f50eba2e2c0a78b4d0dfe24dc18e86bb166e4edc472868d0d3e35d4b708b72835f177c07f411da95200643da878d0ede151c08e80030bc2177c5b0411d8dea1f1c1e683b317522d445c3831d07c61dec08e86a080a7099c0294031ab96063413a4013806200a400941ad97062efc22e8b9c83571ecc38084992cc61ca20d4c259076e1ecc380852105f6466436b8909212a2184b31923b071a568424c849d09420c8c19087f310c506265cc81891739069610c8b46834701545e1418f97862d644778b8a82cf2d740a5ccab168d047ea558b3082270c7c10d87090835023e4f191ed1b7901fe39187b5079e0f3400c800302962d5449983e3212a52c4556868d0d3e01fc6ba8b690bc22e8203fc723029624dc47280032dc22dea012c6fd1c8a009200ac331031e4e5c03f811f011e33ec3f48014811f1fa413b83310225005613b8167002a0bd4047411f84ee295a03fd3df0fd21e2413b807e82270bec089800f0e3e41ec8f9811e831f0e143f482770662063a0d0d3df0fd209dc13f82fb2336003a0cfc7ef0dce3204637419d87ea555484b88f283330fa459a41978c823562084c7b50211063e1e88dc90001062610c8aea83030f0400c417f810e2ea20bec2e302e905de1f18893254105d65b8821915c905ce00280b482db1fa401a416ba1061f3a0a2c3a3028900d601a8be282cf005434641518e3e44aa044c0891ef23dec2c18f748257571420984191fd5048e0d581a11dd5041e37c81cf0169034604894b70322048c0cb40698f2e1e94034404b80962ba2064c8f10005026e5b282e3174902167868edb066e3bda03dc0b300f645d2036c60103e9010619287b9010a01040368c51220a0c941d780c902a2560c06883250f721e344cd8c5501364dfa068c04100da05443a286e92b063db46289105064a0ebc064816702561e240cc80d1252e025c0834167a2f6030a064c67f0d2206fc0dd81c3189a03220a8c04100da19fc348832518a20ebc882871302d627cc0dd81c301933a9c0ad40858f4e054203bcee315a501b604280c90f7201b409b813500ee)))) (q (q (ReplayFast.packedGroup 6 0x1fc314802f062204ec87d88a280ff00bc83d831107b605cc06c8ace80a70d1c01786251d0e41dc8da80c8806b00bc18880030b021c7c39086251d0e0e82004c03500122ea401793df010d00d63f48034801301fc3f493df00060024025c5e1008b00bc0294009800618fc022877f000617e43e78933212a153449c88c927be00242c0802f230e050c07a804b04324ee41d980910112035a048c21902861f3c4999095126e21bc017816b06e6022434683110e1a28440758b42811305cc379802f1952060c94f839500ea2dfa022c07f27be00242c0802f17862be417d804501121e848024089a77200bc37980030f6a0c4408481270c4a1c846d0902e80ff46d401a93df005e014c2f08002806b4f7c004802f01ce1e2453a4033805e0cc452b4009800600d42f0802f0012177c0374009806a000c2ef93df0066000c01a85e104322db437987c707661dfc30187cf02e624cc84a808900fe0e6c004407f8d5a086403f8b58811300cc9ef8003006a24e43fe85e104322db437987c7076605cc3bf86030f9e24cc84a93e70306019c5ac825900ff46745a1406f80962b92029c17516d900d601980030c061dfc3e78933212a24dc437802f010e2bb442583b3006a05cc2008b51167609648ce4035805e021c33f8ba315da1a3449e8b3a8067000c0198ba9006a1fa48bd8ed7174900d60198ba900a600bc01a93df0621014e3ec802f15da00d4053868c806b000c2038208806700cc02980350816000c0c181730bbe019a01ac07f006a1fbc15b802f0066014c57c80030b021ed45e182fb00de189431481c903961364390819b08022d745a3968d04b235b414281dd111e42b443288972b421784211950b260a2dc440986f30946216436680a905b63b7c10e8ef880df014c5e1806f00ff10040b9406f805e00cc0298af905f626144c08183000617e42c08b5d19265a340c281a904b22e0c5a392e50f0e35b4447888d14c62194462814327f256848b085e1260a03b476d40338066014e0b68049880a05ca019c0030bbe17845b893b900662d741cd806702e500ce00185e116e24ee41d9802f15f215342fc923b04b2223c84588e50d4600cc9ef8bc2806719048cc402fadf252a401794170fde00cc08e86f5068e006434680cf05f21c0c3e383b30092047c5ae40498522052a019c033005e1ed4024805300de0224200807f079e345454b809101ba4c243cc879f1aea4f7c2a1815a812301bc044804900fe0f3c54b8d150802098c37a81b5012a0abc04891f2812b01bc044807f079e100402488e901232f8c019806f011210049ad802f00ba014c02487b50fde22541b382c9156101fe03780890802012401986f50f6a1f0c3cc8dcb01ba01fa044c06f009200cc37a87b503264914948889503222b0c048807f85ae49f2037c17300a6012408e802f00de0f341a3807f01121e940834089a0d2021620c800e80ff1ed403783cd079e00cc029804900fe3d9c44a8be280ff0c041e78905009101be0298049006600bc37a87b50f861e6444a806f06163d9a037c02f0066305c02487b50dea1f0c44a82c90f4a212c02e805324622a5c68a854300de104c51c405384c600cc08e802f0dea1ed431486250a02070cb4c95572aba12a41218053079a0252024c6f50f8e0adc019811d005e1bd413b87b5079e0f341a38193033600640248301053a0a5c029807f037e0b5c6dd8115010901fe1e680490602014c14b829d079e00cc0c98019033604740178347056e09dc03f82d903aa5014042cc650262021203fc033023a1bd43da8dbb022a04ec48e405380664d6c0c98263023a00bc37a87b50c4a070c390955708c2372a024c033079a064c131811d005e1bd43da80490c4a14040e1955c809300bc1e680330326017c02e84b5023a0d1c13186f50f6a170c8f483db037e06ec024878b0f2e02c40298a6f22b1014e0658721031a1084044404980660f341e78019023a00bc1a385c300920f6c02f84b503061bd43da8dcb0ede1bec38d87210a8e11cc1458983035a05dc5a88395169501261e683cf00661ed43b08f4c80670474017814f032a0d1c001803300a60f6c05686290c4a03c402496f900be1dfc3e78935126621f484a80b90d1a098cb4c93df095601fc5a88ba516760ed437f9773256652aa03fc87d005e017c3bf80030dea15342f085df16922db45b08b33136608d48b997730f8e07b403f40b9866204fc2f082d48093047401780ad0c4a014c3da8d750816065400180f1023a00bc1a380ad0c4a1ed46ba868d24fe24d443e862904ce0f3405c80490bbe2e8c5158b3a81e302b40ca86f50f8e047401786290c4a1ed41e681170fde068c078868d1aea031208bc3cd06622f8a056c195066202b4b7c805307b600cc001811d005e06540a7805f022e0ed408c8a95284504660ca814f0066014c001802f0fde04741a38119171e0d9c549857f284218fc6fc89f901da3d4a08cc3db022e0474017834700be1dfc00183b5063a1d64a0087ef06ce145c08c8561031d0466017805f0efe15e42bf8547136604645da817b08962db208cc517023a00bc1a38560822f00bc02f800316a215342f08b4902ae03d45aa8b4d089615fa029c14f17aa014c083c00311fe047409d405397aa000c0ca8331029e047401787b50c5218940298143038e041c94481170d1a) (q (ReplayFast.packedGroup 6 0x2e82020c7b70e3e2f9c2538497080e098c27384e908ba02f45d182f1019a089c12f8171026608d201fc1170fda04ec020867f01a600fc5a38b4110321a1c59f40d3822e1fb4020867f020e04ec001808b01a6046449986870ff20474492811e823b0ee40454119a362455c3038b7c820f0104038867f022e1fb4089868d0276000c18282630d221a4c39e87a10232378c08e840d020e39da08ed6ab01b2187c87186bc8233045c3f681130d1a35d406e40d3822e1fb402080cf9be2000a020c67f0082025408b87ed00fa044c34680030116021c38293b72d1e0954356809b019e011408b87ed00fa021c09d80d304265da2069c1170fda044c346809500fa022c02087052d1e026c18293b70d5a1e0418f813b0eb2449c44891af0e2a000cb5a95492d46103405e80d901a607140e580850c0e13ac4ba8457059e017a067c3050dd6025403e87810e2a04ec15690c52d6a5a8c20680bd01b202140678641116d010608b87ed00fa044c346871500060ecc02086eb060a098c156867f218a5ad4b51840d01b2072c06787a31401045e08c8117023a45ec3e6868d011614e42048095010a188402f88fd0cfe021a08ec6870d1a000c045811d023f178c5d0411daaca361a08cc1170d1a044e04583f102261a1c08c8bb92aca2d1a08cc3b904b6219c38686d9276e2cfa089c25b00fa0254386878122be4edc49b893510de21f433f8113010d045e0b18715002e1bac1828bdb1ac6098c086867f14de5514022834d000e25f471f96a32d6a28a4278917b15a104561df80868117000c229808a81832bb404d80bf8bce17a403740a58246029203ac0c1017e01d42a688c680e301c406e4111806603fc000410d8e2a1bac1318bdb14de07e2009c7b90792004a084c3c9003101c6001807101a1013602685e31909041e3218e7a80ef28e403b40df8432026a004c00901bd03fe004894881f7002408640ef801203ba07ac0090f05038e00480e281e30024b2840ed801226d2075c0091f19037600481b681af0024b0340d580120c4a068c00928f102de00480b6819f00246a440c980121fc2062c00907ad03060048cec817f002467140b98012321a056c009192902a60048c7c814f00245d3409b80122bda04ac009168902460048b9a811700245ad408980122e32043c009177902160048b80810700245b7407f80122f0203ec009178901d60048cd680d700246474067801231aa027c0091b0501360048c96809700245db404580120f52020c009074500ce00483d8805f088c09c402587920102010c009041d007e00480d5146e0f8c00f8ced04a64eca00fc00901aa28dc1299156802f00240a24015801200641ea800115563c8a008c169003d0026004802f00062bb42ef8003005e002457685e100dd00260198021001203fc0b68b8e801300240228015003100260228033004200245ce802516ba00440198009173a00945ae8b470aa6011400c801706560cb42e58ba9004200bc5b8804f09361b8c5e1817d02f2012c5df80c10f25012e0198ba90f6256c41548bb90d1a1bb44e84025806600245ce855317521ec40228003005e1ed41c2825907a24ee44258b711786076424d86e305f605f405a802508662efa022c03300121ed40228b9d0096028c9dc404b808a00cc06240458006002403e80030aa621dc3c88cb715220b74b83403380ea0064022803300ea00bc02283d12772000c10c8db4808b01fc02587c9004200bc022806b009e0132022c07f009601d400187c9004217840228011a772154c3c6898f1056019c0084045808a013e3c685530f6a212c3f7882b040a019c027407f8f92002401793df031101d6001800900ea01f602f8b9107964ee44eb407584322a44045804b800600840178b8701fe17f45a69589033a2cda010c021236a1fbc3f480030bbe0132010d3df00962e94025807500fa002403f85eb16c633dcb9580211a6901fe025809a80fb00246b78d2d1a1636243718259076e12c417d8d8d0dba5cac1f08d470a3606aa03ac04b27be01d401788890fd2069a03ad3df00960136017817e8097012c2af80828097000c02593df0089012e9ef81a116d900d603e863902a500a6472884d2bc9002601a8029010a002201ac1730fd2002409d87e9001204bc3f787e9005200241ed802f0f6a09b4896882d006a1c6c135808902fa1bcc07d4035805244b43f787e9006a00240018581005e02241598ca3009a127c290804b15f206b48cc80539222139a025c6ab009501360cc8b82809700bc5dd821915e500d60018581068e01b43028110805300d43f78053006a00241ed8003005e0c4483d813b011209b415980290ec21e5c8f783b1079643a49a381ae805300240298035027600bc188807f0f7e00a47438075233500a63da8053006a00bc83d80090b0204ec03f83cb18be47cc00c87bf1b9a0224159831107b6000c0d7804d0052568c19593f50336021c754804a810f00bc18882b70006065c6a98375034a0572026c02f009a021c094817c810f00bc03a82250c4a52dc06880be80ff04ec017907b06220f6c001957f00fe47cc320882480ff00bc9dc919a80a71fa401ac00907b64f7c01a956327be00bc18880090b02014c03f919b0de601d409d407f805e4f7c188858100a6002403f862901b2021c4c587c08113051c5e1408780a6) (ReplayFast.packedGroup 6 0xd9c00b800c803b005415b800f0622007414f802701a200bc06e40278f121ee43ea8c3118aa561200ec015056e4a7400787b90f120c449188c5f2a3a099c1d4916703fa0cb400e87d52b0a36bc05a83eb0059007602194b3007e4cdc0068077016a00e400c401580860be400787890f72005400e80270fb201cc6568c552551009e00e80150336003c15b87890f7239bc233947323da087ca59839b074a3d8403180ff01e201a401a401d802a066c3dc801d008e032c001401d801e1f6400a819b056e25cc00e80a5229e459ca8480031562388a00ec0272a12038403c801c804f057c0b08079004d005600a80b5080a012491880708093000c049804300321dd438185e300a214845bb4015816a10140078043002a1e94005812a802b000c202809300861c0c3c487b9012a0f948028085014e14842fd849f2006401c5588621012200546e680091ed6586c2c38052801f0124007402b8dee00aa028c01f018d013e00f8818809b100c0a8402b805602ba022c7ad126a24cc48b87f90d321ef2021cba501ca01fa020c7d5001d00de4528203049a112c3778041241615fc2ab817122ea1354081803680832294101824d026a04dc0b8807a807f4d5ca8480d10aa6233c2e5866d0aed00e6aa783351be900b6016835d0031003e01f87890fc21c7453a87cd008a003c94e93370082010c01c977b00b900e601c808f251e0272020c7cd008200fc006804c808b01043e6803f008a01360278d790bc635ca022c041007e1e2453a82f9015231e42f18c76808703f49a5404180861e248d9803f0fc21c74152800d0b760114001804124d617dc53a87cd2d0a013422e905d1fca57c410d85e300e9013666a83e51fc501168d987cd007e010c0068bba8087010c3c487a90006010401f87e10e3a29d48d987b72d0a0c2c022804d001e0ae4028404da80e5dea021c03f0f121f8438e91b3269101060208789008629d43f086b10d7e01ac8d98c8b0e3a31a44ba88f511ce49ac2fb845d11f646bc30b8c610df61b4c893890b0e4a145c0268c890f9a02cc9e2404d8ee256ec33d4045a3ca4172021c0410f121f8438e8a750086148463385e300cd010e02087890fc21c7493585f714ea46cc02180450bc6319a022c24b1216449c2f189a8808702b403380b9093e0efa020c78914ea1f340268c8c807f49ac3108172804f009c06d403387d224d449d887d11362afc211821305e6460a000c01f000100be3f3803303f64d0c0218789296645ec55880330f6e31542b9802e80671f9c3c494b30f6e31548bd935700664cf401f844908961a5201fc789296645ec3f387b718aa00cc35f86b109aa4d4c2e8857e80671ac404f4031925a24ec8494025818a32dc019401f800e0f0c1e283b90766042c26d8005016a007c01f8a230082004c20295b70f72000c1a380c300d200941d08a7f020a059418a401380621e340094041878a030201fc007078a099c05f8aec8047179c037401fa462030200bc7b90023266c06840098da61b440254007800e00240648795007d002600380030082022c3f6800900be029c00b96150d1a01fc02a8085012a148424f8011009619f404c8086802f010412b40098082001c04582570fda000c02a80a700121e1c04a40098fda01fc07780850c02148424f801500961b4432387010f661c9400489090136096484440158cfa0452008c6470da22002004c0850e02148430085810f121edc2a6849f0bbe02241df80870e2e19f402586470da22004392868d12162f9c4d9842f094a129c00c82270021001e00180410116001c3c4811700fe005c76b80150012017c0068a4d012a0dcc1bf831f07ba1e1c12b8623237a03bc042868d0dee1c0412d82f901e621fc007808704264cd49a587170cfa10bc07484d708524fa2004c0410c42095a003c08b01f6010404a808b008201f41f180070efe000c30187cf126e239400b825700121d6c3c58087003e01fc089868d04c60c14050897d148a5aac042401f948a021454280990502020a004c041000601f404583e304ae001c3bf86030f9e24dc47291a70b02005c01f807f0012007c28b8521010a128c01180870cfa012c36895b9151a1a34179826301b25aac42d8248804702643d5868d08ae33a200fc77f0c060c7c1f187cf126e23942b0872d083e5002004c0830bc2029a003c003008201f4045805f0f1a00fc03f805b126e2394004809504ae001c04180ef01c6149c00f80aa8013020403c85cf04d1001e020807d0116095c02f878d007e01fc02d893710de005c02287a9000e1734030868d081600242918183017a008a022c041000601f404583e304ae066c18f805f0f1a00fc03f86ff0662005c1b98aa90286252c022840b04c601b40fb834f06a201849f585cd09263ad46528ea3011a3a72036c2830112177c05340458f1a3a047a5834513363422020c00300da01c4020810f0dd600fc3ad87610ebe1e2c089868d04c61c541828d6302e6028486296a32d6a06fc0e280cd14de551407a8045024a07fc0b880dc819b1e545ed40a18eb61e54086406d8082043c3c4803e808301c4045804101ba0ee42f18df101a20f8c02d806d12650106068804102e501b63fc83bd0199010606e807101160ee405085e316ee0a9c38085210d1a585402f800d00da010445887f9086e03364928019213a))) (q (ReplayFast.packedGroup 5 0x8c04a800b08020094346873f1456012c51f80188053001c002807d00b624dc47281730046100434682f90e06038c041872b0a4e000a011c173000e0014011807d0dfe016c49b88e5005600a407195b90e4e29ac346402b806e008c04880a70a9a001c002807d01be48c400c805b126a1dfc3d78085093e29142a080870306035c18c867d006500a601b8007000a008c03e80df0dee12bc04880a70c1a153402d8935118a24dc47291a704ce1dfc0b9819b0f7213648778d75010e1a34ba382f908b61cb467a88208047001c002800b0072044415985e902ea008c57c85e7171e00a40158bb8807300dc0038005003e48c400c8d01124623540aa8b9d12521dd401d87ad1752153401c818301ae0c645a395c312b604f201cc037000e00145d48b9d0f7200e201dc00700161a3401287d12462006201cc5e916e20d1c6ba93e7093e2e0a011c219004500de003800b01a21ee4141403582aa0424000400b8016001a019c98d009500c600880dc80170014005402f87d2007cbb988810c6a00c2014c2fb003e2494495877100521a949e4402da7a2010a002c723000900ae3918036804f00cc02140258e46039a00ec02b0085006e02b8042802f36e40214015a2f6010a008ccc90085003e3438042801b19fc021400b8e460322002c0dd0016024c00b92750e3a010c0068403000a006c3c4826d0946366406895a301d600940b480971a320bc455280148017003c3468403001601c400180a7002e006c2fb826d0022002c0028043004203ac04d808501da060c17d849f029251dc9f340118f12001400580250aa60342005c0dd0dee046c002923104ee010c005800f0022066c001868d0e3e006c0f880d70382013414e940702b90046007801100361a32008c0dd2b46046c3dc862700220cb40208214802b0b4487d952c800b001400a4017801e1a3200ac0dd0086034401d855504ba02d2007c003056e00541888017005a003c1339335253a010c05a802f0fb21f5c0138035003a0eba01ac32b065a085406e402fab963c6406b82bb065a0562016c2b7002a0c4400b95cb001e4cd494e840504e2035c06e832d042a1f5478c81d2802f003c00a82b70622099c00b809300060374016802f14460a7c3ea8c31092e3a3c1d980430c4200340c592a9266e1c0c058816f057e00d44ec80d10bc602ea01ac3e5012900be00b802d037a003c3ea809300860adc00a831105c6101491893370316000c19581fd1ba608540908b32805b005415b80170126101494e878911be00fc01e401d80160d9a00bc015056e003c021801d0fb21f5c1d28027002e000a013d33506224cdc6cc9354802f) (q (ReplayFast.packedGroup 4 0xc004809b000217f4007868d24fe24dc4378095127a0032007c0050006003c19295930802060c04a957f000a002c03e85fd0f7200041f485e11272177c04187fd0112005c24b93e701460242006c00d010d003e00480050136060400c800b00fa000400180a7012a17f40a6837506365cf4346826d0802009a005c0010016001a004c007000a0004004807d001700b40b940098012001405380010f92099c3dc80b701aa004431282831336172c00e81868013001405387b104ce1ee4000801500fa02dc00180d5020217f4010800f00221dfc2a6804b010a127cb978935126645349f381832b96016404a4005800a000c0048244800b01c4003826700061ee40008005006203dc5bb4005800a00042f1913f1266007c3fc8925001e2e82004c00301ee2cec002878107d200240b980070f72007c07b800115da004c3c680190eea0194017831b05e600345d1962f0bde013c10d804516ca2e843468547003603e2004c27700e100160b98001000e00b406740018016001c0028173004610043468025001200a45a38001060e0422014c009000e002c0b98023080200d40124009800e001400581730046100401282670d1a1ee403e805b05f224dc47280290dee00ac04390ef0cfa02140048149000500ae003800500fa016c49a887d02e6) (ReplayFast.packedGroup 0 0xb98007000a029c002800b00fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38349 : (runProg 6 (evenMask 217) (s38349,get4 s38349 0) p38349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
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
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h91 h96 h109 h112 h116 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38349 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7651 u64 64),(R u1 Z5 1)⟩,⟨Z897,Z4306,Z897,Z897⟩,⟨Z1593,Z5063,Z1593,Z1593⟩,⟨Z2406,Z6238,Z2406,Z2406⟩⟩,⟨⟨(R u68 Z172 68),Z3579,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,(R Z4626 u109 109),Z1093,Z1093⟩,⟨(R u4 Z1836 4),(R (R Z5285 u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2699 116),(R Z6600 u64 64),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u68 Z372 68),Z3803,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1209,(R (R Z4772 u14 14) u78 78),Z1209,Z1209⟩,⟨Z2018,Z5540,Z2018,Z2018⟩,⟨(R u53 Z2809 53),Z6972,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4045 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1436 124),(R (R Z4857 u14 14) u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u57 Z3012 57),Z7254,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,Z7691,(R u65 Z25 65)⟩,⟨Z941,(R Z4366 u91 91),Z941,Z941⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5134,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2446,Z6370,Z2446,Z2446⟩⟩,⟨⟨Z225,Z3633,Z225,Z225⟩,⟨Z1118,(R Z4672 u112 112),Z1118,Z1118⟩,⟨(R u53 Z1887 53),Z5329,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2726 53),(R Z6686 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),(R (R Z4790 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2038,Z5583,Z2038,Z2038⟩,⟨(R u117 Z2848 117),Z7041,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 Z708 16),Z4114,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1481,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1481,Z1481⟩,⟨Z2226,(R Z5849 u112 112),Z2226,Z2226⟩,⟨(R u124 (R u116 Z3095 116) 124),Z7344,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3446,Z7735,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4486 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1736,(R Z5177 u112 112),Z1736,Z1736⟩,⟨(R u46 (R u16 Z2469 16) 46),Z6450,(R u46 (R u16 Z2469 16) 46),(R u46 (R u16 Z2469 16) 46)⟩⟩,⟨⟨Z301,Z3692,Z301,Z301⟩,⟨Z1146,(R (R Z4733 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1954,Z5407,Z1954,Z1954⟩,⟨(R u117 Z2745 117),Z6823,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z3978 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1315,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1315,Z1315⟩,⟨(R Z2080 u112 112),Z5719,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u116 Z2904 116),Z7128,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z746,Z4174,Z746,Z746⟩,⟨(R u32 Z1511 32),(R (R Z4899 u14 14) u78 78),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2264,Z6050,Z2264,Z2264⟩,⟨(R (R Z3205 u110 110) u122 122),Z7514,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3528,Z7784,(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R Z4560 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1789,(R Z5251 u112 112),Z1789,Z1789⟩,⟨(R Z2611 u122 122),Z6506,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z332,Z3743,Z332,Z332⟩,⟨Z1172,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1172,Z1172⟩,⟨Z1986,(R (R Z5484 u91 91) u109 109),Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z6906,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4012 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1346,(R (R Z4839 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u46 Z2141 46),(R Z5772 u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2938 121),Z7215,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4238,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1556 32),(R Z4971 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2350 46),Z6134,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3259,Z7599,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3355,(R Z7659 u64 64),(R u1 Z11 1)⟩,⟨Z911,(R Z4326 u91 91),Z911,Z911⟩,⟨(R (R Z1600 u91 91) u96 96),Z5072,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2411,Z6254,Z2411,Z2411⟩⟩,⟨⟨(R u1 Z180 1),Z3589,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,(R Z4642 u109 109),Z1101,Z1101⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5292 u112 112),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2704 116),Z6618,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨Z1218,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1218,Z1218⟩,⟨Z2023,Z5557,Z2023,Z2023⟩,⟨(R u53 Z2819 53),(R Z6981 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4062 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1455,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1455,Z1455⟩,⟨Z2207,(R (R Z5819 u109 109) u112 112),Z2207,Z2207⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7264 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z7702,(R u65 Z29 65)⟩,⟨(R Z964 u91 91),Z4384,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5149 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6398 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩⟩,⟨⟨Z251,Z3642,Z251,Z251⟩,⟨Z1122,Z4688,Z1122,Z1122⟩,⟨(R u117 Z1909 117),Z5339,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z6742,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3876,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z4794 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z5670,Z2052,Z2052⟩,⟨(R Z2882 u52 52),Z7056,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u16 Z712 16),Z4126,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1495,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1495,Z1495⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7367,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,(R Z7747 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4510,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1749,Z5188,Z1749,Z1749⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6462,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z310,Z3722,Z310,Z310⟩,⟨Z1155,(R (R Z4737 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1966,Z5417,Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z6843,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z514,(R (R Z3986 u14 14) u78 78),Z514,Z514⟩,⟨Z1320,(R (R Z4814 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u57 Z2086 57),(R Z5730 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z7142,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z750,Z4190,Z750,Z750⟩,⟨Z1531,Z4907,Z1531,Z1531⟩,⟨Z2270,Z6074,Z2270,Z2270⟩,⟨Z3211,Z7536,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3536,(R Z7795 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z4574,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z5261 u112 112),Z1808,Z1808⟩,⟨Z2639,(R Z6532 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3763,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1177,(R (R Z4758 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2001,(R (R Z5493 u91 91) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2782 117),(R Z6916 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1358,(R (R Z4843 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u46 Z2149 46),Z5782,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2942 121),Z7228,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1560 32),Z4998,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2356 46),Z6158,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3291 124),(R Z7626 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R Z7672 u64 64),(R u1 Z15 1)⟩,⟨Z916,(R (R Z4340 u91 91) u109 109),Z916,Z916⟩,⟨(R (R Z1604 u91 91) u96 96),Z5087,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2415,Z6274,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z206 65),Z3595,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,(R Z4652 u112 112),Z1107,Z1107⟩,⟨(R u68 Z1862 68),(R Z5297 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6634,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3831,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),(R (R Z4780 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2027,(R Z5568 u112 112),Z2027,Z2027⟩,⟨(R u117 Z2834 117),Z6998,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4084,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1471,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1471,Z1471⟩,⟨Z2216,(R Z5827 u109 109),Z2216,Z2216⟩,⟨(R u121 Z3037 121),(R Z7291 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,Z7713,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z4400,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1700 65),(R Z5157 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2455 46),Z6410,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z270,Z3682,Z270,Z270⟩,⟨Z1126,Z4702,Z1126,Z1126⟩,⟨Z1928,(R Z5366 u112 112),Z1928,Z1928⟩,⟨(R u117 Z2737 117),Z6795,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,⟨Z1288,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1288,Z1288⟩,⟨Z2060,(R Z5683 u109 109),Z2060,Z2060⟩,⟨(R u116 Z2891 116),Z7108,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z716,Z4146,Z716,Z716⟩,⟨Z1499,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1499,Z1499⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3491,(R Z7758 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4524 u109 109),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1762,Z5207,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6481,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z317,Z3729,Z317,Z317⟩,⟨Z1161,(R (R (R Z4743 u14 14) u78 78) u109 109),Z1161,Z1161⟩,⟨Z1973,(R Z5452 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6869,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z520,(R (R (R Z3992 u14 14) u78 78) u91 91),Z520,Z520⟩,⟨Z1328,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1328,Z1328⟩,⟨(R u57 Z2102 57),(R Z5737 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),(R Z7162 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z754 u80 80),Z4210,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1547 u78 78) u96 96),Z4936,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u124 Z2282 124),(R Z6100 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3235 u64 64),Z7568,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3543,(R Z7831 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4592 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z5273,Z1816,Z1816⟩,⟨(R u116 Z2648 116),(R Z6566 u64 64),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3780,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R (R Z4762 u14 14) u78 78),Z1181,Z1181⟩,⟨Z2007,(R Z5504 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2786 117),Z6929,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1367,(R (R Z4848 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2166,(R Z5790 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2951 57),Z7235,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z879,Z4272,Z879,Z879⟩,⟨Z1564,(R Z5021 u109 109),Z1564,Z1564⟩,⟨(R u46 Z2365 46),Z6178,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7640,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7679,(R u65 Z21 65)⟩,⟨Z928,(R Z4350 u91 91),Z928,Z928⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5108 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2420,Z6358,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z213 65),Z3615,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,(R Z4668 u112 112),Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z5309,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),Z6664,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z4785 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨(R u117 Z2844 117),(R Z7021 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4096 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1475,(R (R Z4872 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2222,(R Z5842 u112 112),Z2222,Z2222⟩,⟨(R u124 Z3085 124),Z7335,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3430,(R Z7722 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4418,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,(R Z5170 u109 109),Z1724,Z1724⟩,⟨(R u16 Z2461 16),Z6422,(R u16 Z2461 16),(R u16 Z2461 16)⟩⟩,⟨⟨(R Z279 u78 78),Z3688,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1134,Z4714,Z1134,Z1134⟩,⟨Z1937,(R Z5401 u112 112),Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6807,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3885,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1305,Z1305⟩,⟨Z2072,(R Z5691 u112 112),Z2072,Z2072⟩,⟨(R u116 Z2898 116),Z7119,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z742,(R Z4162 u112 112),Z742,Z742⟩,⟨(R u32 Z1504 32),(R (R Z4893 u14 14) u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7503,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,Z7770,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z4538,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,(R Z5221 u91 91),Z1770,Z1770⟩,⟨Z2585,(R Z6492 u64 64),Z2585,Z2585⟩⟩,⟨⟨Z327,Z3737,Z327,Z327⟩,⟨Z1165,(R (R Z4749 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1977,(R Z5469 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2758 53),Z6884,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4004 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1338 u122 122),(R (R Z4822 u14 14) u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2123 121),(R Z5762 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7179,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4222 u109 109),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4956 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2302 46),Z6118,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3247,Z7579,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3570,(R Z7847 u64 64),(R u68 Z168 68)⟩,⟨Z1084,Z4606,Z1084,Z1084⟩,⟨(R u4 Z1825 4),(R Z5278 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6582,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z353 4),Z3789,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),(R (R Z4767 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2012,(R Z5525 u112 112),Z2012,Z2012⟩,⟨Z2805,Z6959,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4034 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1400 32),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5798 u112 112),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2955 57),Z7243,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z888,Z4290,Z888,Z888⟩,⟨Z1568,(R Z5035 u109 109),Z1568,Z1568⟩,⟨Z2402,Z6210,Z2402,Z2402⟩,⟨Z3331,Z7645,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7654,(R u1 Z7 1)⟩,⟨Z899,Z4310,Z899,Z899⟩,⟨Z1594,(R Z5065 u109 109),Z1594,Z1594⟩,⟨Z2407,Z6242,Z2407,Z2407⟩⟩,⟨⟨(R u68 Z173 68),Z3581,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1095,(R Z4628 u109 109),Z1095,Z1095⟩,⟨(R u68 Z1848 68),(R Z5287 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6602,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3806,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1211,(R (R Z4773 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2020,Z5547,Z2020,Z2020⟩,⟨(R u53 Z2810 53),Z6973,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z599,(R (R Z4046 u14 14) u78 78),Z599,Z599⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4858 u14 14) u78 78),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2194,Z5812,Z2194,Z2194⟩,⟨(R u57 Z3013 57),(R Z7256 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,Z7694,(R u65 Z26 65)⟩,⟨Z942,(R Z4368 u91 91),Z942,Z942⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5140 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2447,Z6377,Z2447,Z2447⟩⟩,⟨⟨Z228,Z3635,Z228,Z228⟩,⟨Z1119,Z4674,Z1119,Z1119⟩,⟨(R u117 Z1900 117),(R Z5333 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),(R Z6688 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3873,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2040,Z5586,Z2040,Z2040⟩,⟨Z2859,Z7042,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z709 16),Z4120,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1484,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1484,Z1484⟩,⟨Z2228,(R Z5852 u112 112),Z2228,Z2228⟩,⟨(R u124 (R u116 Z3096 116) 124),(R Z7352 u64 64),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3469,Z7736,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4490,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1738,Z5181,Z1738,Z1738⟩,⟨(R u16 Z2472 16),Z6454,(R u16 Z2472 16),(R u16 Z2472 16)⟩⟩,⟨⟨Z302,Z3696,Z302,Z302⟩,⟨Z1151,(R (R Z4734 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1957,Z5410,Z1957,Z1957⟩,⟨(R u117 Z2747 117),(R Z6828 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,(R (R Z3980 u14 14) u78 78),Z493,Z493⟩,⟨Z1316,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1316,Z1316⟩,⟨(R Z2081 u112 112),Z5723,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2905,Z7132,Z2905,Z2905⟩⟩,⟨⟨Z747,Z4182,Z747,Z747⟩,⟨(R u32 Z1513 32),(R (R Z4900 u14 14) u78 78),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2266 u60 60),Z6058,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3206 u122 122),Z7522,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3530,(R Z7786 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R Z4562 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1799,Z5254,Z1799,Z1799⟩,⟨Z2613,Z6510,Z2613,Z2613⟩⟩,⟨⟨Z333,Z3745,Z333,Z333⟩,⟨Z1174,(R (R Z4754 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1992,(R (R Z5486 u91 91) u109 109),Z1992,Z1992⟩,⟨(R u53 Z2763 53),Z6907,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,(R (R Z4014 u14 14) u78 78),Z546,Z546⟩,⟨Z1347,(R (R Z4840 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u46 Z2143 46),(R Z5773 u112 112),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2939 121),Z7221,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4246,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),Z4973,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2351 46),Z6138,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3260,(R Z7604 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z7661,(R u1 Z12 1)⟩,⟨Z913,(R Z4330 u91 91),Z913,Z913⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5081 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2412,Z6258,Z2412,Z2412⟩⟩,⟨⟨(R u1 Z182 1),Z3591,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1103,(R Z4644 u109 109),Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R Z5293 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2705 116),(R Z6626 u64 64),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1221,Z1221⟩,⟨Z2024,(R (R Z5559 u109 109) u112 112),Z2024,Z2024⟩,⟨(R u53 Z2820 53),Z6983,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z637,Z4066,Z637,Z637⟩,⟨Z1464,(R (R Z4864 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2210,(R (R Z5821 u109 109) u112 112),Z2210,Z2210⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7275,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨Z966,(R Z4390 u109 109),Z966,Z966⟩,⟨(R u65 Z1692 65),(R Z5150 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6400 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3644,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1123,Z4690,Z1123,Z1123⟩,⟨(R u117 Z1913 117),Z5352,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2734 53),Z6745,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3877,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z4795 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,(R Z5672 u109 109),Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z7084,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4130 u91 91),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1496,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1496,Z1496⟩,⟨Z2234,Z5864,Z2234,Z2234⟩,⟨Z3105,(R Z7369 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3475,(R Z7753 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4518,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1755,Z5189,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6466,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z311,Z3725,Z311,Z311⟩,⟨Z1157,(R (R Z4739 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1969,(R (R Z5424 u91 91) u112 112),Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z6847 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z515,(R (R Z3987 u14 14) u78 78),Z515,Z515⟩,⟨Z1322,(R (R Z4815 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u57 Z2089 57),(R Z5731 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),(R Z7144 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z751,(R Z4194 u91 91),Z751,Z751⟩,⟨Z1533,Z4911,Z1533,Z1533⟩,⟨(R u124 Z2271 124),Z6078,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3232 u64 64),(R Z7538 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3538,(R Z7802 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z4582,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,Z5266,Z1813,Z1813⟩,⟨(R u116 Z2645 116),Z6534,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3775,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z4759 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2003,(R Z5495 u91 91),Z2003,Z2003⟩,⟨(R u117 Z2783 117),Z6920,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1361,(R (R Z4844 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2151,Z5784,Z2151,Z2151⟩,⟨(R u121 Z2943 121),Z7229,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4254 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1561 32),Z5002,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2359 46),(R Z6166 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3292,Z7633,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,Z7673,(R u1 Z17 1)⟩,⟨Z917,(R (R Z4342 u91 91) u112 112),Z917,Z917⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5098 u91 91),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2416,Z6282,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z207 65),Z3596,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R Z4654 u112 112),Z1108,Z1108⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5302,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6652 u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R (R Z4782 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2028,(R Z5570 u112 112),Z2028,Z2028⟩,⟨(R u117 Z2835 117),(R Z7000 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4090 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1472,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1472,Z1472⟩,⟨Z2219,(R Z5833 u109 109),Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7321,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,Z7715,(R u65 Z34 65)⟩,⟨Z970,Z4402,Z970,Z970⟩,⟨Z1706,Z5163,Z1706,Z1706⟩,⟨(R u46 Z2456 46),Z6414,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3683,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1127,Z4704,Z1127,Z1127⟩,⟨Z1931,Z5388,Z1931,Z1931⟩,⟨(R u117 Z2738 117),Z6800,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z470,Z3882,Z470,Z470⟩,⟨Z1299,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1299,Z1299⟩,⟨Z2062,(R Z5685 u109 109),Z2062,Z2062⟩,⟨(R u116 Z2892 116),Z7109,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z717,Z4150,Z717,Z717⟩,⟨Z1500,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1500,Z1500⟩,⟨Z2238,Z5998,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7495,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3493,Z7760,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4526 u112 112),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1763,(R (R Z5215 u91 91) u112 112),Z1763,Z1763⟩,⟨Z2560,(R Z6489 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z321,Z3732,Z321,Z321⟩,⟨Z1162,(R (R (R Z4744 u14 14) u78 78) u112 112),Z1162,Z1162⟩,⟨(R Z1974 u110 110),(R Z5453 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2755 53),(R Z6873 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z523,(R (R Z3994 u14 14) u78 78),Z523,Z523⟩,⟨Z1331,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1331,Z1331⟩,⟨(R u121 Z2112 121),Z5746,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z7164,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z755 u80 80),Z4214,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R Z1548 u96 96),(R Z4937 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u124 Z2284 124),Z6102,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3237,Z7572,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3564,Z7834,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4594 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z5275,Z1817,Z1817⟩,⟨(R u116 Z2649 116),(R Z6568 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3784,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R (R Z4763 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2008,(R Z5508 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2787 117),(R Z6931 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4026 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1394,(R (R Z4849 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2171,(R Z5792 u109 109),Z2171,Z2171⟩,⟨(R u57 Z2952 57),(R Z7237 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z882,Z4274,Z882,Z882⟩,⟨Z1565,(R Z5022 u112 112),Z1565,Z1565⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6194,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3317,(R Z7642 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z7681 u64 64),(R u65 Z22 65)⟩,⟨Z935,(R Z4354 u91 91),Z935,Z935⟩,⟨(R u32 Z1617 32),Z5109,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2421,Z6362,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z214 65),Z3619,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,(R Z4669 u112 112),Z1115,Z1115⟩,⟨(R u53 Z1879 53),Z5312,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2723 53),(R Z6670 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z4787 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z5576,Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z7022,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z705,Z4098,Z705,Z705⟩,⟨Z1476,(R (R Z4874 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2223,(R Z5845 u112 112),Z2223,Z2223⟩,⟨(R u124 (R u116 Z3086 116) 124),Z7337,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3441,Z7724,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4420,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1726,(R Z5171 u109 109),Z1726,Z1726⟩,⟨(R u16 Z2463 16),Z6430,(R u16 Z2463 16),(R u16 Z2463 16)⟩⟩,⟨⟨(R Z280 u78 78),Z3689,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1135,Z4718,Z1135,Z1135⟩,⟨(R u46 Z1939 46),(R Z5402 u112 112),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2742 117),Z6818,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z488 u78 78),Z3886,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1310,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1310,Z1310⟩,⟨(R Z2077 u112 112),Z5703,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2899,Z7120,Z2899,Z2899⟩⟩,⟨⟨Z743,Z4166,Z743,Z743⟩,⟨Z1505,(R (R Z4894 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨Z3158,Z7506,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3503,Z7776,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4546,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1773,Z5233,Z1773,Z1773⟩,⟨(R u116 Z2598 116),Z6494,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z328,Z3738,Z328,Z328⟩,⟨Z1166,(R (R Z4750 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1978,(R Z5472 u91 91),Z1978,Z1978⟩,⟨(R u53 Z2759 53),Z6898,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,(R (R Z4006 u14 14) u78 78),Z541,Z541⟩,⟨(R Z1339 u122 122),(R (R Z4824 u14 14) u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2125 121),(R Z5764 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7185,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4226 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1553,(R Z4965 u91 91),Z1553,Z1553⟩,⟨(R u46 Z2304 46),Z6122,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3256,Z7582,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3574,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,Z4616,Z1087,Z1087⟩,⟨(R u4 Z1827 4),Z5281,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2693 116),Z6584,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3791,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1197 32),(R (R Z4768 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,Z5528,Z2013,Z2013⟩,⟨Z2806,Z6960,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4036 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R (R Z4853 u14 14) u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2186 u122 122),(R Z5800 u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2956 57),Z7245,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z889,Z4294,Z889,Z889⟩,⟨Z1569,(R Z5041 u112 112),Z1569,Z1569⟩,⟨Z2403,Z6214,Z2403,Z2403⟩,⟨Z3333,Z7646,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7655,(R u1 Z8 1)⟩,⟨Z901,(R Z4314 u91 91),Z901,Z901⟩,⟨Z1595,(R Z5066 u112 112),Z1595,Z1595⟩,⟨Z2408,Z6246,Z2408,Z2408⟩⟩,⟨⟨(R u68 Z174 68),Z3585,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1098,(R Z4630 u109 109),Z1098,Z1098⟩,⟨(R u68 Z1851 68),(R Z5288 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6606,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1212,(R (R Z4774 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2021,(R Z5551 u109 109),Z2021,Z2021⟩,⟨(R u53 Z2817 53),Z6976,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z615,(R (R Z4047 u14 14) u78 78),Z615,Z615⟩,⟨Z1447,(R (R Z4859 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2196,Z5816,Z2196,Z2196⟩,⟨(R u57 Z3014 57),Z7259,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7696 u64 64),(R u65 Z27 65)⟩,⟨Z947,Z4374,Z947,Z947⟩,⟨Z1659,(R Z5141 u112 112),Z1659,Z1659⟩,⟨(R (R Z2448 u109 109) u112 112),Z6378,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3637,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1120,Z4678,Z1120,Z1120⟩,⟨(R u117 Z1903 117),Z5334,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R Z6706 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,Z3874,Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z5656 u112 112),Z2042,Z2042⟩,⟨(R (R Z2880 u52 52) u64 64),Z7050,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z710 16),Z4122,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1485,(R (R (R Z4879 u14 14) u78 78) u109 109),Z1485,Z1485⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨(R u124 Z3097 124),Z7353,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3470,(R Z7740 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4498,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1743,Z5183,Z1743,Z1743⟩,⟨Z2507,Z6456,Z2507,Z2507⟩⟩,⟨⟨Z303,Z3719,Z303,Z303⟩,⟨Z1153,(R (R Z4735 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1962,Z5413,Z1962,Z1962⟩,⟨(R u117 Z2748 117),Z6836,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z505,(R (R Z3982 u14 14) u78 78),Z505,Z505⟩,⟨Z1317,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1317,Z1317⟩,⟨(R Z2082 u112 112),Z5724,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2909,(R Z7136 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z748,Z4186,Z748,Z748⟩,⟨(R u32 Z1515 32),(R (R Z4903 u14 14) u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2267 u60 60),Z6062,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7530 u64 64),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,Z7788,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z4564 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5257,Z1802,Z1802⟩,⟨(R Z2634 u52 52),Z6514,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z334,Z3749,Z334,Z334⟩,⟨Z1175,(R (R Z4756 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1995,(R (R Z5490 u91 91) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2780 117),Z6908,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4016 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1349,Z1349⟩,⟨Z2145,Z5775,Z2145,Z2145⟩,⟨(R u121 Z2940 121),(R Z7226 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4248,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1558 32),Z4977,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2353 46),Z6142,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3261,(R Z7617 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,(R Z7666 u64 64),(R u1 Z13 1)⟩,⟨Z914,(R Z4334 u91 91),Z914,Z914⟩,⟨(R (R Z1602 u91 91) u96 96),Z5084,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2413,Z6262,Z2413,Z2413⟩⟩,⟨⟨(R u1 Z186 1),Z3593,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,(R Z4646 u109 109),Z1104,Z1104⟩,⟨(R u68 Z1859 68),(R Z5294 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z6628 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z4778 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2025,(R Z5562 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2821 53),Z6989,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z639,Z4074,Z639,Z639⟩,⟨Z1469,(R (R Z4866 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2212,(R (R Z5822 u109 109) u112 112),Z2212,Z2212⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7280,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,Z7706,(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4394 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1694 65),Z5155,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u112 112),Z6402,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z258,Z3647,Z258,Z258⟩,⟨Z1124,Z4692,Z1124,Z1124⟩,⟨(R Z1919 u109 109),(R Z5356 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),Z6752,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z3879,Z464,Z464⟩,⟨(R u121 Z1280 121),(R (R Z4797 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,(R (R Z5680 u109 109) u112 112),Z2056,Z2056⟩,⟨(R (R Z2884 u52 52) u64 64),Z7086,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z714 16),Z4134,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1497,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1497,Z1497⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,Z7754,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4520,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1760,Z5192,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6470,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z315,Z3726,Z315,Z315⟩,⟨Z1158,(R (R Z4740 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z1971 u110 110),(R Z5429 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6855 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z517,(R (R Z3988 u14 14) u78 78),Z517,Z517⟩,⟨Z1325,(R (R Z4816 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u57 Z2095 57),(R Z5734 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7146,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z752 u80 80),Z4198,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1535,Z4919,Z1535,Z1535⟩,⟨(R u124 Z2276 124),Z6082,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3233 u64 64),Z7540,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3539,(R Z7807 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z4584,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z5269 u109 109),Z1814,Z1814⟩,⟨(R u116 Z2646 116),Z6538,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3776,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1179,Z1179⟩,⟨Z2004,(R Z5501 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2784 117),Z6921,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1363,(R (R Z4845 u14 14) u78 78),Z1363,Z1363⟩,⟨(R u46 Z2154 46),Z5788,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2944 121),Z7230,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z859,Z4258,Z859,Z859⟩,⟨(R u32 Z1562 32),(R Z5005 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2360 46),(R Z6168 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3295 124),Z7634,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,Z7675,(R u1 Z18 1)⟩,⟨Z922,(R (R Z4344 u91 91) u112 112),Z922,Z922⟩,⟨(R u32 Z1611 32),(R Z5100 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2417,(R Z6290 u64 64),Z2417,Z2417⟩⟩,⟨⟨(R u65 Z208 65),Z3613,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R Z4658 u112 112),Z1110,Z1110⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5305,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2715 116),Z6654,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R (R Z4783 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2029,(R Z5571 u112 112),Z2029,Z2029⟩,⟨(R u117 Z2836 117),Z7006,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4092 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1473,(R (R Z4870 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2220,(R Z5837 u109 109),Z2220,Z2220⟩,⟨(R u124 (R u116 Z3083 116) 124),Z7333,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3427,(R Z7717 u64 64),Z35⟩,⟨(R u4 Z973 4),Z4406,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R (R Z5165 u109 109) u112 112),Z1712,Z1712⟩,⟨(R u46 (R u16 Z2458 16) 46),Z6416,(R u46 (R u16 Z2458 16) 46),(R u46 (R u16 Z2458 16) 46)⟩⟩,⟨⟨(R Z276 u78 78),Z3684,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1128,Z4706,Z1128,Z1128⟩,⟨(R u46 Z1933 46),(R Z5393 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2739 117),Z6803,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z476,Z3883,Z476,Z476⟩,⟨Z1300,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1300,Z1300⟩,⟨Z2066,(R Z5686 u109 109),Z2066,Z2066⟩,⟨Z2893,Z7112,Z2893,Z2893⟩⟩,⟨⟨Z718,Z4154,Z718,Z718⟩,⟨(R u32 Z1501 32),(R (R Z4890 u14 14) u78 78),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2239,(R Z6026 u64 64),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7501,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3495,(R Z7762 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z4528 u112 112),Z1023,Z1023⟩,⟨Z1764,(R Z5218 u91 91),Z1764,Z1764⟩,⟨(R Z2581 u52 52),(R Z6490 u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z322,Z3733,Z322,Z322⟩,⟨Z1163,(R (R Z4746 u14 14) u78 78),Z1163,Z1163⟩,⟨(R Z1975 u110 110),(R Z5460 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2756 53),Z6875,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z526,(R (R Z3996 u14 14) u78 78),Z526,Z526⟩,⟨(R Z1336 u122 122),(R (R Z4820 u14 14) u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2117 121),Z5752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2927 57),Z7176,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z756 u80 80),Z4218,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R Z1549 u78 78) u96 96),Z4951,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2290 u112 112),Z6106,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3245,(R Z7577 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,(R Z7836 u64 64),(R u68 Z166 68)⟩,⟨Z1070,(R Z4596 u112 112),Z1070,Z1070⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨Z2658,Z6570,Z2658,Z2658⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3786,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u32 Z1184 32),(R (R Z4764 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2010,Z5521,Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z6953,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4030 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 Z1395 32),(R (R Z4850 u14 14) u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2177,(R Z5794 u109 109),Z2177,Z2177⟩,⟨(R u57 Z2953 57),Z7241,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z885,(R Z4282 u109 109),Z885,Z885⟩,⟨Z1566,Z5028,Z1566,Z1566⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6202,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R Z7686 u64 64),(R u65 Z23 65)⟩,⟨Z938,(R Z4362 u91 91),Z938,Z938⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5113,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2444,Z6364,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z218 65),Z3620,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,(R Z4670 u112 112),Z1116,Z1116⟩,⟨(R u53 Z1883 53),(R Z5323 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2724 53),(R Z6672 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4788 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z5579,Z2035,Z2035⟩,⟨(R u117 Z2846 117),(R Z7026 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u16 Z706 16),Z4102,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1478,(R (R Z4875 u14 14) u78 78),Z1478,Z1478⟩,⟨Z2224,(R Z5846 u112 112),Z2224,Z2224⟩,⟨(R u124 (R u116 Z3087 116) 124),Z7340,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3443,(R Z7731 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4474,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1729,(R Z5174 u112 112),Z1729,Z1729⟩,⟨(R u46 Z2465 46),(R Z6446 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z281,Z3690,Z281,Z281⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨(R u46 Z1942 46),Z5404,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2743 117),Z6819,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z490,(R (R Z3974 u14 14) u78 78),Z490,Z490⟩,⟨Z1311,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1311,Z1311⟩,⟨(R Z2078 u112 112),(R Z5717 u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u116 Z2902 116),Z7123,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z744,Z4170,Z744,Z744⟩,⟨Z1507,(R (R Z4896 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R Z3180 u64 64),(R Z7511 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,(R Z7781 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),Z4548,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1782,Z5234,Z1782,Z1782⟩,⟨(R u116 Z2599 116),Z6498,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z329,Z3739,Z329,Z329⟩,⟨Z1167,(R (R Z4751 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1982,(R Z5477 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z6901,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4008 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1340 u122 122),(R (R Z4825 u14 14) u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2131 u109 109),(R Z5766 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2936 121),(R Z7187 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z4230,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1554 32),Z4967,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2321,Z6126,Z2321,Z2321⟩,⟨Z3257,(R Z7587 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3575,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R (R Z4622 u109 109) u112 112),Z1088,Z1088⟩,⟨(R u4 Z1831 4),Z5283,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6592,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3792,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2014,(R Z5535 u112 112),Z2014,Z2014⟩,⟨(R u53 Z2807 53),Z6961,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4042 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1418 u60 60),(R (R Z4854 u14 14) u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5801 u112 112),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3010 57),(R Z7247 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z890,Z4296,Z890,Z890⟩,⟨Z1571,Z5046,Z1571,Z1571⟩,⟨Z2404,Z6224,Z2404,Z2404⟩,⟨Z3337,Z7647,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7657,(R u1 Z9 1)⟩,⟨Z908,(R Z4322 u91 91),Z908,Z908⟩,⟨Z1599,Z5071,Z1599,Z1599⟩,⟨Z2409,Z6250,Z2409,Z2409⟩⟩,⟨⟨(R u1 Z176 1),Z3586,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,(R Z4634 u109 109),Z1100,Z1100⟩,⟨(R u68 Z1853 68),(R Z5290 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6610,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R Z384 u80 80),Z3826,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1215,(R (R Z4775 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2022,(R Z5552 u112 112),Z2022,Z2022⟩,⟨(R u53 Z2818 53),Z6979,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4048 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1453,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1453,Z1453⟩,⟨Z2198,(R (R Z5817 u109 109) u112 112),Z2198,Z2198⟩,⟨(R u57 Z3015 57),Z7262,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,Z7699,(R u65 Z28 65)⟩,⟨Z956,Z4382,Z956,Z956⟩,⟨(R u1 Z1663 1),Z5146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6379,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3641,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1121,Z4686,Z1121,Z1121⟩,⟨(R u117 Z1907 117),Z5338,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),(R Z6708 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z4793 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5665 u112 112),Z2044,Z2044⟩,⟨(R (R Z2881 u52 52) u64 64),Z7054,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z711 16),Z4124,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1487,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1487,Z1487⟩,⟨Z2232,Z5855,Z2232,Z2232⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7361 u64 64),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,Z7743,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4506,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1746,Z5185,Z1746,Z1746⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6458,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z309,Z3721,Z309,Z309⟩,⟨Z1154,(R (R (R Z4736 u14 14) u78 78) u91 91),Z1154,Z1154⟩,⟨Z1963,Z5414,Z1963,Z1963⟩,⟨(R u117 Z2749 117),(R Z6838 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z512,(R (R Z3984 u14 14) u78 78),Z512,Z512⟩,⟨Z1319,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1319,Z1319⟩,⟨Z2083,(R (R Z5725 u109 109) u112 112),Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z7139,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z749,Z4188,Z749,Z749⟩,⟨Z1518,Z4904,Z1518,Z1518⟩,⟨(R Z2268 u60 60),Z6070,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7533,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3534,(R Z7790 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),Z4566,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R Z5260 u109 109),Z1803,Z1803⟩,⟨(R Z2635 u52 52),(R Z6530 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z335 4),Z3756,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z4757 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1998,(R (R Z5492 u91 91) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2781 117),Z6914,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1355,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1355,Z1355⟩,⟨(R u46 Z2147 46),Z5779,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2941 121),Z7227,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4250,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1559 32),Z4978,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2354 46),Z6146,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3263,(R Z7622 u64 64),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3372,Z7670,(R u1 Z14 1)⟩,⟨Z915,(R (R Z4338 u91 91) u109 109),Z915,Z915⟩,⟨(R Z1603 u96 96),Z5086,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2414,Z6270,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R Z4650 u112 112),Z1105,Z1105⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5296 u112 112),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6630,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3830,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),(R (R Z4779 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2026,(R Z5564 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2822 53),(R Z6991 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z646 u78 78),Z4080,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1470,(R (R Z4867 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2215,(R Z5824 u109 109),Z2215,Z2215⟩,⟨(R u121 Z3036 121),(R Z7282 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,Z7707,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),Z4398,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1698 65),Z5156,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u109 109),Z6406,(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨Z264,Z3651,Z264,Z264⟩,⟨Z1125,Z4694,Z1125,Z1125⟩,⟨Z1924,Z5359,Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R Z6778 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3880,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1282 u91 91),(R (R Z4798 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2059,(R Z5681 u109 109),Z2059,Z2059⟩,⟨(R (R Z2885 u52 52) u64 64),Z7107,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z715 16),Z4142,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1498,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1498,Z1498⟩,⟨Z2236,Z5982,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7389,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,Z7756,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4522 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1761,Z5206,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6474,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z316,Z3727,Z316,Z316⟩,⟨Z1160,(R (R Z4741 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z1972 u110 110),(R Z5430 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2753,(R Z6862 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z518,(R (R (R Z3990 u14 14) u78 78) u91 91),Z518,Z518⟩,⟨Z1326,(R (R Z4817 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u57 Z2100 57),(R Z5736 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),(R Z7151 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z753 u80 80),Z4206,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1544,Z4920,Z1544,Z1544⟩,⟨(R u124 Z2278 124),(R Z6098 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3234 u64 64),Z7567,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3540,(R Z7822 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z4590 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R Z5270 u112 112),Z1815,Z1815⟩,⟨(R u116 Z2647 116),Z6546,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3778,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1180,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1180,Z1180⟩,⟨Z2005,(R Z5502 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2785 117),Z6923,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R (R Z4847 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2164,(R (R Z5789 u109 109) u112 112),Z2164,Z2164⟩,⟨(R (R u121 Z2945 121) u122 122),Z7232,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z864,Z4266,Z864,Z864⟩,⟨(R u32 Z1563 32),Z5017,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2362 46),Z6170,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3301 124),Z7637,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7677 u64 64),(R u65 Z20 65)⟩,⟨Z926,(R Z4346 u91 91),Z926,Z926⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5107 u109 109),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2418,(R Z6292 u64 64),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z212 65),Z3614,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,(R Z4666 u112 112),Z1113,Z1113⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6662,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R (R (R Z4784 u14 14) u78 78) u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z7008 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4094 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1474,(R (R Z4871 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2221,(R Z5841 u112 112),Z2221,Z2221⟩,⟨(R u124 Z3084 124),Z7334,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3428,Z7718,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1723,(R Z5168 u109 109),Z1723,Z1723⟩,⟨Z2459,Z6418,Z2459,Z2459⟩⟩,⟨⟨Z277,Z3686,Z277,Z277⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨(R u46 Z1935 46),(R Z5399 u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),(R Z6805 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z482,Z3884,Z482,Z482⟩,⟨Z1302,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1302,Z1302⟩,⟨Z2068,(R Z5687 u112 112),Z2068,Z2068⟩,⟨(R u116 Z2897 116),(R Z7117 u64 64),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z723,(R Z4158 u109 109),Z723,Z723⟩,⟨(R u32 Z1502 32),(R (R Z4892 u14 14) u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2240,(R Z6028 u64 64),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7502,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3498,(R Z7767 u64 64),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z4534,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,(R Z5220 u91 91),Z1765,Z1765⟩,⟨(R Z2582 u52 52),(R Z6491 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z323,Z3735,Z323,Z323⟩,⟨Z1164,(R (R Z4747 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z1976 u110 110),(R Z5462 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2757 53),(R Z6882 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z532,(R (R Z4002 u14 14) u78 78),Z532,Z532⟩,⟨(R Z1337 u122 122),(R (R Z4821 u14 14) u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2119 121),(R (R Z5761 u109 109) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2928 57),Z7177,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4220,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4952 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2299 46),Z6114,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3246,Z7578,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,(R Z7841 u64 64),(R u68 Z167 68)⟩,⟨Z1076,Z4602,Z1076,Z1076⟩,⟨(R u4 Z1822 4),(R Z5277 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z6580,Z2659,Z2659⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3787,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1186,(R (R Z4766 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2011,(R Z5524 u109 109),Z2011,Z2011⟩,⟨(R u117 Z2789 117),Z6956,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4032 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1399 32),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5795 u109 109),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2954 57),Z7242,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z887,(R Z4286 u112 112),Z887,Z887⟩,⟨Z1567,(R (R Z5029 u109 109) u112 112),Z1567,Z1567⟩,⟨Z2401,Z6206,Z2401,Z2401⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,Z7688,(R u65 Z24 65)⟩,⟨Z940,(R Z4364 u91 91),Z940,Z940⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5114,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2445,Z6366,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z219 65),Z3632,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1117,(R Z4671 u112 112),Z1117,Z1117⟩,⟨(R u53 Z1885 53),(R Z5325 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z4789 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,Z5582,Z2036,Z2036⟩,⟨(R u117 Z2847 117),(R Z7035 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 Z707 16),Z4106,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1479,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1479,Z1479⟩,⟨Z2225,(R Z5848 u112 112),Z2225,Z2225⟩,⟨(R u124 Z3088 124),(R Z7342 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3445,Z7734,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z4482 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,(R Z5176 u112 112),Z1734,Z1734⟩,⟨(R u46 (R u16 Z2467 16) 46),(R Z6448 u64 64),(R u46 (R u16 Z2467 16) 46),(R u46 (R u16 Z2467 16) 46)⟩⟩,⟨⟨Z290,Z3691,Z290,Z290⟩,⟨Z1143,Z4732,Z1143,Z1143⟩,⟨Z1951,Z5406,Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z6821,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z3976 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1313,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1313,Z1313⟩,⟨Z2079,(R Z5718 u112 112),Z2079,Z2079⟩,⟨(R u116 Z2903 116),(R Z7127 u64 64),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z745,Z4173,Z745,Z745⟩,⟨Z1509,(R (R Z4897 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2247,Z6046,Z2247,Z2247⟩,⟨Z3199,Z7513,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,Z7782,(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),(R Z4558 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1787,Z5247,Z1787,Z1787⟩,⟨(R u116 Z2602 116),Z6502,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z330,Z3741,Z330,Z330⟩,⟨Z1169,(R (R Z4752 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1984,(R Z5480 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6905,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4010 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1344,(R (R Z4838 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2136,(R Z5768 u112 112),Z2136,Z2136⟩,⟨(R u121 Z2937 121),Z7203,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),Z4234,(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 Z1555 32),Z4969,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2349 46),Z6130,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3258,(R Z7596 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3577,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z4624 u109 109) u112 112),Z1090,Z1090⟩,⟨(R u4 Z1833 4),Z5284,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6598 u64 64),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3801,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R (R Z4770 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,Z5538,Z2016,Z2016⟩,⟨(R u53 Z2808 53),(R Z6970 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4044 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1435 124),(R (R Z4855 u14 14) u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5803,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3011 57),Z7248,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z895,Z4298,Z895,Z895⟩,⟨Z1572,Z5061,Z1572,Z1572⟩,⟨Z2405,(R Z6232 u64 64),Z2405,Z2405⟩,⟨Z3339,Z7649,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38349 ok38349)
