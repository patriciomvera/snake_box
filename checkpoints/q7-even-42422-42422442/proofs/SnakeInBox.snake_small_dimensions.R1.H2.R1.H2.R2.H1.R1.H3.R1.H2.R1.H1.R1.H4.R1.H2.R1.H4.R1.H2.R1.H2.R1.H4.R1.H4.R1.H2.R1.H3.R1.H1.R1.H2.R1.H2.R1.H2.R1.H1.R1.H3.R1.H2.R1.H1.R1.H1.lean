import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38491 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326223) (lf 103363622961166) (lf 90117)) (node (lf 59926672416811) (lf 927843783054745658) (lf 8560226102284798001212) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 1117015860944044062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 9372062995410194464846) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3391821) (lf 6567833613938326896676) (lf 1138699)) (node (lf 132504104607917) (lf 1144030864524427348) (lf 132504104607917) (lf 132504104607917)) (node (lf 990906280989769924) (lf 8264979109117012951084) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835899561) (lf 1507423) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 450583) (lf 3441023) (lf 107763280150566) (lf 450583)) (node (lf 136901614297257) (lf 139647641436206) (lf 136901614297257) (lf 136901614297257)) (node (lf 696403) (lf 1008922871206674478) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 96766150443016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100616656707719) (lf 123158389325854) (lf 855780693471903792) (lf 100616656707719)) (node (lf 69823350956079) (lf 1008898681950502942) (lf 69823350956079) (lf 69823350956079)) (node (lf 761931) (lf 8855446063959214129210) (lf 761931) (lf 761931)) (node (lf 136905775554745) (lf 882802288551657484) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 738671709997269012) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 900825489529700416) (lf 127556100358206) (lf 59927477723149)) (node (lf 44535120437257) (lf 9371720700947792756776) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 116008409006092) (lf 7315693605) (lf 7315693605))) (node (node (lf 1207006484530044932) (lf 3391835) (lf 1071957877390688292) (lf 1207006484530044932)) (node (lf 133603213631667) (lf 94567664025630) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967751) (lf 8855355984270085161004) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 15571083368) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269907) (lf 13087408174) (lf 792727000153718826) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 1008908580776837178) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834406084) (lf 9371783759039157452854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 936823496532164616) (lf 16443662515) (lf 16443662515))) (node (node (lf 26940786647049) (lf 1144021519011135528) (lf 134152230699056) (lf 26940786647049)) (node (lf 105565935583414) (lf 112155286683678) (lf 105565935583414) (lf 105565935583414)) (node (lf 1728715) (lf 9150503900445091135552) (lf 1728715) (lf 1728715)) (node (lf 8523833403) (lf 1507340) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 9002812830075578630164) (lf 13221666949)) (node (lf 26941189316623) (lf 1116998268757762112) (lf 13959528528) (lf 26941189316623)) (node (lf 128107132035209) (lf 7822284270745919422504) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1004399484933111844) (lf 15638257863) (lf 15638257863))) (node (node (lf 113259295359110) (lf 3228009) (lf 8781695104366632828964) (lf 113259295359110)) (node (lf 7852236821) (lf 837761899331797032) (lf 7852236821) (lf 7852236821)) (node (lf 62128917192783) (lf 954863182198259758) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 6124958618387998687240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960982613777399822) (lf 113259361976355) (lf 104465013653546) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 1080973871396290632) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827033) (lf 9150539923744552026166) (lf 1827033) (lf 1827033)) (node (lf 1117027414004498644) (lf 765702099425329164) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101716168319113) (lf 102259078152238) (lf 11946262578) (lf 101716168319113)) (node (lf 12953575613) (lf 900822184887795742) (lf 12953575613) (lf 12953575613)) (node (lf 1843421) (lf 9372062987713613070400) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529118) (lf 130849266565132) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 130851816718356) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 1008918479804039244) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 864785690750468140) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 122607895969840) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10134659219) (lf 3449251) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 135802505339063) (lf 927836090902626348) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 1008911876090232878) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374734) (lf 6567788562548890320904) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3020234789) (lf 92369915805726) (lf 846777896827060272) (lf 3020234789)) (node (lf 4362575917) (lf 1117009265485086804) (lf 4362575917) (lf 4362575917)) (node (lf 5973385289) (lf 7527172404258653405242) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 11140382732) (lf 16712130791) (lf 16712130791))) (node (node (lf 58827026571307) (lf 864791194952532022) (lf 107764488437828) (lf 58827026571307)) (node (lf 1613893) (lf 918844280247222302) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 8265069198701746569292) (lf 15101305049) (lf 15101305049)) (node (lf 3252619) (lf 8781415869095107444750) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 107761669537806) (lf 1138821)) (node (lf 33538124898317) (lf 1008908577555300387) (lf 1044938474891575356) (lf 33538124898317)) (node (lf 13893181639) (lf 1144050653250650142) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 9372026969911710318676) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3457359) (lf 8560081973902582349860) (lf 2885804043)) (node (lf 132503030800529) (lf 1117015860944044067) (lf 132503030800529) (lf 132503030800529)) (node (lf 120960239378628) (lf 7379562415175108132908) (lf 120960239378628) (lf 120960239378628)) (node (lf 132506789159081) (lf 14161510460) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100065692762246) (lf 10939924547) (lf 8781695105466144456742) (lf 100065692762246)) (node (lf 136352328261814) (lf 918834389206007862) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990867) (lf 1080987063388209198) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 846777894142705672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819747502366670982) (lf 136352529055774) (lf 8560172052492199690288) (lf 819747502366670982)) (node (lf 69823216705591) (lf 94561087356958) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007691) (lf 9372062984415078187066) (lf 1007691) (lf 1007691)) (node (lf 136904835801273) (lf 1098975073886666764) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 747678909252026388) (lf 2483101701)) (node (lf 103915728511141) (lf 918841539252813888) (lf 130854635290686) (lf 103915728511141)) (node (lf 99135164195684672269221896) (lf 1144006672784932904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 14966784012) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794823) (lf 3408225) (lf 7674692301558441803812) (lf 43432789794823)) (node (lf 1089973376620322978) (lf 105562780467230) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717199) (lf 8265096202707324796972) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126030764498567338) (lf 16375513171) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12550627467) (lf 102264245534755) (lf 97867943788586) (lf 12550627467)) (node (lf 105016045559979) (lf 900825488254632000) (lf 105016045559979) (lf 105016045559979)) (node (lf 778329) (lf 7822284278442500816950) (lf 778329) (lf 778329)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97318121824421) (lf 864785697394393132) (lf 1071957878330212402) (lf 97318121824421)) (node (lf 139650863194294) (lf 136347495284766) (lf 139650863194294) (lf 139650863194294)) (node (lf 1663131) (lf 8855365002464456196160) (lf 1663131) (lf 1663131)) (node (lf 16846315707) (lf 1044938474622779404) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 101165002752020) (lf 1006706695)) (node (lf 34637770743847) (lf 918844280247222307) (lf 15570141288) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 7527172394363048755240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 122606553235492) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456911) (lf 3244397) (lf 11006738468) (lf 11879456911)) (node (lf 1499191) (lf 927833891879370792) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 864793387331960878) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 8559928836122088685576) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1843345) (lf 123154966773827) (lf 114360618450986) (lf 1843345)) (node (lf 9224227824150619963546) (lf 954875280852942924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728711) (lf 9371954895824997842998) (lf 1728711) (lf 1728711)) (node (lf 134706416615636) (lf 846766893925957644) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128105521225897) (lf 109964249595950) (lf 1044938479991849020) (lf 128105521225897)) (node (lf 106115557171377) (lf 1008908577555300382) (lf 106115557171377) (lf 106115557171377)) (node (lf 794719) (lf 9150503904843137646664) (lf 794719) (lf 794719)) (node (lf 115457101795695841518534718) (lf 16375513100) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4899282953) (lf 3522881) (lf 7674593222366639472676) (lf 4899282953)) (node (lf 62126769446959) (lf 1117004870861127756) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 1144008871808188460) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 14966718512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 8560090982201348735014) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1116987275252531244) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 927851479636181038) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 8781397851398063046664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774711505958748292) (lf 13086605342) (lf 101166881800240) (lf 774711505958748292)) (node (lf 12685107373) (lf 1144037460319125600) (lf 12685107373) (lf 12685107373)) (node (lf 8120967257) (lf 9371846811632964010042) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 846770192460890124) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815948431499) (lf 1008906378532012067) (lf 1071971072872398928) (lf 102815948431499)) (node (lf 97926681115941660810297348) (lf 1080973869248479262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 9150539935839179931724) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 7674638246268285353998) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 130851414065166) (lf 1138823)) (node (lf 26941055082509) (lf 1080966176089964602) (lf 1098981670956924988) (lf 26941055082509)) (node (lf 13893165191) (lf 7084324435803647606824) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 9372063014101892137072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3424597) (lf 828760198977306660) (lf 11476885643)) (node (lf 1080961228892078224) (lf 1144037461594194016) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 61028197523471) (lf 8265006130714777223212) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 14966833214) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1261056275651919880) (lf 9664225310) (lf 11140956198) (lf 1261056275651919880)) (node (lf 1531963) (lf 1080963975791640630) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 1144050653250650158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367650955440) (lf 12349145096) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1035927981061849222) (lf 878296496611885096) (lf 936845486764720176) (lf 1035927981061849222)) (node (lf 34638307647519) (lf 954857684640038942) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827037) (lf 8265042170506912530496) (lf 1827037) (lf 1827037)) (node (lf 9187586568371679461560) (lf 11945787404) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 93468420816916) (lf 4630618117)) (node (lf 103365905588394) (lf 954868679756505152) (lf 114362363281476) (lf 103365905588394)) (node (lf 128106595147973) (lf 7084387486198430908456) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1728524) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 103365099356196) (lf 9961593105863866925062)) (node (lf 4094058533) (lf 116557896908830) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092566125265038) (lf 8855446056262632734764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194637) (lf 765686706262343688) (lf 7584194637) (lf 7584194637))) (node (node (lf 1548437) (lf 105564056191040) (lf 101166479147050) (lf 1548437)) (node (lf 138001394393267) (lf 1008911879311720512) (lf 138001394393267) (lf 138001394393267)) (node (lf 974931) (lf 9371810780636921724982) (lf 974931) (lf 974931)) (node (lf 958579) (lf 9529573388) (lf 958579) (lf 958579))) (node (node (lf 101716705222823) (lf 954857689941966892) (lf 9002857882564526833714) (lf 101716705222823)) (node (lf 1441187619047702576) (lf 900819985864507422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 8855392024062220468288) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595868) (lf 12751192076) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 103364025614356) (lf 10134560903)) (node (lf 61026049810447) (lf 1008916280780783688) (lf 16375513196) (lf 61026049810447)) (node (lf 5302231115) (lf 8265096200508301541416) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1044957720237375526) (lf 1908841) (lf 1908841))) (node (node (lf 14026940553) (lf 3342703) (lf 6567806593440074252326) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 1116985076229275688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178595533) (lf 954865381221548078) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 81372987424776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 319523) (lf 131954482741360) (lf 11409391658) (lf 319523)) (node (lf 4362575931) (lf 1144026465202847820) (lf 4362575931) (lf 4362575931)) (node (lf 2023647) (lf 7379562422871689527354) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 1044925280483049484) (lf 8523817079) (lf 8523817079))) (node (node (lf 8560118009301034123428) (lf 123156241842222) (lf 12617973820) (lf 8560118009301034123428)) (node (lf 869299194305118384) (lf 900825483422728222) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 9371873840927309676616) (lf 1843423) (lf 1843423)) (node (lf 1148555360443678942) (lf 6936723447322287325198) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 6494019616045590200356) (lf 92918464454789)) (node (lf 62126769446953) (lf 1008919579315667022) (lf 62126769446953) (lf 62126769446953)) (node (lf 59929625468941) (lf 7822239236948668891180) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789404841) (lf 14966734898) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 172037) (lf 3416479) (lf 101166210711590) (lf 172037)) (node (lf 7010591510958326464662) (lf 105562780467246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178546321) (lf 1117002666804314158) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 765686710691774472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1026915284114751620) (lf 107214866432030) (lf 7231970450385677025328) (lf 1026915284114751620)) (node (lf 35738356244535) (lf 774711497837576222) (lf 35738356244535) (lf 35738356244535)) (node (lf 991321) (lf 9371864826031473524794) (lf 991321) (lf 991321)) (node (lf 2039929) (lf 1044928579017981964) (lf 2039929) (lf 2039929))) (node (node (lf 1053944578930204834) (lf 864793393975787578) (lf 130854232637548) (lf 1053944578930204834)) (node (lf 112713432342661) (lf 1008918473160097822) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 9371954907919625748556) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 7231925395697705566222) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 6567779561946705330196) (lf 1204363)) (node (lf 59926672416781) (lf 1116994970222878778) (lf 107764890763326) (lf 59926672416781)) (node (lf 57729259987013) (lf 7822194198753371848744) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1044957718224109576) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006482449645572) (lf 3359063) (lf 97867541135396) (lf 1207006482449645572)) (node (lf 3959873587) (lf 1144046259834699888) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929432590) (lf 7527172396562072010796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 14161674320) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080595987) (lf 94567664214060) (lf 828759099868315690) (lf 2080595987)) (node (lf 34638576115755) (lf 900822189719748666) (lf 34638576115755) (lf 34638576115755)) (node (lf 134705007239381) (lf 7822257256844736544822) (lf 134705007239381) (lf 134705007239381)) (node (lf 1990771) (lf 104462731952136) (lf 1990771) (lf 1990771))) (node (node (lf 57727112241189) (lf 918841537642201128) (lf 1071953475720282160) (lf 57727112241189)) (node (lf 106115691405495) (lf 100059182383134) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810587) (lf 7600977398250670227520) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 114361557975052) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 9002803822876323872788) (lf 10000343173)) (node (lf 34637904994347) (lf 1080969474624847936) (lf 13154222148) (lf 34637904994347)) (node (lf 119310502109321) (lf 9371783751342576058408) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 116008409726996) (lf 7047274535) (lf 7047274535))) (node (node (lf 927820697673220230) (lf 3309923) (lf 8560226089090658467876) (lf 927820697673220230)) (node (lf 7852154917) (lf 139647641436190) (lf 7852154917) (lf 7852154917)) (node (lf 53331750412365) (lf 837769590141796398) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 74774038544392) (lf 7315497005) (lf 7315497005))) (node (node (lf 120958896783508) (lf 109960827043907) (lf 8781496949281563050026) (lf 120958896783508)) (node (lf 138001528610995) (lf 918844284810657864) (lf 138001528610995) (lf 138001528610995)) (node (lf 581655) (lf 8265060179407863906358) (lf 581655) (lf 581655)) (node (lf 958565) (lf 101165002031116) (lf 958565) (lf 958565))) (node (node (lf 128104447402121) (lf 1144008871808360492) (lf 882803390747803698) (lf 128104447402121)) (node (lf 175926223028272) (lf 1080963973643681822) (lf 175926223028272) (lf 175926223028272)) (node (lf 761941) (lf 9150593972437638709312) (lf 761941) (lf 761941)) (node (lf 14020074998952721350716) (lf 114356457701388) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 114359142055956) (lf 11208351879)) (node (lf 61027123585039) (lf 1117002666804314179) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772278987) (lf 9371954888128416448552) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 14966636582) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3252619) (lf 93469628776486) (lf 1204243)) (node (lf 101717107957911) (lf 837764098355052588) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858284177) (lf 1144016568389681198) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 8781388844198808289288) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1368227) (lf 136352529252472) (lf 801737497943359536) (lf 1368227)) (node (lf 499771) (lf 1117005966950203470) (lf 499771) (lf 499771)) (node (lf 2023575) (lf 8265006138411358617658) (lf 2023575) (lf 2023575)) (node (lf 8523800679) (lf 765703198936973324) (lf 8523800679) (lf 8523800679))) (node (node (lf 8560118009301034107016) (lf 131954482479150) (lf 1098982775032021054) (lf 8560118009301034107016)) (node (lf 614467) (lf 1008911876090232862) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 9371954905720602493000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 8781397854696597929998) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7010528450110397169700) (lf 7379454313395251101828)) (node (lf 106114751766697) (lf 1008922871206674499) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939107644646129676) (lf 9371765739143089799212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803301) (lf 14966784108) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295408773) (lf 3539325) (lf 103365233573926) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 116557896908846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855378520966094717072) (lf 1144026463994478638) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722499121) (lf 7231916385199915925512) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88858040197222780681601030) (lf 112163272884254) (lf 8781496952580097933360) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 864783491727163422) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272265) (lf 8265096210403906191418) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 801737494051029004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1417261) (lf 918836589504331834) (lf 16376070260) (lf 1417261)) (node (lf 117111747289221) (lf 1008922871206674462) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9371900865823608832078) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 855785093800116238) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 7231979438893234110478) (lf 90119)) (node (lf 33538124898341) (lf 927848738104918074) (lf 936852083834486844) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 1144037459110920222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 9150593983432754987092) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3490125) (lf 828759099465662500) (lf 1006739467)) (node (lf 132503030833297) (lf 1144030866671910996) (lf 132503030833297) (lf 132503030833297)) (node (lf 114362968260804) (lf 8855274919476792344620) (lf 114362968260804) (lf 114362968260804)) (node (lf 128108474212521) (lf 1827000) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691241495) (lf 3473791) (lf 8560226090190170095654) (lf 3691241495)) (node (lf 136902151184553) (lf 837769595913191478) (lf 136902151184553) (lf 136902151184553)) (node (lf 680003) (lf 1080980466318344238) (lf 680003) (lf 680003)) (node (lf 13577312605488242360368) (lf 8560090965708674318344) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 127005875314855) (lf 131952334995486) (lf 8781505959779352690736) (lf 127005875314855)) (node (lf 69823350956063) (lf 1080956277062172702) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 9150593969139103825978) (lf 1007709) (lf 1007709)) (node (lf 136905775456441) (lf 936845484885409804) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 3309861) (lf 9002749779680795328532) (lf 1089541)) (node (lf 97318390292645) (lf 900827140743299136) (lf 1071961172301676606) (lf 97318390292645)) (node (lf 57729259970569) (lf 819747494782418984) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 122606552645644) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3490139) (lf 1098979475154960420) (lf 1171471)) (node (lf 133602945163411) (lf 9664053278) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858267791) (lf 9371864818334892130348) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 134154579509356) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269899) (lf 100065222246435) (lf 9002803834970951778346) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 1080966174814896186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8117540287063797563540) (lf 7379562420672666271798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846348531) (lf 114358336749576) (lf 16846348531) (lf 16846348531))) (node (node (lf 57727649128485) (lf 837764099630121004) (lf 846777896961278002) (lf 57727649128485)) (node (lf 1144019871287689398) (lf 116553870065694) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056403) (lf 9371864829330008408128) (lf 2056403) (lf 2056403)) (node (lf 17114816755) (lf 855787287454646284) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 97866467393556) (lf 13221798021)) (node (lf 61026184060967) (lf 1116999922857476160) (lf 130855843250256) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 8265006128515753967656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 116010826104868) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 3309929) (lf 127554355527716) (lf 9731956873)) (node (lf 7852040213) (lf 864783497096069160) (lf 7852040213) (lf 7852040213)) (node (lf 53331750395977) (lf 1008906378532012078) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 6567680476157833232392) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10551960982613777367054) (lf 113259361976387) (lf 882798992701292586) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 1117002668415320136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777863) (lf 9371900852629469298742) (lf 1777863) (lf 1777863)) (node (lf 136355885498596) (lf 792723697592205324) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 128105521160357) (lf 107214866432046) (lf 134152364916786) (lf 128105521160357)) (node (lf 106115691389105) (lf 918836583665713182) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 7600977402648716738632) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902398014) (lf 134148204101644) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1122313) (lf 3440961) (lf 134150351650836) (lf 1122313)) (node (lf 62125695688749) (lf 1080976073842098252) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551710789) (lf 954857684640055340) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 1044957720908464176) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013707411) (lf 3473785) (lf 792724801130463270) (lf 12013707411)) (node (lf 101717107859607) (lf 954857688666898476) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 1080969471201902638) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341966) (lf 6936723444023752441864) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88255274378863047984037892) (lf 107213658325022) (lf 855785096081817648) (lf 88255274378863047984037892)) (node (lf 499757) (lf 1144030863249358932) (lf 499757) (lf 499757)) (node (lf 8120901717) (lf 8265042167208377647162) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 792726996127137804) (lf 16712130743) (lf 16712130743))) (node (node (lf 90068884532267570048622626) (lf 900827140072210486) (lf 13154844740) (lf 90068884532267570048622626)) (node (lf 46734412161093) (lf 927851479636181022) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 8855365009061525962828) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 828759097989267470) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 127552879132686) (lf 1204357)) (node (lf 59927477723179) (lf 1008908582051905594) (lf 8781695117560772362300) (lf 59927477723179)) (node (lf 15503794375) (lf 774711497971826728) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 9372062998708729348180) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 3211601) (lf 792723701618835492) (lf 10403045515)) (node (lf 132504104607889) (lf 1117015863829921888) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 7527136367765052981292) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 12617244732) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 153933104447496) (lf 107213658325027) (lf 127554489745446) (lf 153933104447496)) (node (lf 136351858475176) (lf 927841588460765238) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728659) (lf 1117015860944044078) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 855785093397463048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1035927981128999074) (lf 139648916504606) (lf 882802291236175920) (lf 1035927981128999074)) (node (lf 34638576082975) (lf 819749693805658142) (lf 34638576082975) (lf 34638576082975)) (node (lf 614427) (lf 7527172407557188288576) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 11811553292) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 91269397528596) (lf 4630585349)) (node (lf 846773498580123812) (lf 927848738507571264) (lf 134153170223166) (lf 846773498580123812)) (node (lf 99135754527523827993837576) (lf 7084369471799921393704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 122608163454988) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3440993) (lf 8560136017098110894116) (lf 43433863667727)) (node (lf 1089971177395601554) (lf 109960827043870) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297862) (lf 8855392013067104190508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194667) (lf 16376291444) (lf 7584194667) (lf 7584194667))) (node (node (lf 1269909) (lf 102265521307706) (lf 846777896424407082) (lf 1269909)) (node (lf 138001528627387) (lf 918839886764146752) (lf 138001528627387) (lf 138001528627387)) (node (lf 729159) (lf 8265006136212335362102) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 1098953083654602760) (lf 2007157) (lf 2007157))) (node (node (lf 101716168335525) (lf 864785690951942188) (lf 1098979476094484530) (lf 101716168335525)) (node (lf 139650796044470) (lf 139646432821278) (lf 139650796044470) (lf 139650796044470)) (node (lf 2056347) (lf 9150512907644345892928) (lf 2056347) (lf 2056347)) (node (lf 16846250171) (lf 103361341259788) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 1098979474081218580) (lf 2617319431)) (node (lf 25841409253391) (lf 918844288233209928) (lf 130857453863016) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 8265060171711282511912) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 14161313828) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940559) (lf 3309933) (lf 130852890460196) (lf 14026940559)) (node (lf 34638307680295) (lf 954855489643642920) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396716473473078755400) (lf 900822184887795758) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110621361578709332567834702) (lf 78074452492296) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1843393) (lf 123158389719136) (lf 1044928579286925354) (lf 1843393)) (node (lf 9224218816401005428890) (lf 1008918476381487180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023635) (lf 9150666024534118629430) (lf 2023635) (lf 2023635)) (node (lf 136355885383892) (lf 855774093314916364) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 128104984289417) (lf 112163272884270) (lf 103366441926716) (lf 128104984289417)) (node (lf 12953559225) (lf 1080966172666970142) (lf 12953559225) (lf 12953559225)) (node (lf 778319) (lf 8265069196502723313736) (lf 778319) (lf 778319)) (node (lf 140204578889919) (lf 81373390077966) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9740205152082650513412) (lf 3547567) (lf 8560036937906308562980) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 1144026468625399884) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928820162573) (lf 6863008545114027376684) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205353373736) (lf 950367285460631602) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1220629) (lf 3219847) (lf 801732000385220646) (lf 1220629)) (node (lf 135802505322675) (lf 1144008873016803372) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579089) (lf 954873077803057198) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 91268592222216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1026915284316102818) (lf 100066497314846) (lf 1071957878195994672) (lf 1026915284316102818)) (node (lf 12953559213) (lf 1117024658647875696) (lf 12953559213) (lf 12953559213)) (node (lf 794713) (lf 7822338323837052616762) (lf 794713) (lf 794713)) (node (lf 17114783927) (lf 855777391849848844) (lf 17114783927) (lf 17114783927))) (node (node (lf 129205167038635) (lf 1008906383028650038) (lf 13960151120) (lf 129205167038635)) (node (lf 97926681115943859833552900) (lf 1117002666804314142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 9371900864724097204300) (lf 827459) (lf 827459)) (node (lf 3211529) (lf 792711606990929934) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 134149948997646) (lf 1204359)) (node (lf 59926672416805) (lf 1080971125435793466) (lf 12617351228) (lf 59926672416805)) (node (lf 15503777927) (lf 7379472340983537303592) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 1004392885984198664) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3473749) (lf 6936777502612443775012) (lf 13624500363)) (node (lf 1080969475564863632) (lf 1144037463741677664) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 100949364644900102929465414) (lf 8855301941074556616748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 1098994320709419076) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 153937533648904) (lf 13087408158) (lf 130853024677926) (lf 153937533648904)) (node (lf 34638710399027) (lf 1116992772810670134) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762089264516544363790356) (lf 7084387493895012302902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124760752) (lf 7231970428395444469768) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1384489) (lf 837761893560287267) (lf 114361021104176) (lf 1384489)) (node (lf 69823216672815) (lf 1008900880973791262) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810643) (lf 8855337980866691924032) (lf 1810643) (lf 1810643)) (node (lf 1121531562716496056) (lf 103366441533452) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 6567833605142233874452) (lf 2483200005)) (node (lf 103365704237220) (lf 954870336271843392) (lf 1044942872938086468) (lf 103365704237220)) (node (lf 128107132035269) (lf 7822257249148155150376) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1826828) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 3539297) (lf 855774096402137124) (lf 113809185431691)) (node (lf 4094058517) (lf 123154966773790) (lf 4094058517) (lf 4094058517)) (node (lf 8781650092016033906830) (lf 9150593961442522431532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194605) (lf 792708304429219848) (lf 7584194605) (lf 7584194605))) (node (node (lf 1810581) (lf 105562780491840) (lf 12349423658) (lf 1810581)) (node (lf 103916399583387) (lf 1080969473349779520) (lf 103916399583387) (lf 103916399583387)) (node (lf 679959) (lf 7527172402059630149686) (lf 679959) (lf 679959)) (node (lf 8121131093) (lf 738671705165299724) (lf 8121131093) (lf 8121131093))) (node (node (lf 97318121824393) (lf 954870334929666092) (lf 103366038880306) (lf 97318121824393)) (node (lf 1441187619047702576) (lf 918834384642424862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 9150539929242110165056) (lf 6510321741) (lf 6510321741)) (node (lf 1711434936395595836) (lf 107759387836428) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 855765300309114900) (lf 11208302727)) (node (lf 34637770711055) (lf 1080973874818842696) (lf 134156391448686) (lf 34637770711055)) (node (lf 13893214411) (lf 9371900844932887904296) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 1098994318696153126) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 114910844559497) (lf 3457393) (lf 828755801064947750) (lf 114910844559497)) (node (lf 11437512784544503480342) (lf 1144006673993547816) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 114912858316945) (lf 1008908577555300398) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192058063) (lf 6125057697579801018376) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 352291) (lf 136349106503715) (lf 130853293113386) (lf 352291)) (node (lf 35738222026797) (lf 954876380364570702) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826967) (lf 7527136375461634375738) (lf 1826967) (lf 1826967)) (node (lf 8121147495) (lf 90167201529868) (lf 8121147495) (lf 8121147495))) (node (node (lf 8560081976655523119240) (lf 123151745310766) (lf 882809992917844030) (lf 8560081976655523119240)) (node (lf 1597507) (lf 918839882200645662) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 8265096218100487585864) (lf 1827023) (lf 1827023)) (node (lf 1148555360443547838) (lf 7010510423617259749390) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 6567806592340562624548) (lf 110512261177481)) (node (lf 11215908654132681343016) (lf 1144027568137027662) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100344827939109294114947140) (lf 8264961094718503436332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 116011094704188) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704425477) (lf 3441021) (lf 12349390886) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 109960827043886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353681) (lf 1144024264971190318) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 93467615510536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368103) (lf 105564055535646) (lf 7674692308155511570480) (lf 1368103)) (node (lf 35738356244527) (lf 92362064068638) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272277) (lf 8265069188806141919290) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 93465736462348) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1053936882281627786) (lf 878307492936286266) (lf 134152767570028) (lf 1053936882281627786)) (node (lf 125908377215173) (lf 1080976068271767582) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 9372062994310682837068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 8781451897892126474254) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 828752501322055700) (lf 1335435)) (node (lf 33538124849165) (lf 1116999922454822970) (lf 114361960628286) (lf 33538124849165)) (node (lf 40136939708425) (lf 8264916056523206393896) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1098994316682887176) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 846777896021753892) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 1144050655733727352) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644899552838074382) (lf 8265042159511796252716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 14966980688) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080595979) (lf 107213927612460) (lf 6936768498711723900970) (lf 2080595979)) (node (lf 32439015923739) (lf 918836588229263418) (lf 32439015923739) (lf 32439015923739)) (node (lf 134704738771141) (lf 8264979114614571089974) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 7674728314962298044424) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786663433) (lf 1008898681950502947) (lf 1098975073887158320) (lf 26940786663433)) (node (lf 140200686117051) (lf 102258474074142) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 7822338327135587500096) (lf 1827019) (lf 1827019)) (node (lf 1007731) (lf 127555697704972) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 96766955749396) (lf 11074084997)) (node (lf 26941189349391) (lf 1080971125838446656) (lf 130855037943876) (lf 26941189349391)) (node (lf 128106595131529) (lf 7379562412976084877352) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 14161182740) (lf 7449927719) (lf 7449927719))) (node (node (lf 927820697673220230) (lf 3342691) (lf 936838889694953508) (lf 927820697673220230)) (node (lf 7852154901) (lf 774711504548495400) (lf 7852154901) (lf 7852154901)) (node (lf 62127843434573) (lf 864791188308672558) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 9126903816) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 34636696870927) (lf 109964250185800) (lf 103365502009386) (lf 34636696870927)) (node (lf 105015911211163) (lf 927851484065415240) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 8855355989767643299894) (lf 974871) (lf 974871)) (node (lf 958549) (lf 882786895388639244) (lf 958549) (lf 958549))) (node (node (lf 101716705222821) (lf 107214597963822) (lf 114361155321906) (lf 101716705222821)) (node (lf 175926223011888) (lf 1116992771199516702) (lf 175926223011888) (lf 175926223011888)) (node (lf 761933) (lf 9371954901322555981888) (lf 761933) (lf 761933)) (node (lf 1711431637323710524) (lf 13959299084) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 1044916484659019796) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 1117002671837872200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893197963) (lf 9372062974519473537064) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 14161362986) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3375481) (lf 828759099599880230) (lf 3422724115)) (node (lf 135802102669491) (lf 864785696119324716) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353743) (lf 900825483422728238) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 90169080578056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1400995) (lf 139648916652158) (lf 8781451916583824146480) (lf 1400995)) (node (lf 4094124077) (lf 1144027564714475598) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002143725928598) (lf 8855301948771138011194) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 792724797103849484) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400875) (lf 136352529055790) (lf 12752191550) (lf 1400875)) (node (lf 1614019) (lf 1080969471201902622) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 9372026963314640552008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 828755799454334990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900812293645844612) (lf 3490121) (lf 765702103854563364) (lf 900812293645844612)) (node (lf 97318390276241) (lf 1008922877850550356) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724082885) (lf 7084387488397454164012) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 134152767570015) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 116558232961156) (lf 3359103) (lf 7231979452087373643814) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 123154966773806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906966672) (lf 954876376337989678) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 7674638242969750470664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88859811120685952419553314) (lf 113262784528414) (lf 103365904662576) (lf 88859811120685952419553314)) (node (lf 35738356211743) (lf 900812289282998302) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 8855392020763685584954) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264484952) (lf 101166881308684) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 26941055131685) (lf 918841538850160698) (lf 855787290541670460) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 1080980466318344222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 12349194254) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8781505941087655018510) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 954865386523361338) (lf 8781587031169715273788) (lf 24741897609229)) (node (lf 1630279) (lf 1117024657037197342) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 9371954912317672259668) (lf 1892515) (lf 1892515))) (node (node (lf 1812045835) (lf 3359055) (lf 6936768495413189017636) (lf 1812045835)) (node (lf 106114751733905) (lf 1080987066810892384) (lf 106114751733905) (lf 106114751733905)) (node (lf 120960239378634) (lf 9150422824656682041388) (lf 120960239378634) (lf 120960239378634)) (node (lf 136905372803273) (lf 122608163848252) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282159251) (lf 3506559) (lf 114360350015526) (lf 12282159251)) (node (lf 105565532897448) (lf 864791193677463606) (lf 105565532897448) (lf 105565532897448)) (node (lf 1745107) (lf 1117009263874179118) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 801715507710803976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 127004935774343) (lf 131954482479134) (lf 104465416306736) (lf 127004935774343)) (node (lf 34638576148527) (lf 1116985074618007582) (lf 34638576148527) (lf 34638576148527)) (node (lf 761883) (lf 9371954898024021098554) (lf 761883) (lf 761883)) (node (lf 136905641238713) (lf 1044931877552914444) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 872488965) (lf 3326245) (lf 90169885884436) (lf 872488965)) (node (lf 103915728511147) (lf 918839882200645667) (lf 1098982770468552766) (lf 103915728511147)) (node (lf 57729796874249) (lf 900812289283047464) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 116010422517772) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3318163) (lf 12349374500) (lf 43432789794827)) (node (lf 133603213598867) (lf 100065222246430) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967695) (lf 7822347323339725979692) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 1728620) (lf 16846250155) (lf 16846250155))) (node (node (lf 1532059) (lf 100065222352950) (lf 96768432144426) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 1116994971833925690) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406036) (lf 7527136373262611120182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 1044909887589253128) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727112224777) (lf 878304193461829676) (lf 855785096216035378) (lf 57727112224777)) (node (lf 1144019871287689398) (lf 123151745138718) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1728667) (lf 7822347334334842257472) (lf 1728667) (lf 1728667)) (node (lf 17114816747) (lf 882808885621522444) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 882795696851320965) (lf 3326257) (lf 846777894948012052) (lf 882795696851320965)) (node (lf 34637904994319) (lf 1144019869408149568) (lf 134154378182736) (lf 34637904994319)) (node (lf 7969930299079227113608) (lf 8855301938875533361192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 1004406082002976804) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 3342697) (lf 1071946878650515492) (lf 97316511015049)) (node (lf 1387172460931465236) (lf 900812294115098664) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 62127843418185) (lf 1116992771199516718) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 6936615357632695353352) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86441664369572064459407374) (lf 113262785069134) (lf 107763548586026) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 1144024266179592264) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023641) (lf 8855446061760190873654) (lf 2023641) (lf 2023641)) (node (lf 136355885498580) (lf 801730896981164044) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 128104447385737) (lf 105564055535662) (lf 855787295641944124) (lf 128104447385737)) (node (lf 12953575609) (lf 927843783054671902) (lf 12953575609) (lf 12953575609)) (node (lf 1810645) (lf 8265060189303468556360) (lf 1810645) (lf 1810645)) (node (lf 14093884496544365527102) (lf 884748) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4899020807) (lf 3473729) (lf 6272640672762163413028) (lf 4899020807)) (node (lf 35737416622121) (lf 1117004865827602467) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551710733) (lf 1008900880973807660) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807456308923179341512744) (lf 1098994319367241776) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 3506553) (lf 8781442903887011250214) (lf 12013723795)) (node (lf 135802102669479) (lf 1008900884195442732) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 1116998268757737518) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983758) (lf 7010510420318724866056) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 95119098552453) (lf 107213926793246) (lf 936849889374634032) (lf 95119098552453)) (node (lf 106115557187757) (lf 1080987065535823968) (lf 106115557187757) (lf 106115557187757)) (node (lf 729173) (lf 8855337977568157040698) (lf 729173) (lf 729173)) (node (lf 17114783987) (lf 801734195516096524) (lf 17114783987) (lf 17114783987))) (node (node (lf 90068884478223274941366282) (lf 918841538581725238) (lf 1044949475108126800) (lf 90068884478223274941366282)) (node (lf 55530505183301) (lf 954873077803057182) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272273) (lf 8265096220299510841420) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 6936768483318561112078) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1071934784022609934) (lf 1335429)) (node (lf 59926403964941) (lf 1008908577555374138) (lf 127555966140476) (lf 59926403964941)) (node (lf 13490512007) (lf 6715389554328785485864) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 9372026976508780085344) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3375445) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 864788446778294416) (lf 1117015860944044099) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028331806735) (lf 7600923344060025405484) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 14966816828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1261056275651919880) (lf 13086605347) (lf 1071947978162143270) (lf 1261056275651919880)) (node (lf 1116998273120780456) (lf 954863186225037366) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1744981) (lf 1144037459110920238) (lf 1744981) (lf 1744981)) (node (lf 132507124957392) (lf 936849886690279432) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1035920284480454790) (lf 139651063988254) (lf 107763951239216) (lf 1035920284480454790)) (node (lf 69823216705583) (lf 837764092583575582) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007643) (lf 7600959383852160712768) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933496) (lf 101167015542796) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 6494019607249497178132) (lf 1409392645)) (node (lf 846773498580123812) (lf 954868679756480547) (lf 936856481880997956) (lf 846773498580123812)) (node (lf 99135754527527676485877768) (lf 8264961092519480180776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 14966161420) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879698046982) (lf 3473761) (lf 846766897147379748) (lf 9961448981879698046982)) (node (lf 1089973376418857106) (lf 112159850332190) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191291231262545068174) (lf 9150539918246993887276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315742797) (lf 16376389748) (lf 7315742797) (lf 7315742797))) (node (node (lf 1548443) (lf 102264245608506) (lf 882806693443436586) (lf 1548443)) (node (lf 103916399648939) (lf 927847086018904128) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 8855301946572114755638) (lf 974937) (lf 974937)) (node (lf 8121131123) (lf 9127690248) (lf 8121131123) (lf 8121131123))) (node (node (lf 92919941079177) (lf 878307491996762156) (lf 12349489202) (lf 92919941079177)) (node (lf 1581121) (lf 837769590141796382) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 9371873836529263165504) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144052310303654074) (lf 12616957964) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 12349243412) (lf 2617368583)) (node (lf 61026049810471) (lf 927851487487967304) (lf 134155988795496) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 9150503887250951602216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 14966620196) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 3342701) (lf 134151425392676) (lf 114910844559503)) (node (lf 11437260579116744491030) (lf 1008898685172187176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 114912858317001) (lf 918836583665713198) (lf 114912858317001) (lf 114912858317001)) (node (lf 110620845065368920025317422) (lf 6124985639985762959368) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15033958544) (lf 131951059927075) (lf 127554758180906) (lf 15033958544)) (node (lf 9224227823600260169882) (lf 1080976070419546188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 9372026953419035902006) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 882795691481792524) (lf 2023543) (lf 2023543))) (node (node (lf 128105521160329) (lf 116561319460910) (lf 1071960077756121148) (lf 128105521160329)) (node (lf 12953559217) (lf 1116994970222805022) (lf 12953559217) (lf 12953559217)) (node (lf 1040479) (lf 8855365006862502707272) (lf 1040479) (lf 1040479)) (node (lf 140204578824383) (lf 7231862345302922264590) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 8781397866791225835556) (lf 92918464454791)) (node (lf 62125695672361) (lf 954876383787122766) (lf 62125695672361) (lf 62125695672361)) (node (lf 59929625468997) (lf 7084369473998944649260) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803303) (lf 116010422992946) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5704425491) (lf 3375485) (lf 97867675353126) (lf 5704425491)) (node (lf 105015642742935) (lf 100065222246446) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 1008916274136809518) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 6494019600652427411464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8412490009117514285188) (lf 107214597963806) (lf 1098979475960266800) (lf 8412490009117514285188)) (node (lf 105565801365676) (lf 1144046256412147824) (lf 105565801365676) (lf 105565801365676)) (node (lf 8120901705) (lf 8265060181606887161914) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 882798990016725004) (lf 16577781943) (lf 16577781943))) (node (node (lf 129204227498123) (lf 1008906378532118582) (lf 127555697737832) (lf 129204227498123)) (node (lf 117111747322053) (lf 1144024264971190302) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 8855446073854818779212) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 8781442890692871716878) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 6272631656766815633428) (lf 1335431)) (node (lf 33538393350157) (lf 1116994970222805027) (lf 130854501072956) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 7527046293573482151976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1004399483054063624) (lf 7315726437) (lf 7315726437))) (node (node (lf 909820593553129611) (lf 3490133) (lf 801730900873592868) (lf 909820593553129611)) (node (lf 1080969475564830864) (lf 1117024662070427760) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100948774286038799349235726) (lf 9150449846254446313516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 14161576004) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 153937533632520) (lf 92368640958504) (lf 134151559610406) (lf 153937533632520)) (node (lf 34638710399019) (lf 1144014370574942262) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632852) (lf 7379535399074901999670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367650955440) (lf 8560136001704948105224) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 26940786663461) (lf 837761894164414504) (lf 1044931877821808688) (lf 26940786663461)) (node (lf 69823216672799) (lf 1116987273641295902) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 9150485886046581620800) (lf 1810635) (lf 1810635)) (node (lf 1121530463204868280) (lf 104465953177612) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 828759098391920660) (lf 4630683653)) (node (lf 103365905588388) (lf 1008911880586788928) (lf 127556503011396) (lf 103365905588388)) (node (lf 114912455598217) (lf 8264979106917989695528) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 950356288330924052) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3162467) (lf 104464611000356) (lf 113809185431687)) (node (lf 7852236851) (lf 131951059927070) (lf 7852236851) (lf 7852236851)) (node (lf 1712209) (lf 9371954890327439704108) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 101164196659208) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1810621) (lf 107215269789760) (lf 7674692304856976687146) (lf 1810621)) (node (lf 138001394393259) (lf 1116998270368809024) (lf 138001394393259) (lf 138001394393259)) (node (lf 778263) (lf 9371846809433940754486) (lf 778263) (lf 778263)) (node (lf 991349) (lf 765693303332175884) (lf 991349) (lf 991349))) (node (node (lf 128104984289447) (lf 1080971124496269356) (lf 855781792983531570) (lf 128104984289447)) (node (lf 175926223028284) (lf 954863182198259742) (lf 175926223028284) (lf 175926223028284)) (node (lf 794717) (lf 9371900858127027437632) (lf 794717) (lf 794717)) (node (lf 1711434936395464764) (lf 1098986069003108364) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 104463537258516) (lf 13355786375)) (node (lf 61027123585063) (lf 1117002666804314147) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 8855446054063609479208) (lf 15772262603) (lf 15772262603)) (node (lf 62129454243913) (lf 11140751398) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027202705) (lf 3482023) (lf 6936741474914936373286) (lf 14027202705)) (node (lf 105015777091763) (lf 94567664042028) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 1080966172666970158) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 6493992579054663139336) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 417827) (lf 136350381768824) (lf 134151828045866) (lf 417827)) (node (lf 4362575931) (lf 1008919575893114958) (lf 4362575931) (lf 4362575931)) (node (lf 2023623) (lf 7600923351756606799930) (lf 2023623) (lf 2023623)) (node (lf 8121147447) (lf 1098968476816801804) (lf 8121147447) (lf 8121147447))) (node (node (lf 8560118005452542083208) (lf 123158389325870) (lf 1044939579503476798) (lf 8560118005452542083208)) (node (lf 565315) (lf 927847081589604382) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 9150539933640156676168) (lf 2089183) (lf 2089183)) (node (lf 1148555359906676926) (lf 7674593210272011567118) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 756683911430455428) (lf 3342661) (lf 828755800930730020) (lf 756683911430455428)) (node (lf 11216124826914795126824) (lf 1008922871206674467) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100344237589254090412032012) (lf 8855256905078282829868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 122608298688574) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 696341) (lf 3473789) (lf 8560136018197622521894) (lf 696341)) (node (lf 9076653869361651925142) (lf 112159850332206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966728) (lf 954875276826345518) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 828759097586614280) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30239724216359) (lf 107215269134366) (lf 8560136023695180660784) (lf 30239724216359)) (node (lf 35738356244511) (lf 819747494782369822) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 9150512904345811009594) (lf 14564368585) (lf 14564368585)) (node (lf 1693419988264583272) (lf 1098971775351734284) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8633913990596238000266) (lf 900822190994817082) (lf 1507436) (lf 8633913990596238000266)) (node (lf 117111478853765) (lf 1117004865827602462) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 8265096221399022469198) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 97866064740366) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 6936714443421567451156) (lf 1597579)) (node (lf 59927477723173) (lf 1144016570873266234) (lf 1044939574403203134) (lf 59927477723173)) (node (lf 57729259986953) (lf 8855211866882985787432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 14161084424) (lf 7852630117) (lf 7852630117))) (node (node (lf 1207006484530044938) (lf 3490135) (lf 855785095276511268) (lf 1207006484530044938)) (node (lf 7717969971) (lf 1144050657881211000) (lf 7717969971) (lf 7717969971)) (node (lf 131405666967755) (lf 9371846803936382615596) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960491) (lf 1099005866588143720) (lf 7449960491) (lf 7449960491))) (node (node (lf 3959676955) (lf 9664053283) (lf 7231916403891613597738) (lf 3959676955)) (node (lf 67623924949035) (lf 927843787484020794) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311307415701) (lf 8855274924974350483510) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 107761266884616) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727649128487) (lf 1008898686447255592) (lf 11812044848) (lf 57727649128487)) (node (lf 140200686117047) (lf 105557411610654) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 8265060184905422045248) (lf 2056415) (lf 2056415)) (node (lf 1007723) (lf 12348915724) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 828760197903564820) (lf 13221568645)) (node (lf 61026184060971) (lf 1116998268757737507) (lf 134153572876356) (lf 61026184060971)) (node (lf 128107668971721) (lf 7527136365566029725736) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 14966489108) (lf 16040927463) (lf 16040927463))) (node (node (lf 113259362508938) (lf 3178857) (lf 114360215797796) (lf 113259362508938)) (node (lf 4093943829) (lf 92368640786472) (lf 4093943829) (lf 4093943829)) (node (lf 53331750412361) (lf 900819985864507438) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 5460875831733246869512) (lf 1957999) (lf 1957999))) (node (node (lf 10551960965571011592206) (lf 112159850332227) (lf 855777394937020458) (lf 10551960965571011592206)) (node (lf 138001528610987) (lf 954873081829687368) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 8265096208204882935862) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320661) (lf 81371108376588) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97318121808009) (lf 102258474074147) (lf 1044932977333436466) (lf 97318121808009)) (node (lf 106115691421881) (lf 1144014369366392862) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305045) (lf 9150666030031676768320) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 127550597431308) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 127553281785876) (lf 11208417415)) (node (lf 1450033) (lf 1144024269602144328) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 819749693805674540) (lf 15772246155) (lf 15772246155)) (node (lf 62129453998121) (lf 950357389721616432) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1812127763) (lf 3408249) (lf 6936768496512700645414) (lf 1812127763)) (node (lf 105015777091751) (lf 900814493138354220) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573265) (lf 918839882200645678) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374758) (lf 6272640657369000624136) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1466531) (lf 139647641436227) (lf 9002812845468741419056) (lf 1466531)) (node (lf 4362575917) (lf 1008922874427998292) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 9150449853951027707962) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 101166210138124) (lf 16712130803) (lf 16712130803))) (node (node (lf 32438747504683) (lf 139648916504622) (lf 936856486981271620) (lf 32438747504683)) (node (lf 1630403) (lf 1116998268757737502) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 9372062992111659581512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 6936741461720796839950) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294115631238) (lf 3539273) (lf 9002776810074652622884) (lf 900812294115631238)) (node (lf 132503030833321) (lf 1080980471888609364) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510062301381) (lf 7600896322462261133356) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 1507411) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 3383707) (lf 8781505954281794551846) (lf 1237015)) (node (lf 106115288719529) (lf 131951059927086) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855446076609906933904) (lf 1008919572671741998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 8560081958509419560968) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88859811084653856798556166) (lf 116561319460894) (lf 7231979457584931782704) (lf 88859811084653856798556166)) (node (lf 69823350956087) (lf 918826688060915742) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885001) (lf 9150539925943575281722) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988130267224) (lf 846773490995822604) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 33538393350187) (lf 927843783054671907) (lf 104466221613116) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 1117009263874179102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 9150593980134220103758) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 7231970431693979353102) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 104463134605326) (lf 1106053)) (node (lf 59926403964965) (lf 954870335869190202) (lf 114361826410556) (lf 59926403964965)) (node (lf 5302198343) (lf 1144046255204073502) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 9150666041026793046100) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3440975) (lf 7674638258362913259556) (lf 2885787659)) (node (lf 132504104607913) (lf 1080987068958376032) (lf 132504104607913) (lf 132504104607913)) (node (lf 120960038027460) (lf 9371783753541599313964) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905372803241) (lf 12617146428) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282159239) (lf 3539327) (lf 1044926380263669798) (lf 12282159239)) (node (lf 1116998273120780456) (lf 900819990696493110) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728707) (lf 1144030862041055278) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 97865662087176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 127005875298439) (lf 136350381572126) (lf 7674728336952530599984) (lf 127005875298439)) (node (lf 34638576148511) (lf 1144006672784883742) (lf 34638576148511) (lf 34638576148511)) (node (lf 679963) (lf 9372026955618059157562) (lf 679963) (lf 679963)) (node (lf 136905641107641) (lf 96764271394828) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 8560036929110215540756) (lf 1409359877)) (node (lf 103915460059301) (lf 918839888039215168) (lf 12751568958) (lf 103915460059301)) (node (lf 99135754527527676485877828) (lf 1008898681950552104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 14161477644) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 3375457) (lf 7010609514903689986084) (lf 25840603750407)) (node (lf 837769598262853778) (lf 102264245534750) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405532717255) (lf 8265069181109560524844) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 1826924) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550627475) (lf 107214598701110) (lf 801734199408476202) (lf 12550627475)) (node (lf 105016045559987) (lf 1144016569598197818) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 7600923349557583544374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 8781695088973470040072) (lf 16846315699) (lf 16846315699))) (node (node (lf 57727649128457) (lf 864785690750451747) (lf 101167016017970) (lf 57727649128457)) (node (lf 139650863194298) (lf 131948911902750) (lf 139650863194298) (lf 139650863194298)) (node (lf 2056395) (lf 8265069192104676802624) (lf 2056395) (lf 2056395)) (node (lf 17114816699) (lf 936852081955274764) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3375413) (lf 855785094202769428) (lf 1105927)) (node (lf 61026184060943) (lf 1144021520621748288) (lf 1099005860212736104) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 9371810772940340330536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1044957720103157796) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059465) (lf 3178861) (lf 1098968476817391652) (lf 114908697059465)) (node (lf 1387172460931350548) (lf 918826692624613416) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 62128917192781) (lf 1144014369366392878) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 7010402333927667777544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1581201) (lf 123156242235488) (lf 936842188229836842) (lf 1581201)) (node (lf 9224227824150620029082) (lf 927853683088670796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777815) (lf 9150593966940080570422) (lf 1777815) (lf 1777815)) (node (lf 1117027414004498644) (lf 101166075904012) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101716705222793) (lf 107215269134382) (lf 936852088934760508) (lf 101716705222793)) (node (lf 12953575601) (lf 954865381221548062) (lf 12953575601) (lf 12953575601)) (node (lf 1810637) (lf 8855355999663247949896) (lf 1810637) (lf 1810637)) (node (lf 14093884494345342271550) (lf 15972810764) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4899020805) (lf 3506497) (lf 6494001601647080685604) (lf 4899020805)) (node (lf 62125695688745) (lf 1117004865827602499) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928820162629) (lf 1116987273641312300) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 14161412144) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013756563) (lf 3539321) (lf 96768163708966) (lf 12013756563)) (node (lf 105015642841255) (lf 1080958478233501740) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 1144019866924613678) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 125905692598437) (lf 10939121694) (lf 1044936280431722544) (lf 125905692598437)) (node (lf 12953559227) (lf 1117015862554853472) (lf 12953559227) (lf 12953559227)) (node (lf 6510288969) (lf 9150485882748046737466) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 101166478606348) (lf 16577880247) (lf 16577880247))) (node (node (lf 90068884532266470469812234) (lf 954870335600754742) (lf 114361558204496) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 1008916274136809502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 8855392030659290234956) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 7010555459613533536270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 9530343438) (lf 1597573)) (node (lf 33538393350181) (lf 1008913531397734458) (lf 1071960072790048828) (lf 33538393350181)) (node (lf 15503843527) (lf 6862963506918730334248) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 9372063005305799114848) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3391829) (lf 96768029491236) (lf 13624270987)) (node (lf 1080969475564863656) (lf 1117015865977405536) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 61028197556239) (lf 7822284272944942678060) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063144) (lf 14161526846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 153937533648916) (lf 10939924510) (lf 1098969576329019430) (lf 153937533648916)) (node (lf 136352328261800) (lf 1008906381753581622) (lf 136352328261800) (lf 136352328261800)) (node (lf 64327135043605) (lf 1144046255204073518) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957360) (lf 101164197445640) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 8486322021408760414342) (lf 774711505823563816) (lf 8560226095687728234544) (lf 8486322021408760414342)) (node (lf 69823216705567) (lf 864785690750451742) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608356753915930) (lf 7822320312737077985344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521802424) (lf 97863783038988) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 765693307761541140) (lf 2483134469)) (node (lf 96768634470564) (lf 954868685058244672) (lf 9002947964452679057476) (lf 96768634470564)) (node (lf 114912455614661) (lf 9371765736944066543656) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 134154579509260) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067773902854) (lf 3490145) (lf 9002857874867945439268) (lf 9961593097067773902854)) (node (lf 8929061901273685835922) (lf 113259361976350) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297806) (lf 9371900847131911159852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194661) (lf 639585914816921608) (lf 7584194661) (lf 7584194661))) (node (node (lf 12684845205) (lf 107214867136570) (lf 1044936280029069354) (lf 12684845205)) (node (lf 103916399648923) (lf 954868683783176256) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 9150449851752004452406) (lf 729111) (lf 729111)) (node (lf 8121131123) (lf 134149546344456) (lf 8121131123) (lf 8121131123))) (node (node (lf 128104447402149) (lf 918841537910636588) (lf 7010609522600271380530) (lf 128104447402149)) (node (lf 35738356260913) (lf 864791188308672542) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810525) (lf 8265096213702441074752) (lf 1810525) (lf 1810525)) (node (lf 7852630077) (lf 104460852903948) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9002857866071852417044) (lf 9597689991)) (node (lf 34637770743823) (lf 954873085252239432) (lf 15972810860) (lf 34637770743823)) (node (lf 1663051) (lf 8265069178910537269288) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1004399485067329574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456905) (lf 3162479) (lf 6494019617145101828134) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 1080956279210246184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573325) (lf 927843783054671918) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 666607518889443336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 303139) (lf 131951059927107) (lf 1098971775352274986) (lf 303139)) (node (lf 1548349) (lf 1117004867438575692) (lf 1548349) (lf 1548349)) (node (lf 1827015) (lf 9372062982216054931510) (lf 1827015) (lf 1827015)) (node (lf 8121147507) (lf 936838887815544844) (lf 8121147507) (lf 8121147507))) (node (node (lf 6789194545579406164104) (lf 123151745138723) (lf 1098981675520393276) (lf 6789194545579406164104)) (node (lf 12953526449) (lf 1144016568389681182) (lf 12953526449) (lf 12953526449)) (node (lf 778271) (lf 9150512912042392404040) (lf 778271) (lf 778271)) (node (lf 140204310388927) (lf 90169483231246) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110510650499207) (lf 3195205) (lf 91270471270436) (lf 110510650499207)) (node (lf 62126769446957) (lf 1008919577168183374) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551661581) (lf 7379517379178834346028) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 14161428530) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704425491) (lf 3391869) (lf 855785095410728998) (lf 5704425491)) (node (lf 135802505322663) (lf 102264245534766) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 1080973869248479278) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 828755799051681800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1026913085091496068) (lf 102265520603166) (lf 12349472816) (lf 1026913085091496068)) (node (lf 1564735) (lf 1144050654458658936) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 9150503897146556252218) (lf 729161) (lf 729161)) (node (lf 9372063017957968363702) (lf 936842186350477324) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 837764100167843978) (lf 1008913531129298998) (lf 15570763880) (lf 837764100167843978)) (node (lf 125907840344261) (lf 954875276826345502) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 9150593979034708475980) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 96766553096206) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 6493992585651732906004) (lf 1597575)) (node (lf 59927477755949) (lf 1116994973108994106) (lf 134153036005436) (lf 59927477755949)) (node (lf 1646665) (lf 7600833269868454576168) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1004407179635572744) (lf 7852597349) (lf 7852597349))) (node (node (lf 1206988890263601156) (lf 3539285) (lf 9002812838871671652388) (lf 1206988890263601156)) (node (lf 1466419) (lf 1144046257687216240) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 9371810775139363586092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 14966882372) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1269787) (lf 94567664025635) (lf 6567833617236861780010) (lf 1269787)) (node (lf 33539064487979) (lf 864793392700719162) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974708232082422267924) (lf 7600896327959819272246) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506722107568) (lf 103363220307976) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 22542605918217) (lf 900827139132686376) (lf 127555160834096) (lf 22542605918217)) (node (lf 69823216607263) (lf 1144008871808172062) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056413) (lf 9371846814931498893376) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 107764488110092) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 792714905525813268) (lf 4630814725)) (node (lf 26941189349415) (lf 1008913531800387648) (lf 1098986069003436100) (lf 26941189349415)) (node (lf 128107668906181) (lf 9150422822457658785832) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 950367283447365652) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174434898054) (lf 3195235) (lf 107763145932836) (lf 79174434898054)) (node (lf 3422855189) (lf 136349106503710) (lf 3422855189) (lf 3422855189)) (node (lf 44535523156041) (lf 9372062976718496792620) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693645) (lf 846751500762972168) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832607381) (lf 109960827043875) (lf 846770195682263082) (lf 14832607381)) (node (lf 105015911276715) (lf 1144019868133081152) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 7600977392753112088630) (lf 974919) (lf 974919)) (node (lf 8121131093) (lf 792714901499052044) (lf 8121131093) (lf 8121131093))) (node (node (lf 128105521160359) (lf 1144008871808172067) (lf 104465550524466) (lf 128105521160359)) (node (lf 1441187619047702576) (lf 1008906378532012062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 8855446067257749012544) (lf 6241820749) (lf 6241820749)) (node (lf 1711434935858593852) (lf 13153894412) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 882786898073387028) (lf 10134610055)) (node (lf 61026049777679) (lf 1117002669690388552) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9150593959243499175976) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 11140849702) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 936845489248256136) (lf 3539313) (lf 765703203366191142) (lf 936845489248256136)) (node (lf 101717107957927) (lf 819749699845537836) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 1116994970222805038) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 8560027915313891016712) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1351843) (lf 136349106503747) (lf 828760199782613040) (lf 1351843)) (node (lf 4094124077) (lf 1080977169931173966) (lf 4094124077) (lf 4094124077)) (node (lf 1630359) (lf 7822284280641524072506) (lf 1630359) (lf 1630359)) (node (lf 8523800691) (lf 11006148620) (lf 8523800691) (lf 8523800691))) (node (node (lf 8560118009301034123400) (lf 131952334995502) (lf 104465953554494) (lf 8560118009301034123400)) (node (lf 581699) (lf 954868679756480542) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 9150593976835685220424) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 747675610717143054) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 900799099506311300) (lf 3424585) (lf 6936741473815424745508) (lf 900799099506311300)) (node (lf 11216124835161333661736) (lf 1008922875703066708) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100344827939109294114947084) (lf 9150404810258172526636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 14161477740) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408787) (lf 3506557) (lf 8781496947082539794470) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 113259361976366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265082710607389065360) (lf 1008918473160097838) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695729) (lf 7010555456314998652936) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 56628540203047) (lf 109964249595934) (lf 846773494217146416) (lf 56628540203047)) (node (lf 69823350956091) (lf 837761893560287262) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 9371873833230728282170) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264583256) (lf 11408850956) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1053944578863022218) (lf 900827140340645946) (lf 15973417070) (lf 1053944578863022218)) (node (lf 125908377247941) (lf 1144026463994478622) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 8855392031758801862734) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 846777894545358862) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 7231862348601457147924) (lf 1597587)) (node (lf 59926403915789) (lf 1144021520219095098) (lf 8781695118660283990078) (lf 59926403915789)) (node (lf 57729796874309) (lf 9150359772062875484200) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 14966390792) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 101166076493860) (lf 9887797121270128132100)) (node (lf 102816619585683) (lf 92368640737310) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 8265060173910305767468) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846282987) (lf 15570985064) (lf 16846282987) (lf 16846282987))) (node (node (lf 10404224882845061103626) (lf 9664225326) (lf 8560081977201117233194) (lf 10404224882845061103626)) (node (lf 94902964506261946789871642) (lf 954865385248292922) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704470204565) (lf 9150422830154240180278) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 8560226073697495678984) (lf 16846332147) (lf 16846332147))) (node (node (lf 57727112241161) (lf 1008898681950724136) (lf 130853695766576) (lf 57727112241161)) (node (lf 140200551866551) (lf 109955994992670) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826971) (lf 8855355995265201438784) (lf 1826971) (lf 1826971)) (node (lf 1007675) (lf 134152767569932) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 6936777493816350752788) (lf 11074183301)) (node (lf 34637904994343) (lf 1116998271643877440) (lf 127557308317776) (lf 34637904994343)) (node (lf 119311039013001) (lf 7600923341861002149928) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 1004393987374891044) (lf 16577798375) (lf 16577798375))) (node (node (lf 113259362508934) (lf 3211625) (lf 1044925280752042020) (lf 113259362508934)) (node (lf 7852236837) (lf 819747500822282280) (lf 7852236837) (lf 7852236837)) (node (lf 62127843434569) (lf 918834384642424878) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 6051171642093026263048) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960982613777399830) (lf 112163273441356) (lf 8781505956480817807402) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 1008916277358231624) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 8855392018564662329398) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 9932275724) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 128104984289445) (lf 102265520603182) (lf 127555295051826) (lf 128104984289445)) (node (lf 106115691421873) (lf 864793387331960862) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305037) (lf 9372026958916594040896) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227967) (lf 15570108428) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 9932996628) (lf 13356032135)) (node (lf 26941189365801) (lf 927853686511222860) (lf 26941189365801) (lf 26941189365801)) (node (lf 8634004080183119200394) (lf 837764092583591980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 116010826203184) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422773267) (lf 3424633) (lf 7674638259462424887334) (lf 3422773267)) (node (lf 105015777091735) (lf 918828891647868972) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595473) (lf 954868679756480558) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 6494001586253917896712) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1351717) (lf 139651064135806) (lf 97868346441776) (lf 1351717)) (node (lf 532541) (lf 1080980468466057300) (lf 532541) (lf 532541)) (node (lf 6510288981) (lf 9371810782835944980538) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 91266713174028) (lf 17114800375) (lf 17114800375))) (node (node (lf 25841543503883) (lf 139651063988270) (lf 1044942878038360132) (lf 25841543503883)) (node (lf 1663171) (lf 1144019866924613662) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 7822347340931912024140) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 7010528438015769264142) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294115631236) (lf 3375437) (lf 93469494558756) (lf 900812294115631236)) (node (lf 106114751766673) (lf 1117009268907638868) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989769924) (lf 7822257251347178405932) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835899593) (lf 1728696) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 253975) (lf 3408255) (lf 104464745218086) (lf 253975)) (node (lf 136902151184567) (lf 136349106503726) (lf 136902151184567) (lf 136902151184567)) (node (lf 8855446076609772716176) (lf 1117005965339246638) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 792708308456046600) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88859811120682653817520134) (lf 123156241842206) (lf 8560145030894435418160) (lf 88859811120682653817520134)) (node (lf 35738356146207) (lf 954855485616750622) (lf 35738356146207) (lf 35738356146207)) (node (lf 778333) (lf 9371900854828492554298) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 855780690384781324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26941055131661) (lf 927843788759089210) (lf 107764756545596) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 1080987063388209182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9371954909019137376334) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 8781496933888400261134) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p38491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e7e9cf814b18214e7e395835f0f3217345b880ff27454e76395898f13220d3c9c48c19273a306c096814b18220db45b885cf01fe4e7c610879927470e0c1da885f10c223f4478881111de04fc9d0c5850f694e7e2de85d10e7a15dc3af87a70fa21f4c9b5839f0c7a0c143c9539d8ad616d42e4834f0e56177445488af11e222c447788670f6a1e5c3cc879f1842303c2ea875f06ce30441da836f0fa54e6e2b585dca7331f0c9cbc8fb11fa217c1da53958706173c2da935b26f223bc29688f1115217729c9c11d0f3e173c0818299070e0c8c42c88f1102604fa9c8c75b06fa4de29c4d38916e14e3e204844aa71b4a043da538b91e223ba9c4c72b01fe4e1e2b285010b7203d49bb537b8aca14042d8937aa70b173c1ba811d027d4e0e0a38abaa6f703d49bd42c585320b129c0c895116223dc3da537f8f6a4a0492f489191c222429bec5010abe4dee28a928324bd4de62e6879926b61f0c47788f111fd4dde28a810f26eb223c4788804a6e704fc29d87c2a6e31e9c3af85d507361f4a9b7c7b50bba4a0694088eea6db1d7c2ea866d0c221e9436787d0a6d7141439f869f0c214da62c687b4a6cf22c440c53658eee4d8e45788b111c94d861da935f90224d7647e885ea6b71e643da53598aee1e3a0b1c03702c54d5e2ba85c50a454d562e183ed0a45209e2b881128fd3116c93c464d80d6209c47487e88c971934325855aa6a71a8c36e533b8f4e1dac3e9531182b21934988528982b24a24172855b0c9a4cea944c15903160c1c3b09288a6a3181c30580e705594d3e472934d9162202a989c62f26254d2e23086baa69302442d653478afa156a244c6490d4612240c848cd82ba23329a2c69d04a202240f253438c8606d497c534180ae156a94cc5430a8a4a6299fc0890496079299ec57d0d161e4299dc05f03194ce604681f2a66f0f5423783eaa66b20dc3fcc8a50ff2025a999c83110394cc60ae8721055521ce4528872a65f4bcc40e532d82ba17e4155532b8c7e1842994c3c305294c9e2068020a64b021c04f532387aa143c1f4532182ba004c15542af82ba17fc303819100260aba98fc15d002200640c88601055d4c760418096a6371b9c34753198aea156a98bc6290d214c569498690a627147c3a5531180be063a944c64d0ab51e5602092888f1b1e342a287949183236446041278252049c010530f882e118496c47f591d61fd2986c8fd11b54c2e41a87e1255d1f6e3ed80048fbb1f7400253098d4a16b2983c3d50c46143c1f5525982ae4962406c1130fcf1f9c40653058b4e12120b7c1570c5a05ba981c15702dd4c0602d855a88070f6c20152ff80be156a97ec63d0d214bee31e868ea5671a6c0a9808708de4aca97cc05903194bde318816b82ae05aa959d2b303c94bd639a8662919b038c95f47e58fca2332979c8e9104d4bc6043846f2566079a977c157008618cc0b7482b8c3a0f54018846f0e760faa3f0c7e1105522ee2f987e51175078e34d81e2a5db04dc2d6483d904e23a441e41878c2200840c3861100421db4975c10705f14ba600c81e905594b9e2e2813882e3055c318872102e2002c15552e58e421d0a971c829106723ac41952d38352055c971816d0bea17dc96952e3800e00240c685ff03e54b860ab800902e14b7e0928346a5bb055c0b852db90621fca958c15725614b661ed80430c660ffa96bc3db008618cc20052d582ae18b40b5483191d220c2969c18d091300440f944838912165424152d187b6100c01085c7259f115c24252cda50a04e2965c09f2593232c963c8a50ff14b162ba92c38b8a1492960c7f710e3236443852bf8e420ab295ec087041a027a0b4c15702d14aee0ab80430c6605b295cc8c91043236441052b78d4e024c0fa52b58d4607ca959c6bb106223a446352b1864e0a9c154800b0bf205c2957c153009a092c0be52ad91fa204205fc62b0d1902f605e8011017d1d1e3908746a5534ab495484c5096e2d5a956d2a9168212ec59d52ab8e762d82954cb47169a12fc59c52a7809618e40be52a5837e08ca951c1232543024c2d6529f8a8214fc045808f0b594a761dc929b91be238443152998ba217943e885a70955318e07a8c628d2f235443c46958d2e17d434a52978ba214142b9855a9daf06740ca8ed6a52b17442678453095949ee2e9927aa0cb05440a7815320c94a4e21b84310ab54a4635186dea51f1a940f946db8d3e1b6a3b7c55b0b5a1c8c30887a50edd4a361a5928b8f561ea4308444d9ef609047ae4447889a150c223528987b6147c3178402a50f055c31981708d3f1a8434f85aca50b04840918020a50722a4335c8f1111d19a633585e90cd14a0647888a88f9717542ad87cb0b5949fe2bc85d109aa49e42ca85e68a6b14ec29a87c2a4fb174c2048453099a12b293dc409096149e620485d109aa12b293bc7a70fa949d62e884e10b7e179a939c7a70e4e0ab2371c6a303ed1b8637185ff0dc149c640888fd100549be3b583a6a4db1f0c935c81911622412445c1ef03e6049435284cb8d4e16b21a2c42107ce132c43788eb11150d0e1a285ab068549a6314868ca4cf0d441da526585320b42931c5710eed49861bd925c8aff1bbc37592088a531404294857f0a29497e2e4855f0b62177292ec103027d496e2b585d8a4b300fc0b8525781c60aaa92ac14f02c5) (ReplayFast.packedGroup 6 0x322493e8c8c8fc7001445287e2a7db173c9f652b582b64ad2a26c0ff021d31a61bf8c68a4bb173c1ca925ca89702ac63053bd8b9e0e4492e4ee988124ef244ac8b111293b667938ed903323ba2442c8fd110904561388ae682170454297810aa8930e4ca1b54478f164ec49ce5445821e4e2443154438a5e14b416953d78a0a4f5aa20c50526a950fe459943d90d20eea469c8d511a550ee3b0866d0f1550e61c08b88a86f05d4169542f89ae49eaa13c79f0ea24cea60ec5cf183923be3bb82f385e623ba9ccc37501fe0ed49af9384a707499ca169361a71621828b0c35f22c14cee1c7926d8b9a49b260fc735157715c4a17428f95760a3a60dd41d0eed30462e69398851f4e0c1474c0f8baa509a5b8c4530b590a3e1478c1f183630445b88c0f18430d543cf8c0d8e6a4dba5b8cc0d184217545b8933a9843308460d9361182150d63a8856927fd50cea07877696e3306c6088c0d06de50cc610839f16e2303c1478c1f0ad2172407f8c1524cd50ce60d828f183e15a41b7875127ff17242da879927fd50c62b880ff0e6a50be087934f0eed0bce47888dc85e30bc42ac82f2a85b1e7c39a93baa4db49b409f542b8b2e16641a354298a021ccc28a5427873e4ceaa12c75106ee4e62a11c13f26be0ee2a10c4a50179302e60583b6a83f1ba43d8541d8cd623729b7c5c90ad216d49b752c58a0a4b12a0dc2d10646213c42cc8f110b14c3698682d0909b23f4426541991ba1dda986d30d1099505e9d388da913323f444c853ca82b1d943b48610981b2aec606828f183e1d5460d94138b9215a42da85dd115e22c447294118e6a498aa07c2c1021d50369d983b8a5871414961540b8b1a4e7a435c8e110d550262e884ed0af2179a435c8ab0bb921a64358868a80f1cdc3bb54059206222646a8888a72b173c1ca9394a8071cd43bb54018eaa49929ffc7c3275217729fec56d27f719643bd53f981ea04329e0c5cd072e4f029fbc567099217629fac5090b594fce3218690851f4e0c14753f18ec61e3a9f7c799273d4e8e2df84e70bcd4e563cc93a324b9204642f886711fa22c440888af272a04fa9f6d39b01fe22cc09f881b90d6206a9f5c8e101d6201c08753e9857e4262428c8e110a14f9e08793e591564e264708806a6e71ac49284c198ec21d74308428f98220a3c6108b71070617349c480ff0f320d7c1da885f10c2218c43388fd11e2238445888fb26e623bc40388af0f8616143da852d27aa1cec0878c1b183203ac2bd93e38b824f629e3c8fd26e54e8e935939ea6c316d41af93d5115e22c443393a2a6bb4ea49ea4c1da6c204fa60bc8f111de1eda60ac85f10ce23f44588811115e04fc2c285dc98270df49cb93a498174d7447d498f86be0ed2147d3890ebe0a3c6089371181e302c60a898f0f1e150c2bb857b0afa306460d8c130b62172460b925b114e23f44088b7101fe4f1a60bc5d5096a132425e8c1d182e114c9dec6d50955302e1478c1126e2303c3af93890296306c2d98c0b131e1e3c3c6855d27c62dc48d7c5c9023a176c45388fd01fe0e2c9de498f851e30449b8875f05fe303460785d5131e0f2c1e287d316e21e8c8d753e3898e130c60e868518254efe9df8810a7c31e943d18610a76314243d18728903320649d883b6a7bf09448bc53dd8a0a170c29253db8e764dea9ecc5050a494f5e1f68520a7ab17249cd53d38b8e134c2298480a79703ac08749918a0a1482147c75f0baa0a3c3e989911576306c2e48c1d06de16d460582690772219c2b588b1115e17729b6c8b1115d2aee0a48aba93231d7c9c493cb0f16175414787d10c7a1af43e9878f1576263c4c886850cf21b54382870718264db46058c170a121ca416a818b27a6052460d53d3880e159c25e85cb0b6a17748829193114e090447e888509310a3e3af938927961e2c4c789910f464e743d38c0f06aa0eb41b6828ea7a3038c15353cb8ebe15dc60c857b2796306a9e7d271021d4f2e2e4925f114e22bc47e88b11022219c9e58b7106de175407f8143270a303c3d393cf0fa2302c60e80ab0daa305a9e5c5d50fa61e9c6078b7100ff03fc9c2407d80fa001c03f53c98f4e0db29cec67926d94e5629785dc851f30741478c10a7134e0c6089395184217549ce898f13224f2460d857b2712306439e873f0b7a179c1af93cb183a0a3e605828f04d245ea9e5d3c326da13cc146870ea79316d42b585c90bba229c45488af11fa23c4458881111de219c9e5872b272a30849c18c11279217543af8c1d0fa64f3e1b78c0b279b09a41dc53cb8b924e0c608939518421d7c2ea872b27921f4c3e8836f0daa302c60b93c5181e0e7c6068b71020602ac0a153c98f2e1e9c3da8355181d4f1e08e85cf027e0e2c60551af85920e1c8d753c58f3e0d543da51af85520d6414c91aea7871b3c3688610a6ff0d7c9bf53c18d821f129dcc5cd27714efe47e88a6a6e717349b953bd902204fa9ddc3590f694ee62ee88a711fa4dce40888fb26e54dde2b2850126ed21564358854a76f497c9dac3b5276722bc9d8c8b110cd4ebe1af935aa75b14042b280ff01ea043c401880511fa23c4408888f027e161428a53ab8afa1a143c953a9914e4e9e47e88faa74b17343ad837d0f854e569c19394a73f17343ad83950f854e569cf8c1b0e5630441af939516e14e8e1da83811815)) (q (ReplayFast.packedGroup 6 0x222e0ad888a91e304749a748eb8eb65122474c56b235d23862d8937c91bf173c9d648d9841a4aca468c2c128e5233e26b8ee8822b09ac08a41638c4e058a462c151267d22e630f93368913056c24448b783363b5a45ac01b25d122c60cf92a683c7054c0f141418b9e05020bcc15102f1177e2e485de82fb05440be417b82a205ea0f2c15303c9079e0a981e687cf0f541f343e987aa0fa21f5c3d507d5145e2808516892b172c24a45158a021452288c5010a211f0e2e687c2828b173c0a2413d8b9e04f20a1c5cf02851f162e687c48f8317343e047c98b9a1f2224dc5cb093512662e584988927172c24944978b96125a2c7c8b10b1d1f7e45887de90f722c443d400591b200123f6c8d90fd92276475889c8fbb23ac3ee486f91d621ba40fc8eb103d14f6470853c914b238446f480f91e2203a440c8f1110121264788848913723f444d485791fa215a41dc8fd1075217642e88d091472174462487590ba21d208fc8a5023d1fbe45287ee8be723a42f947db91d21f6a450c8e9119d1ff647487fc8be722d42f9489f917217ca44ec8b70be5163e451858e9137227c2c7480f9142163a29ec89b0a791f7e44e853c823f203c08f40058fbe001299dc7510f42047499d54958c7205fe0a8817ea7ef17249fb5493820604fe2e7813ea7af15ac2edc5c90bb54f4619b81f10c0e07bc9d8c01905594d5e39080e505b20aaa9aac5750b864f5a3e3c5cd0f8d4d163aa9262a4c3173c930534382ba4f4299cc50526ad4c1e01a9306a5f3054c9a252d382b64ce295fc15925f11d1e3188746a56f057495f528f8c924a4293bc15b251d49d62ea9276a4e7057493946e382b61b8a1fdc3db07f510061ed84008e53142439440e98a1603a20b6c15702d9063e0ac818e832305640c841ef82b607ba2f3c5d10bcd06360ac818c831705640c5418982b20622293c5050a4d148e282852288bf0f7c22f43fd87b60ff21ffc3db07fd12b62e984ac882b0f7420a41f782b607da0f8c15b03e107d60ad81f483e7056c0f944af8ba612ba255c5d3095512c62e984b08967174c25947d98baa1f623e8c5d50fa11f562ea87d4855b057415642ab82ba0aaa153c15d054d0aa60ae82a8a4af057492b47d38baa1f4a3ebc5d50fad39fe3b293b0911f05649a1486b82b64ada2eec22325a514962bc9274885710ac0a48ada885714942158adb192215ac2e4828f0bba322403485b5111e21aa2eec28f135215f42ee868509e21e4c2aa87630ec2112c221806f2576063c85291ef033243ca403c125027117762be8c911cfe323c2828c930ad617242da85dd1156238440388af26aa322ca48c6b123e9523e07a810ea90b102c2ad547b8d62417a292cc91085616d42b585c9051e177445588e1100e39fc6478525191201a4a484525992215ac2da85c90bba22ac470880728f6521456d85c50a0a15ac457852526ae0fd4a4780632923223c089548f8e7a13c434285c5135226b4225854f081a102c942936b0e1952166488adb192614142b585b50b92177445588e1100e22a44788881115e4d549ab9485191610d4a46c4c70d624902457c0eb115d52162e285050b6a14949aa93570f0a322c1f09489098e5212a45c13d0b161252a41d489191a112c22484e507c2520c64554898812136422554879916521664694838d6211442395481802603eaa3fc10124b715ac2e4811327ca496aa3ec453090951ee2bb8e7f191d51c640688b29cff15ac92f80f51156238440388af821e223e07f8b8e88570c3c21545d9a82e1dda215c28f192a324421585d9191216d440445d9992a32442ba8c8f111e51ea215cc910bb210aa447c5010b6a15ac92f88a9115e22ac47888b111c2223c472880728e117661478c950ad617242da8e7f1926196c8f7873523f21df431488df0d1e238431e88ab23ee176437591f4a8f732541478c930cb647bc647873323f218a43a086010d1d51e62da87990ea251b273fc28f1cfa39fc2da856b0b92177445488af115623c445888e1111e23944039471191e171439a87770efa14ec087811301d6069429192bb214951c639985110eee1df41f0853b0ca2044c0319471088d515608082d28a4303d4a2a442b851e32546488c890cbe148464785c5085551de32f842a8a43322464a828f0a42497a435c11310d6201aa3ac5d30812156aa39c2c321354e8e42c8812a7370f842414c6187223182441c8f71162220a471c89511ed23562e893a290f318b4348480b82ea43e2404c5c92736148645788ab11622384472880728a510ae28280690ae2238c29d85370226202440588d5116221e4472842b0efa0f843958520a8e313c456d54538ae201a432f9452a8df17242ee546d8ad251b2a13c2f30f694d3e07f942691c714142b8865f269e1dec29c88e311ca23544588879101610ac08583e101d6148a9a7c57100d2197c089934f0ef551b647787b4a8d7173c07f813e885b12f42165469a5360ecaa33c0eb27b1519642f83b690ef238443b5463a7ca042aa30c80711c2218c1da545f80d22b72a29d453022551761328c5ea84b17343d0942491f723f42e688fb0f85516e3d085cd07121d6c3e153b9a77214bc296926ca8b31d543bd45138a02144aa2bd4450775515639b9376a847173ca1154538a761dea216c407085951463af878ea89f131c26484c11916) (q (ReplayFast.packedGroup 6 0x54ee8c6850f20752b8e0a38ae2aa731a1c3c655378db21b5c3085535882a156aa99c3e3247154c63cf889a8fbf1f7c472552f82064fbc3ad853d120154b61f08486aa5753ec09e52698c5249a4a94c6010e85549e31783faaa4b115c2435523a6da51baa90c71f0e85547e4528776aa3b1e9c3ec551b881212aaa8cc8a510ee325aa73c6b129ce11caa8bc4eb090954562d48484aa2718bc2005511880e503aa57c5b10abe130c1f194aeaa1f02d4010550d80b20642a85c75f0f2554263af87d0aa0f0a8439455058eb652aaa81c6810c21540622984b2a9ff18cc20154fd911222b2a7dc539092953e625c940ea9ef0e1c08e9492a9eb102427d5401870e5002a79c63d0dbd53c660d8514a9df0e3ca3554ed88264a5aa75c8e30f6151b607a946d29b953a623b94e78b121ec2a6ec5b901ea5372a72c3e101d6148aa5dd4bb0851538e2d38486a9c3060c3b6864ea9bf1d8c3c954dd8e761452a6dc04f00ed531e3cc8751298d53663d387d2a96304943d394b0a9af1f4c3e8836f0d7a050c24b94d59112205aa69c0f526ed52762b580f52939534615f90c8a99f1b043e254cd8f321f02a65c10f299314ec3bb54c78d7e1f02a62d3750215530e22a8610a81716343e152f1a55a4e9c92ed40b24b92b6e2b992f0885710ac56d54c18f321d443e054bfa73e505c9a254bd811a4ad2644c39519124e7aa5dc539022552e6a0a87d0a96b1e84a44c7510f85519e3959466a6d7102425652e987c652d264ac4570901324e20384949923198c44e88be991f0f840759338991b11542d64c8b820e4ba2644c905134f4d9c0a1442b829210aa457c57b0bcd10ae4578c91134e322c2618c89096a10ac0398c930d1212e4646856b088e0f84a448575191e322c2d9946f115219ac9b549a7915e32444d38c89097a323425a944e934f10ac64989a7192a324445784b500e61a2422383e107da323ca5bc56b296b16c4399925f25074a0c2884c93992222bc25a8c93098e13046458c8d289f114c9fc49ad80e652d24d3cc910b6a269c64688af085626b4a2784c901863224a5ac57d0d1652224d6cc930d0e26b464484c31916114c45784b527f3171c24249ad80e615f4a4449a78ad622bc25a842b097a12e46448c8b00e6269c4d683e1191e4fe4a59c5130cd622a4a3753f9885601cc45784b5135a4fe245dc8bb04e552c63e8849d0b5952be289866b1152176aa56c75129571e643e154a98ad6177aa53c62f07fd1d2e22984aa8e8b1d2c2fc8744a94b159439985b9283314549bb866b0a765062a51c45109295286051813ca93f186c92a549d8b621ccca4dc5db25061452a4cc6490321525e34f86dea91f1f8c44f54838ed61f4aa36d37502194bae0c092ea992f520c3b94c7b8d621bf2636c8a528da51cc1f0872b0a4d22be0a48c91115e32542b885b528de22a4455938b114a50b439a8c7b268a1ddc6368751181e325aa45c733268922ee45d8844a50f010c9435487a6c6177aa41c537084d51ce32c877ca8db21dc4528659084e14dc3bd540f88a2124a9fcc0f5191d318602083fe971f1b041c987c6935b0fb44d349aba6ea144a4d3c68b088d22be0a48b8f192226b44d380d501a20524648856b171e03fc2e285771356322c2d993d711564e2463088aea69f1e649e04c61991616cc9eb88a91102229c442842b07c23184644934f19261a1c26f8c8d080e114424986bd0e1d4d3e2d993d711564e24454938b110215ac35884730b121ec4a0787b698c315dc21584f10d1610bca418c929357269c0a48c910ad62e3c07f84e509a6322464684070bbe229c9568885135526b664785b127ae22ac9c4856b135303fca4749a7829232442b58b8f01fe10ac4d393f90b8a15dc4d48c8b0b664f5c4559389021a03ac9ec85231e461cfc01e807307fd26a60a48c910aee51b42e2856b085626a44d68c6100da01c4039934f0a46120407b8457004151b62b588771156177a9a7c3e1191210a4242840708a63232630c14919222e3c215934f0d0e0a2463053f9829232442b58b8f01fe323c2d893d711564e249fc544b800a1fdaa24c82326ff4b1c05049a7934e10ac968c2890d0e1c5a630c5770b8a10ac4d489ad18c2264429184810e7a1cfc07c80f708aa115c96e8611004206140e94c6181ae15ac07f842b07f20fdc96e81d9060231b463088a70bbd318605192ad18c2050a4d3c063029232442b58b8f1926269c2e2857725a2177c45488ab11024e2c9c4934f26fe22be4578522a6ff322c2d98c9307c24b649bf53ad8ec61e429bfc6b108e642ec2c487b1057e1eda9a7c149192215ac2ef81491922324c9688c89171e03fc453934f191a4df62e2947ca69f2214956840713554b462bb842b0d16111c1f68c8b0b664f5c454888125a1269e2b58c8f0b624f5c45388a9255a221433589a719124d3c64583e326d703d4289534f934e322407f80f50a260f8420d93d3191a26aea2585ca934f018c07f842b032626ac4d384170afa1a2ca44844b088e323420283e10b96144c05280a9004e03b403587dd0fd54cfe01c803d0a45015602a855aa66f0fdc4c852f18b7a179a974c10500414b46223948907c20fb4a4352b380824b42953c73d26d546be95286948b97172ca454ee98c3e4bc21a2c3d506893b5e2da946c982b16d49bf48fd8b923052408c5c91021) (ReplayFast.packedGroup 6 0x18ac01e8400ac7b159c2ef55618f425582b1dc52b0a72176c9df813eaa33171c09c54178ada1964a8c50e989821afc87487c10a5a14dc2ed94fd092543a6481890511124db4249852b0bb542b611a81f0a0ef00f4315843b07fd419e3a894169dbf234c4564ed5882e1a3227dc5550a8a112422180d109f53b4e76a81a3033a069c7694ed59daa06940cc8ede841f083c83b917a9dab419c76a5077a11e086c7c5420f841e42c41088fac841f083c10a8f569e071b5427b87169dc33c0c0d281991dc13c0e87481971e05080e101907f1eee086c89d4203a0ee08241018f56a0ef42b483b8f69040e3d2283bc20d20ed42b67d590ad040a44dab1cc20d240558de2b484c72b75022e04580b6ac6b2a3c32c8a509e7700cc01b802f1e7558ce18b9140ac6313242618a62a937157ca4d562f899e179ab16c1dd227541de10f9076a18f4ddc185507da0fa431c100908c9eab3d548638219211958ae15c9062ac53423c7ab82192191589e8a0918503fe3ec2b12c6a303e1419e0cf9066ac4706f40b45073a0e6588c8ac81fb2129588e1008207210141ce8939117042641ca81ed1ab207a0b0c848550d8c925432b10c4972c3f16042ed561d81d65102b0dc5b30bb558662d984c70bb5585e38b84a50e1d585601f8526ac2700fc0218522ac23180c30486deac1f17dc36f560d8b8a2642abfc3ed2b29521eabf946ea8cf22949c49466a7f715a4264948727f511de23b88a8ac1715c408754678ae24d14a33810eac130aa439387250fa5581e3a1862f0a45505e3bb94170f8158163258190ac07116c01054418aea5102b00d4150fad01c6038806d004157fe3cf87b4ab7f135c38ac6d50e2956f63329419914620929bbd3772b7e15c4ade87370b6203d4a0c559580e65652adec3c506061d149bb85712b7e0bf41e595bcabfb4efc9eb55fba8de22ac4529389286556f639a85b528de485c4558359114a1ddc3a687552b7a1f4c3d38d18a6ef0c0c9bb814716c157e63ad93fea7270d649c9537786060bf49bb55f7856a0b42adfc14b06060bf4adf95f59c064dde07a9376abe754f41f355f18eee0bcc3dd55bf82960bf4adf8bf90e6e4e1c0808bb6ab7f052c17e80ff2b7e57c469e94011af156fe0a582fd060657cc3a295bf07361cd469e922b07223402af9c0ff2be31cdc9c355efa6ca51baaf6c211043e40daaf5c66500d61fbc46155e9894a13eaad9c4b92b07114424b5401a802560ca7b4df9820256ca3efcdf90d86341a3bdc7df0ef5306e3998c1aabcf1ac43cf87b6abcb018c2224c1b98361442a00c103280156c607a95b0abc7048422f85acab074d9c4294145ab060512af0c7352bbf1e7caeec35926dd576e2da88ee8b1f163c47b5381a7021452aecc8210fed575e2b285b90e76537444888f32775225635c87b6858b225416255958d1213c422348ef8e6a23ba842d0852bb2575c88d821b1ec54216aca90851e8608248385595ab2a3d0410a9076abb307ec109820f226d575e101820722ed56560ff81fd1e9152060708108a79f001ca404779807e14a631892dc8a2f002400c80fa8833565408741118a02106444688970cd622643f388dd022210743bc441b81fe4f3ca3544198a0214a428b841b0222200c3f3889911ce106220dc41b0846226446d8778abab160ca3753a9a752176aae9c5b70a295746320863f0ab5573e2d88514ab9b15ac7014477910211daae5c299161d56be2668480a7d356bcae593e92365572e15a82b9216156be86695af242d23ee47d85da90ab215444b55c98ea21d5458a55c78202043aae2c5b528dd570e39b85b729e1570675387af1d59144e1f1851291c7238c9ad55bf9c0a34f45fc94bf8f321cd4a5f45d98e6a1e642ec87c2ab7b1d443aa8d42ab771ddc9b185daab731d443aa8d48ab6f15c445293890ef614ec087559f8ae2567aadac72124ad564600481f2a6ef16e439d959126ee56ce07f8bbaab6316e4ac855af8562470aad6c1eb0c2156ae42a8906912b225442542c586b20b12477c8ef285956a620484d70895569e1bd81032b4b23f41da55a389ca035aad0c1252aa5567e2da95418e6a5504a37559d87ea03e499c5579aaf2110aacdc7e50d75566617f8763275523ee47d88a6ab2f02aca6b545fa8be0a3aacad3891156497aac9c57d0d0a110aac8c1010e764ddaac7c4eb01ad56369c58812a7e30bfc9f8558ba7161ed2ac4c08d0041561e1cc83d0ab0b1cd4a655583a9aa1262ac0c5950bcd55fe97888a6aafb0b444268802aaf713442575579807a100aabbc3df0b5955d617e828707a1106620c8778aae71444ab8c3e1090155be2d885daaadb1b542554ae38856052c571526ba4d61f1aab5d53f085555a639d93baaacf18f49f0556585fe558e3e987d728a21e4c3d287a30c7a18a43085561871a533aaafd3e10fa15576353809303e5556e429885126ce4976480925caab304741c787a12771555e3a887768d0719dc3418610aa834d8c9a24ae38856550457153bb8f3e4eeaaaac89f10e60f9aa77d26b29dd55460049550aaa71e9c1a355518b8e4b32aa7c7990ea21ec43b986e90f81553696083e6aa97196c3be55498d161e4aaa3c5c70b59550621595412a7e497c454866b29b955161ce93e10fa553be08e94eeaa87051c55055418aca15ac654553f828e2b92a9ec8751049)))) (q (q (ReplayFast.packedGroup 6 0xd449cc543381fe1d441c19433255a4e9cb935731870630742c68c10ae5f0d4c9cc543390be50cc1da45218b6e1482b96c0f701f20082a19c57111b6200ca19572b8e6a5ca635887b2ae4f0e0ca44d4890b1a51aa938c37501fe39249388826ae4b0bcc3d857238ce219f49f057218eaa1d44698571f83ea17dc96e571d87ba141c2ad571b8a0a145aaf1c0190a16578a022c1c308660112b8cd1e323ea11bc7d0507da0fa5c6410981fb229d5c668cd820722455c5e7c4850f1e6d447688e821903fe450a88ed18b041a4472b8ac12308b60252b89cf3d1e66084c79b571182ba056417b570f8a96142415682f6ad4f0dd4b53570d889611143158402a37745248dd8317240d501e2b19406864723fc42c83228efb14042db880e8eeb1dd4296877ca6f31d442dd873506be4de2a98c11d2a615bb62b196ec92db25ac4b68020a6d713649b5570b8ed61d9415555c38ae203d4ae156afa95a2c52289c5b70a255a9e1b8837717794ae610f92b8aca70674b2953878e764e1aaf3c5bb2bcd51b62b2946ca5d3159c974554b8ae2552a644c103191151ce2b39472982b1cec60a569186fa5a42b47c3972d4d5936b57968e9bc707fcb264dc39b86378a5c7c75b171d526e2d8949aab9b15c4ae654598ae25162a8bc5c72a2d0c863178320a74b1e649d24e85879e3a12b17c5bf2c5d591602e9644ac4700ecb115709811a07ba64ac5c719295c1e2bd9450a9bb1594a6e48cf8baa233a0b1c14f02c522e601888b8ae0b1c9430386010dbe1c9c3ec55638ae6558ab81c4ed0dbd4ee63cc838327715bae191885b10b24d9c47f96eaac0712c425784112c055c063b4876527c24f0c3ea53198a0a4c62b7fc4bd080e124a299d2ad0b9e1e7c9c2811d0a66226ab77c3db0c1a17ec2e296eeadfb1144b2456fb86aa579ab7cd147232207f490156f787b60f7c2e384eb09014e0639d9380936b15dcb0649af935e1ac435c89b4935f298c35989aeadeb171cb1b555386ce04941cd9552ade723fc9c587b0ade34e2c9ad56358ae616f44c8506d87be18241ee860309ba58d2277c3db07ba180c2fd857909de110c22280730d1d3c9e399924c9db33c9c76c819f034a41b2b77c74313215bb639994eaac6f0f6c1ef8486ac6b1b74255510989ca1202860c6dd096542260de816ca0d71b0c35f89de9e4f3c9c884819721813b9e2d996369da758d454348b79da6422445b906b03423b9ab75c11d2dd30e3cb73c7c32dcb14ec09f433b867616b2b71d0ad04592936b7184b909862932b71ca5f097a292ab70c4df21c15b7e7bd8f9d04023d9a870c3df07ba55b2844ced31dfa42240cb90e0ab270f6c1ee9592adbb15dc8e6c5c50a4546a62bb8522a14346a485082b123995b6e5358a5d07c62a0aa75c5b929d61452ab1c5bd0a450c8628f8400863f0c842c6831eaa0719d4a8147bb8af61d7cab147b38f66160c3dd56d98d661c02b6bcae101562b52b6ac5830b1a4fb2b69c81b120e1f12b68d6c11c2538b65938387162938ae6e086c91b55386670c8e2b1c460874716565182ba056c1a547298e52184270ac04d2ca122c60a888b09c27384c70a56c38b3e16742ea96c3068d5b3ea0c8662ad9b23f41dc56cb82b607d43048020ad9350fc92f56c79cc2086473c56c5819202f2b61c2dd07515b06321818aad7f068c108828ead7b00440f950e9843e3a9a742c5d1019e0532724c11d28d5391e31681c5007605b270cce19043e086c7424e4580d61fbc4114e199c8a08847244e139c2638640d08e469c27068c7094e6388a21e648744e4180624c7270ace411c2a069473156bb95725ae61ba8b26ad175a2c5ef56b7871e344a46cc61f11b15ad6029818ead67021cb58c69b03c95abeb3f96af072e0e345df56af8baa2f7c1c58d5e9c27069c70956ad8c92062ab52c059031159feb3f96a4ad570e5c6af56a98d321aeab53c383072a32eab52c5d52d4a33641c18b9aad4b17541ba837717555a8e029818cad43014c0c455c180a63946321818c9c9f57047464e3f9c9e5a8471f81a31ca15a860ce81951c8d393e7208e630332393ab4fd69f170e0e44617569f872e0e4c5ba569d882e13d2b4dc5d5066e0e9ab4cc5671b1d5a5e1c1837d06ee2eb23fcc7f910455a561c78c46ad270ddc5c35691872a0e245df568f8baa33245ce838f19cd5a36025966aad170e1c6af56898bee07dab43c1b32d0b014cb41c649031920fe41f8274849f093c04481e4ad0317541d3567f8baa0e041bf8373179d59f6025817eacf710943325679809e0302b3bc5d30baa1b820bdc81d25e605eab3ac69d03c959ce31b8664ace30cdc1d2566f809a095cb35566d8fc205f2b35c63b02f959a604686e2aadf157cab753bfa77e050ab33c6652ccb228c41756638c924afa167c08d00b20302166c2cf0a760b32b30c57d00f5597e01883e725820262b2ec02924a9596e02f805909594ae6310965925721aeaadec6370c3656f4b2cc02f24a9595e96c83ff007a0762b2ac43525b1594e02686392ca3090413a883d02f917a62f485ed0d75593e03588750fe15936043823703c9592e36487c4ac93101c25e8494ac8b15643e887d30c920bb40c84de3ac8a371c25e8de2ac8f427c15b91a69b87131c26084c91b85591625c84c31b99590e369840f095559062e1845309a20fdc23f563f8876) (q (ReplayFast.packedGroup 6 0x2b9607b80eb0ee20bf45728c1f06ce0494bd9836f07365bccadc97871a915ece9289331242647041a382b12a4218c48644c1f983e346aa48d49102755ec601b862707d221cc411836302c55ebe01f80faaf5b1e7c9c057ab8f5e4922b88c5450a8e0bd2a5cc5470a8a0bdcb8894b882770eb409d57a981fe2aeabd3c5f70c0e1d0abd2c60703ed5e8e38f87ad0bee5482716ce2d071e0e5458157a1809e01d2b79c7992de55e7e1ce9482af27052c1d694310d625e4cbcf579da39e0af485142f985e20be408282acaf3718040c641d183a25d440ec57938ee25e4c3a257978ee21d12bc9c14b2f250bae17582e90ab55e4e1d694310d625e5cbc981472f36484c1e7919d0d62417c230877105664704bce979f8e6a4942bced2e50c5e18a499c924909fe1bec92056f3ade652b2bcdc3ad292250c2bccc7212eb95e5e1d694310d625e561e591f4af270eb4373813b829604eaa98c5cf2a615e462b1856d1ba504ee09d94312a8203ac2d9978f8e6a5d5abc6c4b92c355e2e1ca85d8af13040cba293e52c155e1e0818aba983f040c3aa8c1eabbb1cd4aee543182765e1ca185725ae4a1ddaa87c0b32a1d5e1e2b480eb2e8a22acbbfd38928995dbe0f48348a86304ecbaa84612efe0d9c09294312ed2152c099976ea86350c409d56078d720d8c3d9543181d6581c3a89430af0b060c0eb57838c624c0abc0d4a51c095dfe07581470b762c84572c57115c949d693a838f072e334a93ad2751b0917663a885d895cb50b447b934d289904ee09d8ae52a815dce2b887550bb20e4c5d255ef870a2e92572cae502765d54bb995eeaefb1714ba6d2c52e995dee1c88d0caee704941b382c908c21dc4bb997690a965dbc2e290c72ef31d14bbbc73523f15dcea5f9607828e2da292ec81524b9201e36a8806abdf50040a38b2095cb04ec5729540abbf17142d65541828e2aca572c13b2a82051c5724ea98ba6102498c4ae59d520d9c1b595df073a1dac3eb962516422b9457d81dd07164502aefcb6911e22c82754cea916d21d442b88afb072e1762ae4c5c52b7f581c9614ea9873a303c5908afb06b20e2c8fe43f3a58a4ce41f98ea8aa83051c58754b98302008293ac38b1a1904ee09d85690b665502403c8cf2b7e169c22c867b2971118e1cd9274827704ecbaa8463100e57240a385690b661dc439a95ef1556577c26187512b7557be2d98461073a1dac3e987d70f2e1b5427b8aab0986176c9229059115254849c586310f6a0af485e55c9981e051c2b485b31556130c2ed88ab114a1cd43bb87511571201e2b485b308c22ec439a84c325d2176c5da88a9115614142e2938b114a50b43bb8bad0ea20d9c092976f177904ee0a397552b92118c09d85c5100d3c0e1c58e48900f15a4ba288ab114a22a49c585b308c21cd49dd87770eea1d343a886511e062c9c1b388069e071cd41ce87d70fa61b543cb80bd26de0d8c7818281079e5b5c7fd55c9aee6051c2e285052e8a22ac45288a9271615a42d984610e6a4eec3bb8b0306ce0494bb795c8aa8b4a049dd446388c65ddc3b89779258a4ce41ed83f31d5255129b2c75126c9551639585690b661dc43a195452bde577eaef8bceaef3051c3b887450e6a418c07a8ab0aeef051c5524463828e118abbac7350ee95abe07a87372ba5118e3b896af08c64b1499c83db07e63aa4ba288a927161cac2d987710e865514bba93bb164d5dd6bbb9744aa8b1d9c30786012a893aa61b3812507325d3a231d6af02771cd43b887452e8a04ecbbb977482775d14454938b114e16cc2e4839d0ed63aa491587d30fae1e5c36a87b1017a1ae48098ae302760a04231889b234211441228cfaaeeb5d14454866b2ee95dde45588a50ad2555abbad4dd16c55abebb9933907e64b142e285050e5616cc2b4946f11524e2c45393a70ee21d0ca90872127762c0c1b38461024a5dbc1a3836f2d5d5dce39a87710e8a431c8fc5771873a0f4247dc38d11f53c0e781870eaedf17541cd87a724ea5d842d686cf0daa117abb6cb271c920e2c580576b80c6496abb4c39b29b15d9e1cd83d0aeaf15a4a3788ab114a4e24a6554f5889253d42235755aeaa36dcba288ab114a22a49c585690b66567c6968735285a1ddc6ad8751181e36fa3bec7550eed118e9c5866b0b76158c399851108c61df2b7cc6b92df14a0e26183e32506176abaad7552eae2ffaaf7c7512bdd5d763188742aeaf1cd42b885bb28de148445488ab17f64e2c45293892eba50b4a658bcb01d65d5abaad755028e2d92bb2c5c511155d562b485bb28de22ac9c497552ec703aca2657618baa1e9c9508348aeab16ec2b4946f11524e2cbae9754aebf1cd4aab575d869e0d9c1b5975919061cd4badc6b90f655d662dd942caeab051c2dd856928de22a49c5942d2eaa2c8cbabc5c5100d5d562dd856928de22a433594dd16bd118e23187b0aea7051c588575180a60642ba7d5210e860a841a3574da5b2149aba5c4c316815d260ee8324ae8f5b543e157458b664f52ba1d44d2e834f949ea42f386be1cd4b9582f30ee95a9e1a894249a430dec1ba8d20ad2f5a5cb538bceae7f0d7c1da8c1d10c21634b9ed38b2b870d7c39a87b48a43570c29d8520ae771b0cac15739a6c20edab9bc007001202da9c7c57909aa4e3aa6ad4d509295cd6138826f051d5cce9b083baae4f) (ReplayFast.packedGroup 6 0x16b2c33c3ed0aea4c9c0378444b0cb51a43ba586387da510464a974eb0c316e49e2585f9022616ac2ec3550f3e5ce43da585b84d20edac2bc3f72c695d3eace974f2e59214e3aa810305a2214c9b6936730ad61663be88db11ca4ab49b69857a4c261562c2946eb0a74e1c68058518b6a56ee2b495bab09f0dfc1349422b09b03d4a52573f81fe4e1aa64c35f0e6a0ed443188a529925cfc2c28c1ca99314bca64584b84de5b62c24c4a10ab5611e1c193feb08b11943db58438b761edc2c48472b08313c438b406580ca523ac1fc27107751a5e2628696b07b1e6460854a38972528ac1dc5692b4d60e636a9832ad6f0e54b5b46978b6e0f8c32c8696ae570d7cb955837b05616b2c1acd090daa33f2c19c76b073e547234bc56d0d2d60c61d087d2ae1b102426c970caa3f0e0c3a89731076a14bca8f8862b05f4c9c22448958b760d8444a57ff8b764f12307d1b720aa0adc85a413b82760bcc3074c978fc21fda449c5792ffd1a5e28888930cd61a5c46e8c96a53b4a743bb582b8f4e5d841a4981f8d4e117ac00d35f02855fa694585acaf934ab49305733870652b2af8c35f0f650bcebe495f1303e0bcc3b8973306125cccbf485c12812052409280ff30620dfc13483b910c64e24b0580eb305a1ac41499168ae675fa4c15814908c21484b998af904de60041b48ad4b0570e7cbf485c12812052409280ff06fe09a41dc88632712582c075982b305b0da409c582b8d620a4c8c057e98b8250240a480ff2fd20dfc57e581381d604e2179d8132be203fc0a4982b05e62bcac09d81f2be21dc4c168309306a1704c058149305e60cc0559812b06b05249b48b10b0670524c18d36915d94f8e2b993e2b05f1704c05814926d22c2ac16d7c9181e607ac15c37f2fd160a629b940eb04f15e420484d50889607ec0f95f0a64f0f749935825a7161ecac0fd433029203fcc0f97e8b04709bc1ae83baaeb70d84bad58218a42341ac0fc37f160153a6440938b29d160062e081250f4e174428285ad0af21dac1cf98010fb25d841a486a308bd60761c88ce6b03707a411857a9824a6072af8d81b2be25f240a48125303a03ac39a8c0f160a1d54bd4581d8b8204e2c0dc57102922cdc2ec9725872e2bc2af8d7c92e4a15c41a78369085605242dd86b90e6a57c4607875516095c96be48369085605242b89724b03315ccc0bc13125855c9659b85bb0d721e643a887352e4960560558aeeaaf31d44b98538f89aa10242bc9579271d604e05e8ffab0231fd43f557b78ae21d441c197b6ae670d7cb99580fae7a2372b99d7332e555fe6ae1858d02790bce32c82f2af935fe40a485bb2e4e5f241bf8aeeb01b1cd4b03580b8daa136cc04d2990bcd601e9e187d0b00b1dac3e858038716339ac00c5c12fff13542f357f982925fe2bfec3e10e5658d2bfcd7f9162d5fee1f08472aff316ec08e942d11da4ab4a3597f787162bc29c0c0f527015fd63cc879f1abd4a86950888aafe7040cbf557f19162012c32657efafde09a41378c64afdf34241308cb098ab31546848271184d3156132826918a95f5e2cb97d6afdb09ac1dd57eb8b760d8435c97e5876a307460bc8610b1a305abdfc3832fc955f62d48138a6d30dec07f97e12afa0ed2307c60f26d155f63aa80ff2f7e0b0415a957d2c155efe3aa80ff268a5efcbd45369a6d203fcbf493bd86fe0dec661536981fe15c409d8d2b0eaa16ec39a877711b62374956884d271633841c882d115764ef41599368afcf0a0c11857e586fe3432307d7e50c1e03fcbf397e98b765cfabf3d43306fe303c68657e5afca183aa44d2ad274e5222bf2c57102765f942ec8c0f1b755f9609d8c0f2fc736ec1cb8ce0afc31d542b8885f10c62134452938905a24d1415d810eafbf136493d573b897602acb9d57dd8dc65ddcbedc1230b595f6613d822aafa701cc22557cbaf9635641c18d84af970dd41c78dba8c1f04ecbe5813b2fa517f62fe860f0e85418e8669063056e470abebc5ab02715f4ebe997d586fe0dd466957d3afa23562be5c5bb2f955f461c58ce0af9f004c0c08107256e0beabe6c06902255f2e39a97c91ab23924ac693baaa5317d4a9457c981fe5cfaba7cc8b2e9d5f1e2fd860d0e855f162fd86030d1d5f0e2fd86030d19430630183dd0c120f7c86057c1856646faa78c56329e15deebbd8d48af7f0acc98657bd809e02da738ce4d1c7a0adc73854ff808653fabddc3fd07f64b6401e862b03b15ee601f9302af6f1ddc46d92ad274e502ca3557b588821a52bd9c5f70bf21eb2bd8c0e305595e5e3bc92d92c695e4e0c4818b00ba192abc3c57327c6529cab15781886a4cfc1ff51e98dda47a2bbbc09303ed5d3e2069318ade7055c0ad822aac8f0ac48515491872e0e54661418782ba0a7c0c35429a3fa0acc8db541d856646b28f8d647209104ee39a814b0275196e2b194288277196cbc9813b0d6203ac2dd8771292247c43cf8799283a5bcc8638c0f2f015bcebcb91f8addb038c17a54918cb65e5c9bb9776a83b15c46bc8c3528525074aa551f1adda1ec462888f3114a552a60fc1250f4e0d22572d16923e21bcc8f3465b82965e4c07c850d02761ac42dd84610ee25244572830b0262307c092839924a21dc43ca97832e9e48e490990c90c52492432c865b2f61307e9289783119a484c8e082b12191))) (q (ReplayFast.packedGroup 6 0x55eeb938d1c98eb0494c164c6f8b8e58743b8830918ea31bcaa7c7712ef131be2b495c5288214342e388ab11665774434957b18de0494a744c6f92520eec1378c6e98eb1dc4184856918ea0d74aa78fa12b8a1cd410c9734ac3b34b4c5f8d29288224a469155fb81fe582aaeec8a7255a01faabdc56930e955c694087b6aa9f15a463a835d287f50fcae24d4d86ea61da63ccd4d18f257141b086b32e69504e2eb83f3029930aec4898848a630fcc2eb814d282630ac298972706be60ea298c5692b8a229c2da87550a62344ca98844f2a2d54b647e94a7076a54ae07594e9869e04e2615c4eb28261d5409280ff0b8e15a42da95c508c6229c45488ab116603ac956938b114a4e244348139069e0da4a7493871a521414a208c2aa9d303fc41383bb00c6097406b80a32ff130ae3b88309024a30ac21597211d061cd414487a70f664a8488c547981fe1d442b485b50e6a57eca3c54e78d12110a1f9c3f30ea2504aa18c4532af54ce628285d308a61344b21964096e3174c5b850c7910a4ab42c685892a5531b61fc85228caf47448fa820b2265125e10c87b288c715a4ba143f3828e175c1d683f30dce50c42318b510b8e15a42da95c5114e4ab49d38b010cae04941b3873530265d5a231c49707e6051c3b88c6d024a0d9c3d3839b2ed2118cad083490a8a1d9436782ab24ae0064ae481f3218e4b16140976698db15a4ae288a92716635cacf8b0292570e2c1c38aec892f0fcc0a38c0f0ed60e743eb87d30da21b5405e87972bba2bbc497892b163a16d439a93e101565d5c9b79013057a18c47e743f381fe0fcc24b81470ad216d4ae288a927162db43a887352bf64d6a1f9c497028e15a4ae288ab114a22a49c588a7274e16d41f9959f0e6a553c58a43f38ad2571445588a511524e2c33588a7274e16d43b8873529ba4eecbab954f28e62c9c0758b6307e62d12494c5690cb262b426488ab304a31b245dd2070f5e49023cdc5c70b52121a3b9c55500c1195ec458f03164d194e43788be899b5874a654497892e051c1d685d7099a1dcc3298147092e13343b985692b8a22ac9c488a511524e2c3358881114e21341b3839b2b420a5c39a93451612131ca7383e129ba532c32b947301d64ce458347738ee6567c58847738ad257144559389114a22a433588a7109a0d9c1cd95a1052e1cd49a294dd2996195ca3980eb28822c1a32bc0ff161a1d54168839115f113366078497828e0eb42eb8497099a194ea188b4c899b125c0a395e10ad2571445588a516361334581948b268a5164bc48b1f0e56196407592c51631133658d8929125a1cd41ce876b0d62131c2b495c5115a234c45588a511524e2c45392ad0b6a03fc1d685d72a9653a43d887b30b1a1e5c3ce96d50f3604f43ec86bd0dfa1c043298657048a085445d4497abc2051c59184970146605458e845324fa1dcc58c44978b8e03fc0a38497163a114c3b98b19099a620c58f9571296d1dce2e385692b8a22ac26487352a5a505a24bc5692b8a229c956813d0b1a162c45588a511524e2c44285b50982172cb2484970a6e2c643b9872b0e664d5458f58dd8bbe636e454938b31ad507e2e382350c66121a3b9d41f0ee563661c593ecb1af16d4a1658d588a61334a8d561f902e4ab444488a72c3e1252c5ac5a7090a138c2d585a7316a04e2c69c7d10fa61af41b79621028216142c585db29fa125ab20d6412fd14fd6308928b27e963462c285dab19f1dac1ce87d6b107171cc4158cd914e4f5ab10c817255a22244539620aafb55f424058cb853e03a2c5dc4c931753c7e78f90b9032e440ac64c4c11b19631e207855ab18b39fc9e158c38ca21bf2c60c0eb0a4d5c06b8087d2b17f16c407a87372ead62f626484c71b1562ee25e8da8b1730494b2858b782d24bbc07c8526b16b121c190c041064162ce0c08060b16309bc1db58ab899262aac57c811076d62b626485deb157229cb1e54a7883651342c29740907b09d441e8178913b148ca5393d8907f227441f58a9880e58f4453888529f1629e09d8c4aaa47548c43358a5807e05a2c51c10306f6050ac50c35d193961de1bd98769a430e0c6904edf9dbe1c0ac2cc19b2d19214e2b4837b2b4e616415a8852b13f05740ad8342b13b00fcbc1589b84ba0eeac4cc37f2799625e1bf8ccab12b0a0c11a5893880e12dc214543782060e44a1b4c2b8e6a1df461585d91a45624639a877c828b12fc20380ab0289623e6d280ab19bd62366cb839719b5622e3a883972e8d560e25c80ab2b0562263b5839f27865472c43c38727d96216a168d12a9d316d42b494310d62131c2ed94e9115105161c586c302894466b6f820d04324462c36c36330d94e062dc9380b1070fb4240534180b64d029f6c5b527d95d0e2da9742a677354c99d8da2b1034e8c19246978e661a5aa73c5bb29cd61fe47987b2b0fb16e439993c4b0f74b2435d583b8ad257144598869307561e62fd8020b07760ec1da987786fe32e2c22d845101d61d668c944130e23452c39c45309a61212c38c4c918d9609607595b6ae6b60944544115822a5cd4567586f8d721ac463a586d8d661ecac35c059016d206640c813eb017602c36a84db0b2a165c25585550fa1544625b9510b0ab229cc2a926c8cbf15a4ae2465b8b72196a2ecc65f0ee915b62b685d8aae7113cab958698a92) (q (ReplayFast.packedGroup 6 0x61a63cc87b6a6736154b7b81470ad604942e384630b6a571445388a9110a19ac9c594dd308e0d3c098986930e24ce46d284532a2d4ce69ee872b26b6291499c8dacb0d361a4c3a8db52ff2337ac3ac5b528824f74395935b0f6a339c6cb858901565922c23c56b308d61c651f8db3267236aac34cdc119ca5fe61cb97f8b0ab15ac2eb814d06ce611e09285c7307704e4c16c0eb2e8560a62858509055560961b098b0aa575caca95856b06f6529ac10cc0f0f4e542436885d50aee605439592a70f6a0d3cb2858158ebe51443c586870609133605584ccaff31e64b2589a7120a14bcbadd36d2b89269e4d3964aae5715acad349a7920a02ac4d356418f321f12a74c80327124ab445594e8892b53f424a561d881e12b2b03d6073176364ab03c4c93191570e26980d6a70b1acc9c25585872e1b04abdd6d50f8a2414abbd36d26ce53a69ea858528d549b63ad926ca8a7049463a813908560d3ca09c6b30f6d4f762bb93dca5cf15acba14d3780c6035a67cc06928fd32fe1cb964a98bb005c00e83dd016e12b2615c0ff028527065b789b9162526f62b595c4937316d42b59486936f174c22984d130d21d2a429c4b9305120fe9d985de904f5b5407f85690ea25224c2a479da3c6108c8f7475386fe0dd4666474f814a1b1ca4744978ad25714ac288aa88c7118c24b44cd86fe050a24bc4cd092e15a42da95c52bc222a445588b3271622949c48869107e03fc4138753193a27044de873528060d7cae1972b2c0e1d3c3ba4753993a33323a7c7530e9e1e7241fc4972826133441f89b710a6327460785692b8a22a49c587352c0e62fc62e8cc10b8a31d24dbc5692b8a22cc43488ab2712229c9568853181e26da41fc5692b8a229c9d39733137215a4ae288a7274e5ccc455938901fe209c64e883f304126e664e8cf8936f32fc07f837f104e050cc4c83b900c6028c0558d3b04ba34dc26f80d6907f15a4ae288b310d222ac45288a9271616d42e28c750e6a1ddc3ba87530e9e5d6c4dc89b706be570cb95879d87761ecc3ce81a70d6e20fa266c56907e6571445588a511524e2c45392ad0b6a4b9ca298c2b0ed6133472494e90b8a55eaa74d6d52c8251aa266c5b5099a0dbc1c587352af61f4c2e287970b5653a2a29d2e70ad20fcc24b95c511524e2c4559453181e2294abb8735268a62fc69455778b8a1cd4b038c750855514eacf8c0f1a494b9e2b483f3092e571445588a511524e2c45393a72aee5fe4092945325ce5d7cb0e580d8716344abfcccdd3116368aabbd8d728f2357aa29c369301a10aa298c39729591336a168cc8892f13342b484970f2e5714454938b28a5125e29884970ed655dc266577981fe2062abfc457012955de3e9836f2991514e2da95c2a7372bbc64ec37f29910d4e1a98c9ca70b13043804ddb8a0e55da64ec261076d14ce36a9430892f13341f985d7029a14cc6ed865f11562294a298497193a1cd4a394c9db17e382224bc0ff28a6229c9569385092e4e6c2728d68892f22ac9c495fb01d622cc43488a7274e22a4a2985c7024a31d409c834f0776327427284969bb715a4ae284cd01fe55fc29985c70ad2229c45588b3255a4e2443493852bf603aca209779024a31d409c834f076a0eec1bf8c9d30e2343a64ecddb04de3272bbccd87125235a2abfc4cd28a715a43a898468a6715a4ae28533116621a44559389114e4e9c45485d707e6053427584cd092e4e6e9d3973327365c9c6bf4497824a4e2c2e387712e664e6cafd80eb18ea04e43a28735195e0d3c24b8fc88a6714cc45585d707e6053427584cd0b8e55fca299389114a03fc41384252ee955fe45593892882528607595faa8a7229c2da877111564e24454938b255a5de407f88271f42018c18795c305121634a5080d68a67175c1f9814d09d613342e38fbb2afe5de42eb83f3029a13ac7dd88ab114e4e9c44284cd08c216d4b9997f9026241640169517089e114c241924107ee0fe4a29853305060da43898d770d7a5bfaa29d389114a4b7485e8621043e02843fb945310425962bfcc4eb06be481abc4c0eb18e955fe27587712afe0c3c8f55779916621a4455938911524e2c45393a72e6657ecb9380eb1ad231d464e98a10e6a125e24b83ba899b15a426695c4ae43191c36f44fd890e120c22984fcac8741fc864820d1ead57762da935a988f18bc2434c0d8f3604e22ecc34f2a311336454938b0b6a50b4aee85d707e6053429885c7099a17646068c0f125255ea606c5d707e6053429895dd099a176462388ab0ad23034ac2c0eb27122294ac24c47981e356a606c8a7110a171c2758c472c861af436a8c0d0b125bfc6078d54981b171c24285a902720d3c60656438ed61f641b793ed2daa590639a811729d353a49b74c478b4e545a2ecc8ab27122294454938b0b8e15a46af87350bb203fcb0e94cb024a044c4948775188e03ac09c8dbf084a0a2463a834f09d63eec8c98497085513361f988ab0a6215a4aee964127122294b218c0f099a3542b21d389114a365c266c73509995906abd8c0f2c3b22ac9c488a52b0a03d46da55dd915622942b4975ea96f114c257539ba73652da298d59f0a6155eec5f8d568a6314c4231c0eb08c5553e1848c6f86be4742298c3f30ee20c2429885c72c3a31bc63a957b2a9e171c63a850d0ad25714455972730e9) (ReplayFast.packedGroup 6 0x2acc33c10302855eb636a94152abd3256272959d28820fb464a80f730ce5cb2b1dc5b92f59531607a94c529b95356055837f028258eca6a4d378b0a34da1dec3bd0611643616a82a6b217413415b91acb213065c0d090e6a9eb53d427f55cbab962c82c83d907321240941599098b2130af41589042b20f42c482882b72365641678b842323fd640e20584488eff18a43bf874295fb2bf41388af0b2031bc437b924eb1ff2fe409d8de4b1fb023411856d1ada25e4aaedcb812bb62ddac28c73530a111de22884b90d6211dc9eb58fb91ee4db4ab7587982ae61e498158f9a30a43fc0ce819b032a488478c98c9216963dec7b91970dde464ac7bc6f30de248fac7ac721055163ce2e3845309a21212c78c04931df009403558ed8c2a18e421286f50cc963ae30c88b107ce21bc41458e9811a07dac73c7a70baa60dab23c6a503e946ae8d59647239d639643483b4b1c71cccbdb5565873a1dac2bb956484b705d412d4853a74e221436488530f8163862bd85c10bcd637e25584af082202dac68c74923521d0ab8fc227065a622c15680192e3d632601d816ea6ff1aec9bf88caa03f00b404b4f4d8346596279dc04d048205f2799cf3b203e3ccc01a8f4ca03f00b4018901ea037406c15d90a29e93085c7a455358c9654d2169c75b05a562ee35281f0af671c7cbd98748b16314142848748b1430de49e647d98ed61f62a02cc0f0ed607dc35287d08f93050c0a085390a76162c2c6849b280a1f22c47c7a70fa1622e0058009065a089c0fa860705596216012861508de61c621183e6b0ab0cdc3715847854e0aa4009860103214116822904b057e406a933c37124cd5f861af979187060ed2bbbc1012fc20ed2b7dc5692bb55a5e1c18534acff19fc33993e08a6b4e9c95685349aef35dc1c783751b5935de6aa83831aed58860a181410a5e634224cc8172c4222242958498ac9b0dfc66b55cf802a006c05b53378e7e15dc99b4d219a425a5aa97c55f2b9d541e3b395068ac315a4bc845138ac2144a98fd67f2c991a9e3539776855f0b9c19b931f055e07da088c56f022152c62e994b0a99715c4a6553b98b6a4ee22e6c5cd2a5d3ba60a98ee8868b00ac1a255e58b765bea993c3ed2b3a51042ba8c9501d603dc99395e5021955162da95452b8960ee3908748b03b16d42b588ab271222a49c587b10f6e0b04a2656e9823a4e9c95687a12dd160061c186bf2a5949b6081926cae0b0d7c74456d981562bfa4dbc6d5136d33161bd837f1989592697898cca78f0e0c9e345358282050c2c68534ab87138c24255a3824a0da4a8c4cc786f60dfc663558bad1e6074698552b8156634aa4dc0f52935172e453961f110a172aa8bd70524ad4e1628580fa9b5330741da8d378b1a562c4304c63820602acc0083b487f316d42e3812507f2118c2b593d5115222cc335886929ba61540a38d371b524e14ba1951701d60dfc63a8d033046318aa29c2a12a054e161fc84630b8e16d49ea88a90cd65374c2a81471a6e36a4a95875f115a234c45593892716229c44292ad0ad603fc6d8982102620da4a29842b0b1a1624b6a813d06de044c051951d00c61af4ae18d8f2b4649f412e93851b49570e26496ff2db2369412e95c2aa5704946d9952b181e35026d4c5b527aa22a433594dd11564e249c588a7255a15ac07f87a7024a171c2758da90ebe542436a8c0f29b20dbcb6a8143014659243da835f311d5926395811300c6035c1448707060a1e326d4cdb32a2e0dfc6824d37b0aa051c2da93d5116621a4455938911524e2c4538885255a15ac07f83f90f4e175409285c708c614142d6844f08a65924c23834f02620da4a20983b0ebe4f748d4872b08f61ed43d9858d2daa04f41b780a32a3a1af46d483bb0226097469b4da988561acc6d496ff1b2560ee2da93d5116621a40928c0f061247d4c1d952b077631dc1378d4ab07710ac3598dbcb0430494b5fc56b30755926c2a81470b6a4f54454938b0b8e04941fc87a70baa376c2319847026259243af982129b20dbcb6a56498b8e1e9c09285b527aa22a42ea94410a0a16b433594dd114e2214b24952b2a2e0dfc6078cc4ac93113c3d385d51bb63654c38964901563392aeac6870f2554b695693a70f8a1f1c2c696e49c2318c43a445d98706217c43388fd274e4db4aea853487f317642eb83ad07f20532700c79906be304a63cc3010f210fe62318e010b8e0494a8b83832a5615ac07f835f2b8a5d0c9c388ab116603ac9c4886918ea044c1dd80631c220fe4704826f195d0fe612e95c511524e2c45392ad0b6a0e0c28291a927ba0fe4395852918f21ed42c68797027a028c06b847b0b5a3a0c7198e4d0f0a0c04b5f8ea09c2338441378cb69c03118c70055178ad603fca964e0189d615ac07f85b506be5714ba19387114e22a445588b301d64ab4442938b271221a408983bb076a018c12e837f0706035c051813d0b1616343da872b2a2e114c683944127ba3774b248e00a8270d8ca094f4984323d22c41c7610f2561d607197aeb05b540c0ec53e58c5a496299cd3e50219176699c856b2b8a229c45493a70cd65374c2a81470bb236c46da934f19bd17660a3856b2b8a22a49c585b508c660b409285c718ea176421598751b8236fc9ee98778e5661b2c3ac5c70f324d6ca29872b27ba36f20c3c2a1030d))))) (q (q (q (ReplayFast.packedGroup 6 0x666e0a5842aaab7040caad82d2abab15ecaea5999a896025accbc57725852cbe25d86b10f3261a435f8b2f11d9665660587c4aa6b584c29452ffa5fe54d2cc9cadf09862b72265c4cb069906e60dc95c0a837040ca0d466d8ec219b43c95991820223aacc7c8491009663615682f4b0e300acc38598b802e007c084971c858b1cec07a82c529b966263af857d2cfe1e4acc3c391321d66162728484aacf1d7c84b95670fa5437686e8fe50496446acc1c5d52d5a5e4c2d19508b3030b74b564039807203eacbfc04107f94dd69ba8512a8370a6408e8359283562de26b951aa4e3018c9385665a5ee62da6a2c0f51a89217619382a8900318dc33288bd25e60934458463b8c72067c3329665255d1236375863b091a02c4366885d1001599e0cf9666b2fb004c15656678c72108c015861f31d622c435a9666b2f707e40b45323806a4c8acbcc1f9250d05fe0258639033e05facbbc1f932eb00ec0b4597383f2588acb8c05100e94fce0da93f2b2df0724cb6c785061d655e31c9956a11300ec84452598c0e1d2228dd2590a521d24c68851b2c2565ae1988727055965a6cb48df108c62fdacb4c14916a1659e2bb93d8b2cb15949c059238ac61ccc933929b0ef9519e0809466b0df0e0ca9655818af21354ac0951aaea715f43b183012a9154f6a9e81629a8b3514289561580865852ba1c11d06aa2062a23c5893245352e3af94469a8b223444295109a7f1d7ca6c4d3b8f161e3ca8183049a5b0e5c0a04d1daba21a425dcd5172a31106e07a841a96232c445dc81491a892ee6ba98d2d0ad65714454938b0cd6659468e835f29ba34fc2e28bb92e86118c1fc80eb1a9634ec63a857730de4b0c39587b28d431a8422f596597725d4cb938d2cb2c714bcae253a3a7465d22cb0c11d27d9657e2fa863d0e921e2acaed20b115151d62be9474b2b705740ac82f0b0e31864c385959a5e620c495785ed11893c7ecac9069033e3c7acacc15f034a3c7acabc17d2cca198ac8fc6c1323e6262caac4630275654ec8c870cb2a3485489d824d21f1653e1aa955486a70dcc1a95463a8c651baa78c73729e1532e39a94cab29b1a6c043809f25b60792ca5c5090559652637687b284db09a457f4115822a10ac561826d1665651e39d8de8b28b2aa409d8b2ab2671cd4c9959438e6a1cec5fe4d4d9a9a65045d68373173165061b88379173564fe8bf91830dd24602c9ed2c1013d64ee211965eb27311bcb2f5071841a41c2955d2ab326f1cdc40859358e6a1cec6d959338e7629fa703c7350e76381ac98ccc9173a0e1c65d57218ab61a7cb9053478d3e127422f4c65a68e3192950c125067a4a82bd5c56f2b8d4d1e0a48ad4a41719aca6e5205981e62ecb1287d08d2b18fcae89293080215dc34a52018d221a3c3b193468aff48142bf92010dd2480a902d20524161bd4907579d8e0e6462822d7ab2499234682288d12f3964be15f9090856b0ad48d551a3a1360ae48d1592d837e4b52bb7c021024e5dbac95c70532315d6e01386170846143c1f486530ccd4cbe014967d265e4952abac125066a4a82a32c2292c4540fe01c81c716c70314bd04b61a07e5e4a5aec621043e5962597c885274e503c29b87c0961b0bfc3b182f495631ae43588caa90232c345b08811165e2ac423194649693131c9eb4b0d96922c34c958b5d10222cbc57c937116c626e45584b5faeb623da5a4cab1325a22ac9c480ff32562d743b18811165e0bfc2b58af926e22d8c3cc981d2aea0fe45a486b102262d7c9d58acaaaeb20445978af9073264ac5ae836707f22d24358957516bd64b6c9589bd16b964ae408814b165d63660da8e50ac37220c3dc5281a502586ab75c7a1023a0e3cb754b1f823a636257ccab115f22c7c08e838b10222cbc9f6946486470a64191945a9d1f3a3cbc990feae931e7c1ad9748a99f1e64a675929aa460edac93c5b5324950fe2b5943eb24b15ac9da946eb24714dc24d4b5386aa0dcc1da48119022235e1d6814c90232044b938ab090232ac44088b630706235ca648b6091af17044088b630f322ac41c18af911ae241c4348b5331322d7a5a9c5c1115e136c5a9992181fe269a46bd3c12c962d7c5a984db115d204658f88d716c22ac440894c891af1e9c558857b0ebe5364c478c0f06de1af457c8b0d0206235c5af88d50daa2d245a980ab08a2535c25a98e091af2ac42bd826931c212d4c4c885f10d24ab4c878b5311ae58bc38086b11691647ea96885e991b323430854b7899e52dac8ec05f0319646e1bc83b126be643ac8cd39d0f465422c8bc5b50ad6548c933555584d20dcc1db546582962d72408c37f15f1176642f85d910224e9ca05c52d281520fe2b5883f0769038607080faa67f0e0ca969464a61716f499f9786a513627c3d3876b06924bac09351b187aa5552857d30b1189425e3af87d6967b190c95f4acb959601a459e50938c561002127c69b049d413e233842107cd410621983fa831f151c171818ea07f0b8c9445023810e079e34d81e6831f4c440c7805d0ab5407625984f8a03340648d8903f057e0ac48205019a032407485782bb2125407615982c1212d406680c901d056a408a81fd1b1207e0ae482751b185860af415b91b0b22b00440048074b2271bb4b5459118dd65aa221ec789087a1a5241cc82f107205f400181e4b21f) (q (ReplayFast.packedGroup 6 0x49c43de86e4a4e329ac3af87a72a56272a20dd3e7149a251435e841b07b617148d480eb2952229c4558885271253e4295944c88371b9c9388885114e5e34ab78567083549c635e93e72a22560c4e4518393f627dc7ecc5672a2222147ec4f27adea3c9c47d513f8ebe623a884c7c9139543f63648968a1cb398c4c64ff39922186430a84729e4f07744a2893f125e16cc25c8f2726e2257c9eb88a70f32214c49047c981561b241cb84990f913c9e4a284b908a224d448994a9114e4ab44428921015653ec2664e638b66398a696c0ab1a5923ee47d89889da70f6c1ef84e9090316fc2404a1b8726665247dc8fb12b2077450d814907f22a3a52fc7a70baa0f7c28381252a8d23ee534894512b20524547856b028e5e345218989114e03fc95684cd13b513b636483932009077627681dd131213b40ee8a5f151e04749f6838b13b515863a885690f4223ea276c4ed02963b4c2b0813b2dea2982769c4630ac130863998a8295f31ccc53e4a5f829613b24b1c4b912265bdc4bc45618ac225142b8891302925bdc4c0918312f11586276814b128a26044c284c10ad26372276c96309da30842b090fd03ba297c4c084ef1225297e1ed83dd0276297c2bc84ef127e1384938844494bf252c4b28a6092c7308487e856108c60d543cf83db26de1cac3998ed312f913b64a290fd0ac23084276896306220f6c3cf835526de1cac3998ed315f1258e1ed96f72b2a118c4bc85692f1a297c4598869114e4ab403f83b912c609944b444ed984215842768f272dee280a793c561129613b60a484ec9da715d4b0644ed87b6003c1ee80170af23fcc27691089843077487e8c21151e15848728a7f24be229c956807f131130860ee814912b1280e4c0813b14c1158689f81dd184243f44a2928329aa15845478a7f098263ea2b0c60d0bf644fc0ee90fd18424a0c3a097c30ac23b4c7938a7a8ac325140ee90fd184244fc94194d5098215841aa85b50bb622a4459938b10d24f143998a02a9ab294c54a8a8714fa12f4ab7873330c222a2941c1dd128a4a0c5298a95150e12f43cf85b52c7a5cf4454528383ba25149418a8f14b61304b1e88a92716579453485c32c6d4a0e0ee879f06aa5f0c39a97c7249a4dbc769513fa27e43f28add0c91f8a08148a84c21a1fa308489fc1492e4e244a610d0fd227e29440ee8c2114b544fe89f915b128a16cc22884bd21fa07749418989023a53544ed52838ace460ec6d978ca2b7251489f81dd22b65bd449f5179a27645ec1009212a2b712f42da963d11524e2cb7b942d14d144fe89f99cb14c1454e2758482a27f0774547813b1301442603a8444a1fb24d487e8149146d43f60ee897508c6290a872c5752ddd412e3998a32a07b558c3bc9634828b04740a2501b8ae65bba7f9c3db07ba15e427694e69fdb15f4181954894e3157c9414a4f8e5626d220dca7d27ce293a0eeca7103ba67447f6894b12be15ac2ea875f1fe60bfc4938913331604741c38577083620427f9c1dd1fda257cce889451226252c2b58ff312a213042ef88a7255a3c0c4904ff38ebe15ac9d5892112763c0c0558407097a587a7f6c14714e13f86825903d0572406a538d9d114e2251451b89351fc2288c25e85b5138e23a44ba4fe194e2674451b856b128a4f9c51d84c10b6a176c454938b12ca66a4514496587b60f7c2e3910883bb29c40ee896512e93f66453978c92cb29c40ee99d1062e28da0eec1dd12d20774ce889d5062f0e3ccb041ddb3a61ef430186090dca0c4400e81f7128a1b241c68017018243f40ee90051fc20f041e38fff1fda0c5c11b8ff305ce3f620eec609062200740fb80ab22a60774125823b12ca09fc8c190e507820b9c8bc831722b543f6304801d03ee180c00b81910756401487e824b227d674e48999d112960e34cb0592fa35664bc8d152ed825e4bb2ce8ca710296673e0a48934b39b4b6cb5859cbadee252a539c37714e567262769592aaab15ec46a53e789e2564a9dac355276a5712539c7a10d7e1f12538d72714e226040a4891294e31e7c1ed85b50ad65714454938b278a1cac4da99c512f9297e1b9896894571e7cce24a03aaaa27324bdd3e72b8925164bd89451456297c5398a712e4e280cce3c7a72e3b17442e081251bb529b63b1971c94bf297c5368799128a28acce2c56506be4e0252fc79914e2251451583db0b7a58d4395835f338a1ed42dd963714bd67164a28a2b338e23e2538d9c514e625145158a710ad6571445999c790d25f844bd59c592f603fcce28a030f4e17540928ddb0b8a4e1c53659c592f62514b938a2ab387303ccc55861a7166182851c7991829412e81e904b056e428ab8ec5d10af65c72ce0c603002e6702c64c1c53191106607a810108316706142818cb37f0e4cafc4945828e2512cdec5a30b3a156a216c567085966ee7a38f67040e3e72cdccd0d06e63612cdbc3751b0d4c8e11492f6891b1a6424646178c2e108c99159b58af61e2acd9c631307566c61119088b35f0704bc159ad8d36378ac7dc5b531f655a2cd5c0eb2b8d66a61ac95e6b34f00c404f59a5af061e2acd1d36d295166562b595f8a8b743e4b569214a4cb09a4cca4389a8b6240442883890eb64992481c90311125442cd0c14915d557563b183012ba9667e3b1868706021e4a932c10124c966763b382a105e9) (ReplayFast.packedGroup 6 0x118c6324c1b8b72306a4d3c037134d421e2b9930aa09f1dac9024fd78c3e413a7a6c37b32813d261098f48992b08447a6496592ca3252538c5b314e13f4e2858fd69dd300747e94627841a3ba21f5c62707d50cbe100832e90bb1d7ccda477f85aa217238ec71d0efd31761ef8c5ca0db4304052506ba0da0292834c03b335d024e049981ea04b170c99b500da1c20292802d6e101493fce2ca982a9fd71a8cbee41cd8b2e62d2022c1cd0089306e2b18c1a9fcf15aca534fdf82525d827ebc54d2e1d3f4e00d95509dd31a6c7744c5d98ba0292793c5b92ad13c6e2b398ac9cc715aca264c6d87065ada1f5c03707d52a661c593a294db04742da8355315d29363d4950693df171c2e28402934f189caf981629343188492a432f84760224b58409b813657645ae409b805e11ac04d40e7865e039c95b4997856e0aec86649718b8631b24b6d53b2341258e4b1896d210e067485c496d833206548c74963a206437c0d19068928b427c10c8f46924f1bac8fb491b9e22065c852490d8bee4962485d62b204923ee39a99468f93417c3e3c2b723811d3e310965c8d8f090c12090108d8b1b1488682471fad1b161218241201913ee871919904ae3faa279c4170829106e1c094ce828302ac1bf814087e71e640eec397134d064691f92410dd2490a052c1dd032202940a5814707e6252a0eec4f303ba673c51b41dd89e607740c880a5083604ec5308a5f28662a4a20dc4f30322029409d814903220774b8e87a7014a1dc480d841b0322029448d993712be0d84a8f441b86d20494007801f0e6a03eca8c97b714d507760ee84f30836283a279c0a508c60642247d253091e48ea276c7550202226224cc3db07ba110c063844889231b241c087c6891f143c83041918322251405281dd12e212444c085b50ad2258c2ed88ab114a13b44bc88a7110a1264092877107be141cb7785c50a8215d42d689770f4e123ca8844ed8ad2297cbaf898c893352744be4491928a06444c08985098202942b481dd12e20f6c007801f003a005c2da85db114e22ac9d388a5298e26342ea8c0f12da1d54a459459268a4ff44be86510e5625dc248935509f51246007801f07ba007400b896d02121d5498c93fd12ed06460528771203602940ee8971128a25f439985632e3a1e5c3d3898d21fa419a052c0a502920644489447786be3c5a0c8c0a5029211dc0c8893488ef052c0524191814a07740c8841b829224ba0c8c41b11f602940c8894509221b9c23b814912bd12461ed800f002e303c54c9555339257545358a5d134201ec25b806912be13cc56d96db1e35106e1c180a511f6064453680fd128a106c3cc89a71241106e0a480a4832302940c8841a88ef23ec30486030ebe1b7cc47441b8292249a0c8c0a503220f960a489208323005c3018191003a03041bd83ad11f602942bd85d1128a182405583e5074207dc7e98fdf049a4014372875f33150f964a280ab06f60eb405299c7002e180c0c8801d018202944a286090dca0ea427690051fa641ac121824d02ea5c7454c8fe71fbe268413e9276814b029447d81dd128a283c1f28a9308360e7c4ea898113de040c0559371146e1e9c3af8a5f14c21144266881711125cec54394d7096a12dcac98a50883702940ee8a0f11f60f9469f8a9287cb02941f28a37028e252a1f2c0a5130223ec4a2838307b60d7c1f28a7b0b8a46a407580ff2fc25cc4431852d2efd0f963cc85b90e764ebc47693a72c9627521e9c56b31424eccb0c40a9897216cc29685370bb653f4a0740a5adea23ec1f2841b014a272c4a28a63098207744fd86c30f92584453580ab0ebe60cca8e89e506de02a2052c8fb2dea0f9420d81dd128a16cc25c86c5014a4f5c45388852e76270a052c8fb2dea0f94362849108364dc43af89452c2260cca8e836f014902a624c990e814b1ac425c85b308a20f4c9eb8477114e22a445992ad110a2204434973b08e6271c48689bb00626094c5192610152029408c99988d8b12444a284b90b66106c0ee8a1326e228ec9eb88a7255a58444ec98330156628c5884491928a12e420d849115321f244ec4491928a12e42d9841b09224f5c45388852e76277a248ce631289106e4c28979128a12444c6841b0d8625a2248ce631309106e20d894512f217543af84b9315225dc2be998a883718243018985128a25e40ee89710dbe60cc87243e59e4e5bd447d81dd128a4f9c526841b22120f944b8913f091f43f44c643e5928a077447d96f51e4e4f9c526841b2212051c8c1913f27ce1b9c1e9856b01fe49c44858193132e1f2436386c507065b542ef957729d2229c45488ab120a5a5c9e3888110ee5d1c0548491091e161408c8757139224344e581131fe6019c21383e50e9d265e535978d114e4ab426689de921703fc4858a6b14ba26842d9806924b5242e07f856b07a61f2436386c507065b542ef957729d2229c45488ab120a5a5c9e3888110ee5d1c05480a50922123c2c281190eae4a0c4cc899712163fcc0898067291e0f942135283822601a44e45271948e1f244e35183a7ce27ec4fb85672f1a229c44296fd0156270a884d3e723064a0c9e285673152442493853c5a7ce44fc52e87c913914a0e9f3928288374f9c52681dd128a1af48c1841b250725e4c54897688374f9c20d8a4b0ace29344a286090c06))) (q (ReplayFast.packedGroup 6 0x1f342548c5d011e390cb9b85d315b61704c7080fb0bce4a7c29f85792f7a61ac2d6812d024a12141d083fd0a8e0754a5c874723de478c87991f9209a18e439a975b1e21151ec8681bb320d0ce606483c7074e0ea42f0814d15b617042f385470a8a0494721973701f60ce494f986b05ee0c9c09c4339ae6e0ce419582f7214261aa233c4671f6e48c4235923888cf119c92084691f89119e233846f1f7519becb48df28bc30f1c064814d078e0324c7083a715b60ea416a8e432e6e1784149829506d206ec07d8745203117861e380c90b82179c29f98e115b6023cb6283a7024a0ea416a8e432e6e174c07d8745061e06ec38684a90b5a0cac80c456d8cd6100ea6e8810860f3e647398f9c811f5b142f0870b289e03241e385e10e16277c06496c5078e178438587070ada19bc354828d2e6e023c328836f0cf6100c183836907420e9cc0285a7316e1b5a183c0c92d8a0f1c2f0870b0e0e15b433786a92e6e05bc72180fb2032234416a83068cf70f1c385865106de19ec31586d784ba4aac36b8fb510220f8c5f58bd106be61927dad95510221b5c1f18b428daf48dc917846b1f6919be7e987448adb2b6c0a6408f8dae0324b6283c70bc21c2c383856d0d0a19bc33d8745011d15b606483c72d8a178438587070d520a34b9b816f0dae390c1b4856d227e0e7cc478745060e5c2c15ac2b5234646aa2b6c6d701920f1cb6285e10e161c1c354828d06d20dbc2b646d781925b141e385e1074e602c0a6456d9fa61b5c6d18da10ada362a7e9c5e10e160f1c06489de8daf1d1447d835f242d1aa662e86870ce219f43a2808f07420e9cc0285a72e46006cc6f408f98ba023c05b98df002a116436b408f80360234047928b0d521b5ebd68611149a0ea22f0c0c9078e0a4c2f083690dad39ce2338f969c87004c00c80b68daf0f1c06483a1074e053436b853f0b26403236bc0c92d8a0f1c14a81c90bc21b5c0a683a7074206fc2e9812d026204d42d687cd0f4a1e8c94c87cb2b02179c05b84a300360074175950324d23f8236bc3c7074e0e84b6285a7095260122f0c3c701920a540df81c90526223cb6291030bc20e84119812b0266174c04681f70d4e1a947e985ac8bc3440c09581330bc20f1c064829503920a4c44796c50ba61b5c1d48e7302b6023419e833703d602dc6ed805705ee44344dd46d7878e032414a81bf052608cc064808d016e0f1cb629103026604ac36b8e430b421f2c0a6510d837e072431482b5856a64ba3e5c05700b64a643e54e438ba61e9c2d6854b311d1b5e881812b026617841e380c9052a06fc0e482932d8a174ca1084a90c7a317488691830f9a1b5c2d698b927ea18a4119808d30aa64bc1588e42a3074d4c119510d81920f1c14a81bf052659a41195103a20644262d285930271440e1e380c9029a0f1c064829503920a4c44797372d8a170485080b700ae440c2a2857b0af244241d083a705ee4a64c2a91aea21303242e083c718ea0a4a881c0c92e6e170485080b700ae016c1e382932d8a174c2ad8c7513b51f2e3e5849f0bcd4286008801b003a4b32806c5a3300a50842f34e73878e032414a81bf04660a4a4efd8e1029927660438fac8bc30f1c06482930bc24a9414a49c9874260141d345e193920f1c0648295037e07240c9829303f25b142f089df13b21a9c254833723963e4c739846b238d39ce3108b5d104a1f948e399112141276604698df1ce627624efc5e10192023405b805700b60f1cb6285d3093e05342f28e890676156c4edd26f07411786064808d078e5b142ca85e131be178c0a645e18b26032404680b700ae016c1e396c50ba618f49a987cf0ab617840a649d98ba612a44eac33b2cd1272e0bc92e303c5272606483c7052a06fc85849c78ec61d7c1d4433b867a0cea246c04d04ae020c24649bb8ece4caa4b4c2e7308d2486b8b8f808dfb0e0cc8f43e58dfa02941f284df12410f964e586fd201a277c1f289d51376271c05283dd07be12ac35e84ad0146270c4ed9593139258f4453969712d1270e2da89c293771bf480689df014a0f741ef84ab0d7a0f944ea89cb0b6a26ec4ed89c38ad24ea4a6049bb8dfa40344ef879907ca27544e580a507be0f7462e8969051612ac35e9593139258f445393a727de1f144dd836f071e0bfc4e1836707a1272e62e86fd07ca27544ec89db2b26272426196f7139527661f289d50dfa40344ef85b5014a0f7c1ee84ab0d7a4d74a6049cd89b6638237ec0a50dfa27344e584cf07b60f7c24049cd8dfa029488189c913b2273456d84dd1241440e05283db07be007493c982701865ef24ecc9d90d620f6ca994f21802e007405b906c8dfb276405283df0c120f7430189d51242440c4e386fd0dba41b44ef84ab014613644b489c92d2e62aa37ec969124202941ed86fd27a6272a37ec9d913aa248488189c722122724264963d115a234c454938b114e4ab405283df07ba579435889c31e42443425986bd0dfa460c21180d11e59460e35883db2471443605280a3094a628cc1989ba9e4302941ed83df07ba12b4255922d0d7a030c37e84231e4144262da80a507b60f7c9b580a301fe4f5445392ad27a604f44e5858d0d626072881c147124143f649a895104d22482872c42307d1438638495e88bb30e0c2ec418f8ab2063a86fcd4d3261430601598eaa173) (q (ReplayFast.packedGroup 6 0x26f27a8d2092d5242ac1108f50ad53087410f8fa8a4133ef485f821b241157de049833aa73f1e643ad8103072a4e7c47f8901271621443d895f70f6d54f6a9e83eaad3f09948bd5675898658f28d2cf1721620694906516d9f5a484c106913a9e1f0834787515788d60c1a823d047213a0adc8d25035a06a45b415d9156a8c715aca315075a0ea44c4cdd8205213d376e05285d31bb558de8d090cd03423cba8aed63723594256161915c9e8b3d148408219212958de85282b923f158ae7e182bb1f1d587e0ff820d22b20aec8cd55eb809618e4af556118a8615143275139a272091c7ee4f6987be3da2b00d60121fe08e486c5601846e08fc8a044ab87ba0f7c25580a4abd30f741ef80a509be57a2af9c6a30dc957a625595dfa97a55742565535ab2205b2970c0092f0544de389863d0e2d3da61ee92e101493d0e7a19275174a0e34601467b8cf607f67b4913703fe07f289bcf69226e08547b94f69842e08641008f68a21b443480b50d584824352970c4df09590bc60f781f1002200642ff8607031a0ab41785091a2ae424410991a69e8749d45e442ef85de3d0a891d02d04323cd27bad1231eea08648a74f3d9e7a07fc10690369e7b3cdc1008f3ca11707c40f785f725c1178e9d8988b25b917862f185e0a0e354d44c84f43a1163d0c10f90709e873d0c1038f62a21b405410090209cc3021c8868b5c9c475b1c7308e22ab9b642c8524e619cc2084c73c5083a10640d415b9156ab2b4674ac9c21f1f150ce67ab8339211d397e10c8e5eab070f2cab45581928a420aab8c219213d55a68fc9551a09a0b0c85253b18bee17e49d881f4aa9303d4a5754f7823a6204a7b554785520a9c303801903e954ee1039036a02b40bc8168213202954ce12e9629042608447e2552b879a467205dc04f322a02eaa92c0eb320d2b3e56786b1158d309e6138b81072e316217cc2f92905547e3af87d2a35f5a7c8d78c22aa3b169c3e684b2a84f170ca924c7b898e31eaa03c7a70699422e177908b224208147c351678b721e643a88733284e501a605cc0b295944f67c89099040a44a2094c1f32aba07c409485ac875f47248b383af23a9026e10f809aa1bf353486f913d070a0e445df513db01a2eba83cd13d2a3a41e41068f4aaa3b087c1038f6aa27b3ebc8598205227941d6cdd820d043e41d2a83d16d21060ae48ab54fd8e421dfaa7dc54b0d3e3062a75c2870e2d52ee2b78877271252eaa74c04f094a031ca6754e78dd25aa2a6ac61f00620f9aa67c08d0175531ea63838107062e7aa63ccf306fe2fb2a60c7eb0fea0262a5cc61b034a495234ec69d049a0792a55c0252fe1529e31592930ab61a34a4ec57708011ca60ad98550e51522e2e18b70a8b315dc2ad540f8f3232229fec62d037e1a4205bc057016d4fd62be8444a7df06bcb3153c78aca573217cc7a30f4e1dac17c98cf0c920634009810733194f168fe913b049243e29d1d1fd274646ca9e1c6f523e94ea63d187a5278658029d1c31922754e061c28ba8a503131c94095e6a4b3627492c535d8d6236da99bc64b05f54c662bb9318a6670f74052900505da1b54259532b8ade4e0298cd29f0e7e1e2a985d5710bb54b8e08e9886a54b03ac55d529f8c5618a44c85299a35a0f2c8d952838aea56fa93cd7390f6d49de3af857b2e0e18a43c95271985a0a6461a526f979a0dcc5d452618ae656fa92dd50d21f14966977863131a148be01f816ea1ef092c12890f6a45b142cca55205adca52aa8d7cc29072a2dca820c62b208146ae376869908de1aea8d1c5a10a0a164ca7f92d7086612128ccc04d02a24bcc3ed85ef1e75460e0d59980a2ef089c1949624a2331ebc755510da6665ac2881c6150d7543060d696a28bdb17b46f145f18be20792850c23d2ce9406628485051c21403643a87fb01413f4e07a88109f6b030cbd04fab838605ba7ccd89d02713d0630d81990c7219923e5c0410f9539ce06a84fe9c87090cc2c4df3884643024efc5e90cc523460d995c08f9716842828593090a0ff23a3c5c3090907f60fe8faa8cf719ec3a38f6304163df23a3c221041a446a33dcf87224208248bb45e3a2325b7c0ff91308bc344648b442ef85de084419cc21903fe41ea177c2ef1ea607ec7b942ef8402084c7a042ab8aca53aa047c5f50bee1b72045c0c91c865b142e983c70672508424f808f07520e843d3988f0a961d94177808b016e16b4046813505550bbe1e380c9029a0f1c04783a901920ce4a1083a1311e152cb6285e3024a1f2a047c08f2d8a174c19c849f05de178c1e380c92842272426d8293024a19ea26ac5052bbd0bbe1e380c90299023eb62833901920f1c04785e10529075688a924d033e3cba047c1d502ae023c064833928425b1425194e105da0f1c26a83a705de4f8226ac1d502ae023c064833928425b1425194e105da0f1c94582ef82ce178414942ed802e007405b41d5ad8a0ce4251808f09aa1d1c17081d505da0bbccde474781920ce41e385e50299135619c80c92e6e0f1cb62804f029a135403b46d7b11e0e8233dc5ad0a0a19ea170c2df05c266f2354d697114d19ee63a80c91c865cdc07d45e189b60532254d9551b390ce61e396c501920ce4254814d0b8260222a3c4c316cd12a61e380c909520532155c2ab069512a61e380c92d8a0ce436a82950326) (ReplayFast.packedGroup 6 0x56360a599cea6bb34e41c394368ea756349ae875302922f245ff95e711f221a4ca78ba4ab1b4d743a981492b1a67b4b938d80ab1b35b408e837501fe66a440c407fabca563403f535d8ea605249ae92128ea767bc3a98ab52e862a9c1b98aa2ae872ab41da88612716579455347538ea64e645914753b3da2d343a98b1b01fe5d0c1348af4b3df2caccf68b32a5534aa427c9206b3db1ac490959eb86ee2a9ab5cc3832d7167a65548b3733cf0e3c58b59e58b7661a2cf1c07d30ae3c5acedc6b117a566decf299e3336e36fa6b8d9db1b460dd46b859e597b6301c1bb8bcab3c70e0c1c78d5ab3b70e0c1c78d52abcf579c5f859cfa426051cce753098d4e4c22ce7cb4b0d622d929aed35d1b3954ee37b8cb18c2a655a64fd9db19621ac464f510d874e673a80ac6a50f5907ee886901503f654eacf0d5e72dd223b2cefc1f90525426e7c9909b043e472aceec1f918860584c5290b0b3b71acc35c8decb3b31e64cb259d7833641baceac6bf19f955c61089570a4d70e5c69686c924d53d4e7a982b91f1d674e35986b91b3d50de8e883c523f92e3e3ad8b8f2b5650da936c39524d967469559216a9db4d3c57854c388ae530ca768020b39f3d0c8fe5857958601a459454c3b0ae530a94dd28b253532362828c8cab0f0d94ac359cba8ce2402ce4c28107a1670ec648f16b37736f43588da0b37309841dd59b597120e045cb4ea999163aa2cd7caa304d22ad2c23d7bf308e300acd4cded04d233da931c3b524c6218c29d93892c1507460b381d0a4b7485492d9000b347334c0558d72b283457c15b908eaebf6504baf599984c22af2cc6c46f2425662e1d091fcb01b60345b6598185b6156a2b1c755253914562b187330a2933363588ccca8d351a43be4afd84ca2bf20a0c1410156651eca38816a53756b41a45263876a4a6c931596987024de2536c37514d92cbe2dd8b2ea8370e1ca0d555b872a556aca9c26d16694cbe0cb932ea68f16849a34ff38b523fcab01c4ab2c05539e30a94e69cc3081c73050e58c32439204dc0830135438606690e0831f15340c758ed833e63b2a5cc0292971535623794d49faf00ac7eb4c958c363252774c0111dd160b636886cf0daa02943085421819a5082326c0250c991a562fa86949d1f3a447475289873e4a220e7c1cf305920060cf8800a8371e7ca0d594b8956654aabac3692ae94d1e2ca9346b1f3064cc7c4ff38b423fca276c57109d9636e2ea99c2a62f4c5ccdc451b8c62146a78fc0631e3d53c607a94f0ae1f5c3c5514c6998d22e5aa76c76d29d94cdec6d876d266d651e4448c92b2830dc41bc8aeea07b4a1c81e59318ade043ac97c28322f5647eb09822eb23b668c43359158daa137c3894c9388a2324a6f2c3dd07be3792c87cb71292d642e1ba8818b1d73004b938d82b1bf0fb424157fdaffa5ca2c6ec10703020bda68ec2df1a39636e94584cb0c2121f66fa887d1ba52e9e1c08ba6b1a70e0455158c7814a137c25558b58aee1cfc33c878ab07b60f4b4b57f181fe3072649c4b719250df6bf8837d06f22eaac2fc37f30bd6176c2e872b0f1562be36a9508991b192c28290250b864a2c64658ad96e21eac9458c19318d62a63b185770a0a62a417a58ab8ec651161809358982330441da853b0a5a5112481c6c91206592ac54c2fb06022d8267cc4c319f1621e0cd90f8b10309941dd586b895a0292b98c6b12e6138262df8e08b0cb0f8c8ff5861864a08f43e2585987020ddc5cd584787020e0c5d24b9987022e62a23c6870602076298bc381262d12461c086c90922511cb25583d848e61ba5ccc3ad06fa5a3c5cc582bb03e0bda3a5c4cf0e95607e2ad864b323960361348b00a62f0ddc66948e38f1e4c5c3c941cf82b2055c0e7451591c61452c04c26932515fc65de838117314996360838124c914ce05185331ae919f657f8ab716d6602c05e8b5901564002136c26d16d507462fa867d03a15f7657f826115d15f0e3358512ae2f16fc9efc4cf28f9446e13e97169fcb3f949ef911aaf7b469414757ada6660e849d4577f815612f4c69533387be4cca9c6d38d2b895d1e3009746aec34f84a84575f96060dcc576575baa6e02f2ba3c6070dbd5cee21295eaae63131c3805461a8c2571a93cc2690d6249e2b8ec6b10dfd5c5e33e8716ae1f1d441c0983c9c13139c2424df781fe5cc243ed51117dd2036406887c99f71ac49cf47df8fbe5c3c6fb86c119f51f7e3ef8e08ae1f1b2435f8d02ae03060c9a956fd8b4e16a41a356f7848a096438056ef8f1a1d743a456e58c7a1e4a9d4d3a92e010f1e8bd83c723f95b86c5d9508a61716d43cf835926155b7e1bb96c586aa649a541ca8315020082a91c377324d53ae29b8245093537ae9b1877c9bcb12cc0524c1386fa15ac1da8de518250c8e1c7811d0f420c8a6cdc3970d8254b25f7cbef1b36379e0a388109bcb160ca91432386b20c8a67ac68729d52fbe5f78cf51bd60e0c9048de51ad70d7cc934cf5a41237946b58de719ea5ade1bf826906be0edcb54d57710cd35ae9048de50ad635ac6f4d2ad1bbf229cae24d6ba41237942318de901fe01fc6b5913f19ea1b542668ddea4130524408473981fe0e0c3cc97e10e621ce442f886110c6304460e92ad30de4e2c9c4852d0eb2046408d8c2b30d2044ca2686990092009ca4750aba6da)))) (q (q (ReplayFast.packedGroup 6 0x217a405c7cf1fda315cb4f825d23a23fb41b782dd076643e442f92ad29124cfc61582571a1519a60b0974309761b9c1d487a7317267dc89f86d510165f7c1448687241a1dc4ba1836f0cd233dc69c8c631bc119a68bd974306de19a41da885f255a21041308c73330e329a420ccc32fe63192334d17b2e860ea41b78e891d1a07e4334925b227657dc2e28133076a414442f92ad108203d469e48418206661c9c38df48cd345ec0c986bd306a09d41da884110be230444295110cd1202e1d4913f0daa271c8028e891d1a33846d380ab2002202ca8682890d0e43e48bd823722760cdca5e81e90182015c02d806d23a2156c0e9878702ce63120b0d74309762fc45d28bd9139e274c60094b5170209948bd828323a22e4c5c082dd21f20584858997525aa3c5c0cf920c93a7303c601836f26f1273e5ec8ba52e8612ec0928e8d07525eec5db87a7051245ec130925b172644ec0f481eb322a117c26a95b117f119f61e380f1028e12ee0a684bb156619f4607839923fa0f4417f93ab072e1f3a33ec4bb156649c48fe83d1139e0c0c33e49cfa6ba0e443e7ccf70276342a33ed5990d0a15f4a2d90012e6e02f47da95a8897752440a6427f872e4eaa078d6a5078e09fc8bd8fad028e19f425d813b01e21f3c607917b04ce40044e782410476091c87c913b2e0248524e7d17b04ce342c3ffc30123a103c613f917b2d4a051c33e84bb078e5d0c7d683a901e21f3e065962d240d12eecd48d9c87fb129494840f1878e1e9c8bd814704ce579c7d681f91d12400404180f10482496c12380a721f244ec90a9499066e4a3c3e7800700da46cc78b80d702aa0094a5884d9263a171409983fd0fee41448ff80db07aa0012078c26706de342467b8ce1198604ec0818d0b183a47441da95090b16046442f88630d7a2134442938901e243e4166944323060a5ca9295c681e3020c0c9804d01e233f425d9511092633b4295868b022652ac90640f1939e274c24589ad016233b43ff97ab01e2001233ecbff174a09a45ec426798aa310c6db826719c109feb5283c72bce09fcba1808b078e5a94af3827f2e8609ec7d681f9024a3a24746900101065f8c607867d20da122c06a80cf1e2e012401280970fe61ff40589845242a12c412b85430aae1554c0f90f8b08b303c164808f308a43e40ac82e70c924d4c946584583f2092c89d822326a6484c85886350c424cbabf1d5e704f609fcbefc30523a15eee5c08ba51d123a341d48bb702ea43e4b5697930a8a623ab52d6a5078d5d0e8fe97432f76303cc2397e2af774ef4b478fed1a7e36eaba1cba517b2611c1bc8c0f176d5a960a6949115665d0cb52830323a15a969b8917b28b64004b9b8fb51e2e49c48fe83d1184e0bfc0cd96a521f1516e9b8927123fa0f4417f945aa9230f3c8e8545ba9220964129945aa9232e94a488d0caeb3594c87c562d88d6484a405cd2b19c25a944058c42aaf36414906533ba3fe66347d6510d8d4a63a26b8c4c5169519f633e86e1242a1d4e3a986c133a91d4e6ff86c31a1919f66fd8e0d0dc248543648d088953065c87c43c78ea60f1c25485c102925024cc5867d221a4cec6b895d500fa3c5cb938b1900d22b026b8c4a9331619f48868d712675509607f813b2af219ba6b8c3a723fa35c41c1837f0276344299dc5c12812052499d95d533c54cee0a480ff26762cd2886c5c102925024cfd83a723fa509426d910ca84b22bc9378aa7284a2ae233ed98b09521704a0481490dce602c05e900119ea443433e95d500fa3c5ca9380ab27322c72a93caf300d22af233ed9f90cf9443605e9001155a2abc5538aab15460dcc8e891fd076a0b7442f90f9110a095ca884cf595522bc40558b2c895344340a684a919ea58b4cc597d523fa5c9c6b6975922f6549c61a97530602667c6b185772f7661946bc5759851203240678c3520023c5c03499a31ac61b54bef573d81fe642ab16c14d095233d47438e8b1b3a356408e8ce11e06204c9c58fad0f3e16ecc224cf599ea4432a93cf4323a133d65f88bc917b2662c5d28cf5050645ec1328b81296b5d4c180999f2a722f9c2bb952733f912a6a5a99f31fda12a4c7554b597b230045e48bf1174a0dcc1da88610f3e16ecb9e4c57b14e315a9d5cdf10276383a9aecd390276351a7f6cd9d027636e27a1c2dd1fda43e267acba52c5a2e4a1e3ccf5078e052c7a191fd07560bfc8e843c7829633d47a1935d33e604741e399ef1c92383c685881310361e8442c890730c14d767a18bc917e2300c60094b511fe4e2cbac4cf582961d4c9ae814719e93fb60ce819503364834ce190b099eb3fb49d584f719ea566603e8f17167e01a456653ab8daa425c938c36f286d3fb63af93ab2b321a142be8fed078a0f3c90699832c1245ec87c91b3033a49c2cfed86517f14d760a5935ca9ef2bd40558b46a6bb5504cf999fd26ba351c3cf838729ee0f1c92d8d0ab3fb0e748fe814707162bea9aec13b26b9642e08e990aa67704ec99d59fb97be2efc1d38b9d071a47f2cfcd39932aa2c6acfbc30923a167d65558ab70cb22ad2ae9c0f50aca574acf9cd6d0276360a254d399095167c6b4390f8b3df65546f888f11ad9496e11b823b047a496acf6d34903ed673e9a885acb317437ccc5562da09e58b2ba1cb672b1b65545a54753ab1a1d4aaf3cc9f2425) (q (ReplayFast.packedGroup 6 0x3264624821f041a42c489d85dd21f2067cc96920c88b311ac3738025084a108490691ff0e0e4b6490a90b10d32087c310937e82c33c5c7d680f124260f1c0b080d5240d0586909846b02c2483437a84251b8d05860788dc3096a484c0b0845903f2087c10690b122764ff4b84886b2c391166235802501421fdc41088711fae47fc96c862b21624fcc31084a92cb10586909846b01e20c440b084590992108465091ff043e4b64858445999321acc6e34161a42611ac01281f902c2028411187f72162208443886212cb23f5c0cb91ff21f218ac9f943c78bae13fc903846b068b2d342648b3884db42c410f97bc845711ac237920703cf10d48ff4161a276484c0fc80870466079c96c883723fe4b1c23799a6822b4854a74900081e303c40a480f102c217041e38115281201f478b822b04da45ec1a2828f33321162136c14b051908ae07881610b820f1c08a940900fa3c5c092826d22f60d142f2822b1f324b64b1a91ff15962b1c1f18ac48bcb1704a04807d1e2e0d140a58abd15862a7c3ff837f23f90d167448e8d0342066c0d390b121f2474490696c10c8618b417182e50d2615ecc0f426d85021704a04807d0dce0494188921304da0d1489d85e5234a1c2c8e898e1061d0d169098f170dce088c85891a50c421c2c62c920708ce0d148ff426da4261704a04807d1e2e1b9c188826d227608cc2f2d2d91f5a189c8ff426da42607e42e094090dce049411190b11f5a04e4310874f1046209443987e5114609b4906988523fe1e54cbf921715b61c2490a863725e909b6909870b0e0e31649038467322248520f1c2d727d104560f1829122f6052c08a41e384da078c118433d959e0eb457e426d84da0cf422cc14b33c50cf62e0814b173109b690981e322f609b403e8f17159e0994a93426d8b8204947448e8d112657dccd791fd04da0e0cc0641e382960a520b0c0f1078e078c0b041fda5b247fa0f1c5c108b2078c0fe814b13a610ac26d85e70a8645e4aef871283fb078c22c85c1281204947448e8d03fa4a8444591fd106a18ec09c820f2f2e145a0fec1e308b245ec89d81fd18ca496c5508adf2baa04ecbee41e383c6052c4e984db31c219f20f1c4590b8204947448e8d067a474441a884123fa45ec2e0812506223a2474692131336179426d80bd200209140f180a5313e04940f480930b5a1ea41a0823502ca059c645933693375754c4f8adb18ba446c89b8745149a4a6a41ad80b04d919f656d867c8fff17047448e8d2bee602c26d8fad15b6481cc70962d10222ab433798e3169d0cf67448e8d067a08c233ec74533a10cf62e08125067a07a40f595f71bb6136c56d98e10bce446c38991370a8a1d1439444598b82502413e828708b219f490947d5a27608347d6467d88563eb410f867d1651116613e85c12812116490991fd024a1f5489d83490f4e531c31d82070cf91f568fe8e891d1a222c7ef94c71f5a18ec10f867da1624b644cf463b98ca0dfccda445984fa1704a0486e706223a24746808b2542400489d921308b2081c85881bd037e06a496c8f17241a43e4c8286150c751166044819318ca079c125883521f220840da81a9036648348588f170c2a59720f1d13b03f2078c11688350356070c0e087e121f248344588f1684db1e9cc1b416181e2052c0b0917b078e03c42e08459112602f48008cf5335e19f46079753284a09b233ec5c1112602f48008cf5335e04947448e8d10821e9c2d680931fe60d2c1b7899b04da0bccbbb8b0888b305848bd90fd078e03c42e081251d123a34954867d0faa1ffcc4f8aa918c215ec3b183010f1e1e4c3148675251616b41a3845928a51ffe60792a921fa17040928e891d1a318c2bd98e10ec60c043c787930c5219d43ff90012b9e127cbf447ff8c5204947448e8d0ffe16b419d87ab251644ec36e815921ee27123ffc1251d1a116c9a39215048e484c3768ce28fab303c8bd980d335e50cc8e8830132a519f6954816122f60f1c07885c1024a3a24746867d138e1e9c2d687d50ffe318e5548c61b2a60bcc595467da5520f1c07885c1024a3a2474688410f4e16b43ea867d0fff17043ff480bb11a2f420b0c0f10296202c0a5829303f2058262cc62b18c204e24cfc1bd037e55e20b0c2c902c1202e1e380f1101617044e3899f1733224c4e9c0bd19ea40024e3c3a923fa562c5d78b9d07262f7a4cfd2a9078e03c42e081251d123a343d385ad133e1f563d387d4933f1ffccfb480b8b8204947448e8d10821e9c2d6880b11263fccafb834b0cfa266ea84868b10ba1a8400c9330901717047448e8d024a21043d385ad2552202c3eac7d529b212742a285e690174aa442083ad0b823a244054841875a0ea48fe837d9732331c1be480b8cfa1ffec7089c7296119f61d699f68cd32404452941082c347440e381bb039206c478b90b1241a43e430d8639265d03c61e380f10cfa058225dc5651351058625d974302c219a440587ff181e21044e9917b23a23d0c4cf899b189631642dd8c558e724d6c9b097e093a7303c8e8828304ba0dbc16e90f913a6022c06a9001240e3eb412b933f2c5a37c24e9ccf718ca273e07f97ea9083310c8e88f43325e10ac16a91b333ba4144c8382bb25ee485a405c669181e0584ba184bb1fda4eac3e7880b051245ec8e8836f05ba43e412183b530de) (ReplayFast.packedGroup 6 0x1a42115d9131c86539c30f861d21f248348ff9217035e010cbc141e586765c2201ed90530e2194c01e41a19e2e45ec85881a10052000c23092130426268441192c701423eb20c7c0290ff252e206fc43325b102be38280de810b17d40c64047846e18e433288a3107100f63749672800702bc8ff8085082e3eb49098003086a00f483b822b240e483437a8047031e1c5c5a6807325dd063e0de92ee81e3021c34d90510d7600b49654047a41a484c90386f51f5a42c410f80f121f2011c11a87171941011e0239001018a06ccbd040f183323d04a0c8b5c808f087c0178615013609b40cc99f12429000e90980af23fe0f6c04284171f5a3c5c012800302ae010c31994ff13de03c48bd821903ca40040239207086648340d386f70c2a57ac87c8059259a5cb40468231250d011e78b8fad010a02bc8ff9213000603c48bd821903ca4004319804313de53fc0ab802507b6105c23580a10fee1fb49819287032608c4c77808d008e5cb496640f1810a02bc8ff8fad000665e405791ff1f5a02140018633008627bc78b841701e2175c7448e8d031e481c219920d0c2a079480090e1242a1ba420e913b100243e40d492ee883b088c046888a83cb02bc8ff863300863eb40128085082e4c743fb87ed31e2064c981418f815e47fc7d68085000618cc0218f17004a105c23580a10fee1fb49818193035263bc02590f880073c5c01284172162087c0c7917b03421d3c41192c70fde025c001806a831f42c410f8f17004a105c07885d7031e481c219920d234a52e441192c7263a400487092150dd256f20c7d0b1043e188478b80251d123a34235826d014248543fb882124aa064c8d2819723a218ac38392fb0c7a43e40c78783252502be0428fad015e45ec90980c7882e031a057d21303ca02bc04284171f5a08ac20e920708824834cb994d510e6232c30f80f10bae07f4a738083242a4384800441d883a07e410690891c8e44ec2fb920d25a64004041811e883b535443988cb0c3e07f4c8880870106485489d9001044652f20f2c0af1f5a02140f29212878f00c4234954d014107f6018993d07cd07968588031082e08aca6a821f201902be04284171f5a02bc8bd80c7242505860438de303ca43e411d8643035e4afc80040c780620864237900d29a902be0578f171f5a00c404284172426187c23794d510e621d446187fb0fe202840fc820d2276177487c80c702c248340cf863931e2199480086e9297a48520b0c70b037e035414840c787c264b422340af9f5a021420b921321623c5c018846f29aa087c4d38875234a065c3fd90f9263a223c80040859f5a02148bd80af02c247fc96c803d20ee42c4107920d005e325441192c7263a07f48009207018e536a157c0c700f107f6b1680a082c33eb4057808502c2481c0fe82af01a21b9c909861f22f6086401880f10bae13dc1e39001263a1fec3f291ab242a1c14369920d21825d621e3c03b009e585c0e28078855f05849038fad010a02bc11a80d1242611bc8bd821915bd07f60b09207015e03c42eb80d109fd058e0d6968481bf18f406f41619f5a484c237861f010a45ec10c8031015e09b405092150fee208443894d5083e483431e98c902c102c612080b082c33eb48bd9213043242c40b18193032a5a8c87c40df838a21e2057cf17010a45ec05791ff25b242c40d0820f02c2481c0fe8fad004a484c3a78823258e4c740659000815f058478b808522f63eb490983d5240e009407885d70432187c23780a10fee1fcc3fd887110621ff43f29871117246ac906956f242a229c38292ad09ea122c25290010092020c19780af016244ec120824521f247f415791b302aa1f6c06f946a82c307f47d68f17010a45ec07884b501ae05841e391ff25b242c40d090b10dce12d47d692130e2608d423592b9297a1a6c89d43c7896a10842348be108c637248bd871325a2598cc438c4882c345ec7d6921304321be42358ca102c2371a1a2c345098e5d2a0fecfad1e2e0094042917b01e2175c7448e8d242608641e381fd240e13dc20e91ff25b242c411a81a10e9e208c963931d012e400404080872c2e44ecbb29040883b03c478b83c7043200941f0846f0c3e2ce405099050ff648343f28705235648520fecfad22f6484c10c846b33262ce40b0c235084207f2042c161010a3eb420e920701a601f40e391d0883b484c25a962d083a0a0c062900101061164906870d2d0e43e408f91ff25b242c40cc809a823f107c08f44598e0e41dc723921523fe42c4018861f043e09b220ed62d242610749068b39083e47fc96c90b100fa087c13e8ade883b58b43839077242a47fc018861f04da07e410f8e47216109b605092c9322105860428fad01e2175c13692072c5a0582136c0d309fd05860678344810b3eb40b080852425047e23486192cbd02163738f1701e2175c22c92070e161c249069215010a122c27b828305120334800808301ba47fc96c826c81bb1854237993a810b1a6490686370c2a3c5c0788e871d1612a48ff92d92162469410f874f257256f440e8823104a16cc232963d0ace107445088a3114e22ac36586cd0cc64e9c3a887990ac214c429e889b01ba021408f44a98d3218dc30a802508de108cc428a4910da21cc8d888a111861b2c33087510b6a1cb4add445988d6116459c82830512))) (q (ReplayFast.packedGroup 6 0x484c01b920d0c2a3eb402680790326022478b803d240e120c37a8633257666c4bdc81f901e244ea01ec03d015a022478b968721f2013403c81930006484c7d6846101a61c2404c80bb200244ec041824b041a5ac441b92c7257a00c40f3807c811301e40c9804d000602b401e9213006e48347d68461004a067c87c91d12cc617748c19001227647f410692bd25b6093a03cc04d000602b401e9213006e48347d6861508c2022478b9687037a00ec87c8639029e481c24186f50c664aeccd881f922761a6c85786bb20022324062804f118201e420b8664829f5a1c87c81bd01a61c2404c9001017644ec34d820d215d02ee11182908133034c25280ba8113484c01b920d1f5a1854012808921f2026490386f52e75026601b920d011243e431c8003015a00f49098fad004a01342308e891d1a053c800808301ba02648ff87f708f611f43f088b1255e094c89d91fd04460cecb12414f815a508401e4089815a00f49098037241a3eb402681a92cc61774800913b011203740dc404d806e483401e80ad216207948d2819933e100de909803d015a000c383863d1f5a095401b93fd04e602b401e81930c5a09b489d863d0e0e4ff420b800308c2009495e87f710e253540dc403784aa064c00180ad007a053c87c8fad0e0e484c23090b1043e065c78b8037227608cc34d822b0fe620c44629001018a0a4201bc14f21f2095485881971e2e000c056803d1f5a00bc909821f23a2064c31e870708c24a440d9900124fa01340418691013e18ac3fb803723fd06ce06281b284ab000c056803d029e43e47d6863d0e0e484c0f290b10c5a06fc9fe826d22760954139cf17015e10ec241425580061184025802504aa1fdc95e426d84461a8ca9a4255882e1fb4c7741e580063eb49098461043e03be017944916b900de01b80ee836b07240d9c3cf0529053e01e863d015a1c1c0018e891d1a06d4b56818d0022017c02e92010bee18b404786df181e114cb2d86e309a608cc14840c7804a031a08ac22b2bb25962077c871029e0f541f580050a1a0364077803920a100f605681b3007a07e4b11921303c642c201ec1b303f2485490981e50faa3c5c90980ad000611842ee90f904aa483430a86e9033e00f47d6802504e609b408a4273804a067c2e192d7082e57aa136c0ad1d123a3420e4255b25a02b20f2d0b1242606cc0f1c21f1f5900f678b803d23fd06ce90a9213015a000c23081e3241a539c46388c9106221c40d981e51e2e095487c826d2276276434e426d837a66c411186310c66485c8ff9307314a414212ac03b037a177489d92f916c640020f2c1b3242a000c23094e711964b1c46488711182231c97980ad1d123a34c3891ff04da43e40cf98ed116259bc903995104aa400423d847d044607948fe426d815a000c23085dd22763eb40438025013d06ce0d99214845700bc99241b380061184a7388c9104242c446592c7036643e40cc8b5d1f5906ce85894b91e2e02b4001846103665a847d6802f013e020c8e8900105ae40fcc8341e3a426078cce180ad1f5a48540018461004a08ac0df822325a9078e9099215015a000c23090b11f5a00bc0f1822ba276021c04f87f310624be4b589001111e65420f1c003015a485490981e31e2e3eb40e588d121f208ac800848d240e034c220807c8457072c062804f299e635403e41e3a162188490a8fad0456078c87c422b815a065cb2e881d25e65a34b3782552002022c8fe41e3a16200a431080ad000611847448e8d036a190c0c696c100be017413692070e1648048e8862903c504568008083018f59bc64b8098815b02b48bd800308c2484c08a822b241a1bdc30a80c7240e3eb410c8273242a058c87c819d0c72594c0d190012276013c061944f299d09ce30a94e704da232c00092c7013906e697791fe818f484c115920d0c2a45ec37b8115015a000c2308fad0432031c90a816321f2067431c81a3227653a4b299000818f484c00180ad022a08ac7d680c722f6086490686f708c2539c46587e5258e21140dc90f9033a090c13a41b98076000c23081ad03724004041809c818f02b48bd80c703cd08ae08a98c9015906e602782ae815f11040574115a42645ec00184612162084c08a920d1f5a00bca248c9483471a6c11b959b10710456909917b022a481c37c90b104261884056800308c23eb411a8483005e58fc050826d0b861fec90a84850fca115c35d869b256a44ea08ad21322f642c4109800308c23eb411a802f022a43e40dc920d0dee068c64a92b910461a6434d92c7242a44ec04f808125690456017917b04261884056800308c206544d0881d1046209441892c70fca66b408a41b9837202b208ad31d3226045489d41a1804a020ca6098f082c306acb3140ad83423c5c8bd800308c2484c7d68025043202843fb87f30ff64b1c46087e110e220c43f2884302c244ec056920709061be42f4822b241a18540d3967a8457010c7d591d082c3086434d8161241a1bdc88140ad88c2086411592151d123a34056920d0dee069cc3885e904ea47fc23d847d04e643e479d823f200227548fe427384e6400412291fd23064742139c6490d461294b34950d181e1b92056c7fd004a1c1431e83fd20020124041845921f2066c1208179233209cc056810102320dec60e44598c7a18b494781af24fa) (q (ReplayFast.packedGroup 6 0x203e237918c8f8306647754581822216045f7880f0f822d42407c11116551f06098811127c61cac1a78aad0d870e0cbf097f110c21614b78458182222314b9f8bf68a2b10ac35c953323390cae0a4834f02220cac5a78b6f12a6255c2dd814b156e315459a45018b6e03d41f189ab13510cae0a581110bae0d3c0a49945284a15c4556832b15710cc63a888ee865716ec43c41118292052c1958111155203fc2928b2931c2133c596955516660cc46508b1686630cac1988c0f0f4e06e45b1881086630444aaa832b16660da421586b302620d3c60b8b63207a0cd4198913d21920adc82f411186562cd40889717165a2aa407f8b170a4a2ca42808ca116651406554811d0b9e1e7c2928b290ade16fc2738adb102214042dc87332fee3924409866b2ae6203a088c32b166a1494594834f1c8631243a288110b7203d428a8b37181e2c1418481010eaa39ec088432b90820cacc7084cf2aaa34842c080ff0f825c9c58e8adf15dd16063af857b31c2133c25a95550a4a0d3c5558aa7155e101c55a99af15460dcc36185809a43303c3d38b6314e72044b9f899fab622a92445d73f15690cae42098e1099e55541a7832b11165c9c3e0899f164d222e55c8aa7156a2abc500939714e50caeaaa813106d2222c07f938710222d8c81e93e306560cc4395860f07062db448c8aea91172ae435f8ab4908321044458d21102261345929727156d222e6078e430e8a219695588649083391c722834f10222104445939922ce2c9a445c88b16dd21064208ab69c8f0d3c721881101ea5374cec889716de2ae43f395fa9c8b2d8c09897a327c5390e2df8b6302621ea49304d218b7e2d8c09887a324c12d8e2e88adb0ae604b409884d508f64732432c30923f11c0e6908b628b030edc42f8865110a234c24987030b021944c2e4e358b7e51f2658ccb1162d33f62e88cfc9c571acc35c8bf29bc71e841924de19c6a397415d8e6499fb1384c314cf987066162663c797069932c655499e11655329e2dc94f0994305145784c17982e2cda64ccb792d2a30c264ac5bb273d305e3cc8c1698db651459a4c63871234a2630caa918b35cfc4084b6396c65a2c6984c49b26e2cd2450c38f1141305ecb28810974f679c5544b99afea65925b1cc6d2d222eba5aed46710c6499a597c75528a92bf6290881095bf62649af84cc90331acc13798251032161460b4acf81fe2b2e13485bb06fe49e42c6881893fb1ac49c597fd13f92af6228888294930dcc5d54a01870667aa441c88308e527f6440938b3085275639a891893a75c9c9cd4919b0464d84c36491795725c9c59347c1ae4e2c8a37fc38313351afe1b48799069e245c550826f0d66275455783bb165e1afc42f886310ca2ab49d3938911a614943e0984b0dfe2aac29d852d084a044a48bc38313a6246448b899a93a70e0c3cc982510be218495693a72716274c90249d98d6267924eac5c1069e67141dd8861271661b444a872b27be60645f7494d929a0e0c5d3494d929e25344cd8ab493a71614a0949c78bfe18043d6499f8f320e0cbf097f110be21842c2980127161ed450089fd0e71266e62a85852fe123465929399156d232e0fc836c919315c4b5748c788ae3822462c799069e6592450c38d1739223e44a82612e71222e3cc99c5102121e63cc8751301e500a334c7510cd252b243aceb51e1e3bba439c66f02762ae2422cb35166e1d445788aa90cd214c2420d167157120d641a8ec89073094412b8edc906b3b040cc8ebe904b38ac672480197aa2f7c3648b9c8fff01a45a142e5884a108c8ee42e3af260b94171981e8d27105c34947f18b6633e23edc51f2fad151e5a18547169d1f5601590e4831f020c0c747838a121e8c0de87d28ee703842ad41bd8baa1f340de40e581ca0a9a396c03b26051c162e3957c8d9b15dc39e878a8d970f741ef986a816f505405b469d835e18b428cc5192d8101360268fe48c870e346dd45198c86394402f85188953192425493528cfb17d42fb96bd031919860fc81f287fb1c141fe461b840e186a329c5590ee518ee3a7804b1c8902fe1f680be8c4f44d4b1c8fa687fb18f41fe461bb2b220743a7414f829e43722f4c04b1961179602598ee82d305ac0b485f72b2117762cb93048b33165ca7145618b32545229eccdd02ea349228cc05d240113fe2e3987289531924b5684a9031913de2be807c8953004460786e2894718b497e4085800e021224fc6390c36198ca0c9658891b13543a4447d843e3e8a22cc5050aee2d843c94441a27e5b8221dc61b034a5b3ca5c441d8ec60b743c943ff832e43d21f5c50528b10bde90190a9043e3e9a157c6a329e50a4604180dc84e711bc0fe42558c7a4d4a127c705049d094e008800900f5093ec6480d6847b1cf49ac423b812657dccf6422b8c021914caf41f183f207c20f3cee92b4607da0f2cd2b2b6236ba0dec33b1fd506e6ad88b0483670234060414f829e3f7411b8fd0829f08ec86a40f18602537a063cc8b05ed028604180c6813b1fd4000c09d0002028205cc763060901e605c8079260102eead88db0816f193caaf40adab62204204ccb3d2d8206341cc805f0d4e12ca044c5d3011a128c04480b70a32156a044c5d3093e0cecc74407980ae02e2026d139047a08ec7ff403d848659aa01bc41707fd000e056800308c2) (ReplayFast.packedGroup 6 0x14c617e8303174e14c44e08c01177630242b599bf175127060a3830316ce051c17e8303138114c617e8ba70a62312417e8ba70a6215a45fb453188c656e409d853098ab1ac464a4c4998065dcc5db4bf78e6a567cae29365177914c62b8941111b623949d3934d17665e2c2988cc2976704941b28df12ec654625d3c2fd26ee0c0c1b2839b313e2e9c99993a92aa61714a6c85f924ae26aa5d3c7a707360bf49bb830306ca2fdc5d98c0117763014080856b2aa604942e28ba717ea58644559389182f4f2c63a4bb397ee55049bb82fd0f4e04941b2839b2aa62e9cacf8b1117661cd4773874d2ed12fde1818bf7182e051c5b34c1786064ddc2e292e701d626acbb44bf78f4e0e6c17e937706ca118c07f85710276554c0928297174e33dc69c8bb98eaa62441c8930c974f267c5dc4b638b1a5b54b7b813c96bf104c20886de96af627cbb74b398ad603fca3893d4961b15ac07f933927a928ae83680cb14552bf6051942e8113022455b4af7843245ca575c56b08812b261b299c8958f1cac3d798c30f212b161409770957b2c44a438b6c953362fc5e64a2b8c06182436e84aa84bf0a0c12f4a01a7ee132432e8ede93fb1d84a4249ab8a8a1d94adf49a98e564d624cfc5052915097e342984084b7097c12d4385870a50da4a6ca01174d127e0cc849e8c37065c30d4923804a4c720d9c0570365245e08398b28d9b1d74366423d8eba08f247cc5d3315923ce2dd92788e730d7c39c47298d461ca2477cb0d31511eae0cf95ea89971eac26548d18aa253ea17cc39d05f122860cf94aa912316f493045d987061762445c5712f99220e2318d8890f72f7c2318dc0907358a4a9995932a5520d6a9995952c51203e1bb88a08f733ddc10f907e8bb3217c2ec92ad274e16142c196e68d87157c22045b786fe317a28ad3b71af514061bf9808896740dc8c5850f233511662af9698888316d49c6426b8b6a09aa1b6d62508810cf62bb878a837304740dc42938b8e643a135cb5f2bfd06e61c597488223047454c8f02821307fc8a84089964a4e4c589400d8296003203cc30920e9003608485b702920444c708079037213e42bd826b0b8204c43af8505263247349f1978729620f6c96c873d001a0db4a9b9509212e5d842d387a5081e12cc044808b045d06e603c85c10b6e04c4c7084b50af60524088834f11260a4c0dc8b2b165a2ccc2dd84510d6231848e693e307c21cac239851510fe33d486341b9869e044413585b70af6638425a85c100f2224c14981310ebe17445ea8bdb17a6676c22885bb067a2f5c28291cd27c60f84219842f0e5614542ad879f03722efa19ed4dd2b621cec4488baf11e6303c36187b88527044413585b7029215ec2e08079112604243af813127c663848e68433085e0d3c25a83e10e560a4c22c85d107d606e419e807f159e2bba19ecb57164611449c983750f3e047458885152ef25d4c19e44598ebe17441f580fd169a2d1c56f8af485272ad45568aaf0d625ca42dd8abc837309ac2db875f0af61e4cc7085c102224c6409891cd2f0201e40a48c0f0f4e0da41829645207a0a4c0e941419f963fd415b8fce8213044403c813102922044445973f155a03d4a3d40798b8209ac2db81310af605243af81110ba2602ca0480a5028206e42829319239a4f8cbc3908725b21cf40038009001a002cc03807924e64f240848cf530ae3afc75e82b71d8506e6554881101fe06e20a0c26b301602942e094090b6e04c42bd81490ebe04442e8834f101e141498c91cd27c65e1c84383e125b21cf40038009001a002c9ce982d300e01e49d48793227e4f241b78109060a1164a028839106a220c0a08af7163a21ec564414181fe1404034952702822b02441cb19158a2bcc43dc11d04ca5de241acac729ee2ce4034883490732aac54f8aa300d23b6441c8834901f05242e0940918b22aac40894c5133e01a4aea8a9e8b6f203c0a485b690cb2f2c5158bfa901f170413581110ba2141456d8573025a04c4ae486010c0e1d943d187d10b5a12749a380092e0622722dbc26b02220d3c407887b10ca64d46d98dbd1b4216dca6e86b12b62224469788f3181e1ee43cf8d5c90cb21ec3a2826b069e2344607886490f76134408480f8b820444a04880f16862d3c55b884186562042407c11115fa61345f7480d9f16203c8ce46c38f3e2efa0a0c11d028109ae0a5814904d51afe03485008b033a54752846f1c6114562dd961b08e506e60dc88ef28d914062b7880d31250cae2b7850084d71604088834f04d60cac28a8841166d145648b8a01129a1b0c4ec432b84d60d3c1b4832b182e40f4149851486570da419598e1096a0d3c35f8ab916da2bac07f9823270e21844fe88108d7f0d3c35f894c84d70cac09898e1096a0d3c26d826b166e2ae45ad85bb2e4e03fc2288b27270e0da44088aeb27c6558c35c872b07c2220c3d9426b8656638426d85c1281204c41a7826b1552305c5948b2d0b764f8cab1856f0e560f849ad88ed11ee4bc443d8b05312623beaea985684d70cac098834f04d60da450085bb33b220449f1872b26b61b0ec7288f884d715eccec881127c61cac2dd935b272223e4434826b333e2a9449189250dfd09ae1dd86c3154209ac54f4109a5b2667c343827d03a60424b2b878125fd231678e8ebb08de3cb2420ccb11665)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd942da946f115219ac55d856d01112aee2da946f115219ac55d994317ea574c5fe4abba8de22a433594dd1c16521c6a0456dab460fe407599432a5e2ff21b2c463317e567c5da42ff86b22c920c5c18b06d601540e680890e8a118cca198bf239e0d645e3418b824a554c1b2839b169a4f1c2b682ff0202062c08087350eaa2aec07a98fe8adb0e14a37856d11512d36c1487a70b8e568c5b895169637021c08f4b19a61207da568c6753105283eb778792854b4a2c0938021068e0a9494d47f1961e2acc9c98b2087271fc45518393181127f658a8ab907222c02403c0552b0d0d961b28806925715f44fe480780aa4b123ffc7ff07260e545d247ffaef6300a3f8c39518111f3e1b2839b0f4e2d5a1c3d3ab18050e162d985b117dd0c2e07a946286075d545a642ffa6ba2eda17ed58d15650626aeb8d3c80ab051c17e830305fe01541b5818906162dd45bb8b7306b20e12185cac106b24e4ca1b838b18450bf602a87ff03120e1c17e87cf06162e145c387510ae2052caed430b8296062402a838705fa1ffc3e787f106162ea23f8c5b50fe25564af08c5a8fe330dca3c8c388f9f0bf40c4814b0f9e2ea46248b852bc22dda2a3cd851a3652fc6c143318bee059cb714055828e0152054c5b5167101561e280a905fe062402a8aa7154a0d6414c92990712582455c40558152052c17f87ff03120154716833080ab0f140a582ff05020dac0c4875f0f9e547c2d1805512562fda02ac05516410cc61988b6916420c8c5874331b2c22c9ccca8b0280ab064c58d8b030fe256c458c88110d0a15f4ace99a500a902a60a580a90ffe151c5078331156e2d9c2da955916dd0cc60a588072bc20cc2403c463100d283e0c9830b86d60a0411882350b8e062418592ef090e1e6c22b8c2d2a31201e4788b688a8f02a43ff8807156e1ffc05488070f9e052c1408b4f12b216ec2a38afe900f1f3c0a588072bc22aca403c4632b191f3e1e2828106d60624b7a96f304624ea4353941e8a8f25545a78b6711d2151c25c880716b10cc65f88c030ae216ec19841cd8f9e2d9a054c7ff02960624590819306160a041b58189141e633cbcf93330d7a1b540e68b250ad6571445588a508c62f0c5e280a9282107363d185ab0b4e54640e6941f2de65ec4c624a0f8ad6571445588a5164a2eec59347ff8ffe0f140a3814b05fe0dac0c48a0f11162c0a507c88b1646283c5908aa713722c9a507d51f164216ac3cb856b2b8a2a9cc0e92e70d6203aca8c8b1a91170d6400143cf879e03fc5db47ff8296222c5d382fd0ffe051c56847ff911606240a38a0f164a2dac1ac8b67156e15ac2da8b392a8a4a043ff872b26aa2d3a507c81101ea575c5074c2d85fa5a24bdc488b828e052c6168ba70312315c559818918ae2d9439a813b01fe0bf45668b4b2a9623949a6960b111603aca208b3e98af118c628d5e1154d30b60c48c2d2bae2042616cc2d178e2a645e44c2d96423f4c9734ba7828e0e1a507ca0f1b050e1e1c38ba716252fde1ac9436974f0e1c55b8189070e4e4c5924387828e052c0c4836b174e15c439a8b0306b255141c34ba78296567c0c487ce971f58645564a0fa5ce2f321c3d437070e2edc1c58cc2870f0e1caf748eb846207dc97090ac90ab58cc8db484f9416283c9d447cf96422acca008b0e8567552caab8e0c832b0654159990933ad1d6e205840f09f114c657d8ab3161e2e3c5b24189829606220cac2b31db6065477542b39e026424847427fa82a53620c4c147056614c40c485af0b8a09fc1cd8399174e215407f83cf0f9e614c07f884f11d509fe0c485c50b5e0acc298836528560a5c13f937105fe1d6c5d3cc2d2b6231423adc75b10ab2e946018bb717f2664442a94dc8eb703fc1e787cf0eb60e54168884f8ada213a3e7ce050e76534a1e7d3871a7909fe0c485c5056614c413f8b812e7e314213fc2b315662fdc60782b30312171c1b2942b05ae1f3c1e7827f31f1062e9c38e0283130f141598ab30312303c17f82b315f62da41cb866916cd06261598531159a14c41859371079e0acc5598c75174e062cb5096c103124c4402e85f50ec2001c9e783eb2606384a5d3cb6915f60e5cc7c407583160624300932080ab2e9c45b8e3f32e2015403a4ba998ae2e0257ecfc50f5e3f22159c2b315fa2ea40a38c5898c357149b18bba98b30bfc55b836505fe31642da856b06ca0e64c4f83ad15722a8c4898aad0f321d4439a94f120ce614477388110d7a1b2425a84c32eaa14145578aab0502174c204927b2a3656742ba98fd2dfa322ccc04c598ad60b3429d95c511562294a088ab695fb0acc17f85311752051c57e8c4988c62b4257ec5b527aa229c9568b3901fe118c5b787ff15fe1e641cb81dd1b3654b46158b5915fa2daa5d4cc0f05652afeba08e6285672fdc9b882b3028e14c455285b516722afc2b595c5114e4ab40348aed162a2c1c1cb8d9b2ff254b46158b1116162bf635e8afc8567051c159497ba41623fa159cbf726e214c42b58365056646bcafc8ad2856705d415942cd8ad60494a8c80eb12f50ace55c8ba9154505d62da89b925ce4f54453884d160205d41c882cd056650da604caed072e2a925fbc53106152eee3a89410975366441c995ab2a092e9eb5096d096af0074008800900322d5a298c14b0a612706552813b1611) (ReplayFast.packedGroup 6 0xb46168920919510b461688b908a8f03ac73142d185a2379c21542d18ad65714459886905a25f8465742d195c6118c656854718e216d41bd8103136626c41af95a7076a3074bf2855d0a5a217c43088670b1a21349c5936d05a21ed4a5482970e56352c6558ab109822fbc40884ff1949151e6078c7f0a770dd4cb04531880e12f42b380ff0b9658f2226d0b918cd100e6ac97d117b10fce0ad95ac87a33ca40cb910a879f1bbc37590bf220e065c792439db1ee467c92586fb24850e6e78f8f2287332f4c2318da0872739348748e3286d7663c163407181a2030c365807086cb08848ce43458e761b0a191c20d22490c0e943907085fb4334928821f1f910be60348b3885db5f0c40942d3ab0a335a166c3db27a6029202ac14700a90ace1a28b3f1ae22d92155c6752f090a0633a81d684f31d84b7242738c3e09ca128c2ed1bc908f61c989fc831712d4993417582ce05940c340f3ac2608d2056c58324d90266ae782ed2eb501560a580548113606c6454055815a022404c80f300aa0dacce4839911162f22056c05501120dac0798099015a67241cc87630b6a15aca3788a90cd62a9ca6e954513522042079c099156603cc056809902ea15ac2da80890ec6015455a8aa3155a2ae45c784c70d621e6436088a9115a19ac9c588d313b21ec45638577080505d60798099156a2ae455186c10ad616d41b5946f114e4e9ca6695610a760b3455340ad813202b455b4119ab3a3aa204cc09902322c840798b69011202b45b3876300aa05d45a585bb2dd223b4590823d13524eea0bac09915f603cc5b48119164253bc3cc934f197e2d94c798b54823302640798089015a2d9c02a839915922d945b48afb269e0e5c47f89050cd64d9ca6e881102322d2c35891d6823315dc2e2850516d22bec1cb812501fe252c4a395a3204a03e41598c2b08a623e40518c8b03d2025204cc11901e605d42da93d5115219ac45393a7255a02243b1836b00aa5db43cc955915de53749e097f9072e20445918b1d18561f142bb82813392094412b86bd048e667c3368793224a026487341758b6a4f54454866b29ba20442e2978925cd046607980ad16de16d4aac8b2507f22d3c57f85b527aa1e64c0e86b116d61ab435b895712a622ac9c488a7255a15ac07f839710a651ac61593ff2a5a2d6408c811b0146029c3ac87570d7a523ca17811300ce2d0a079c08906d601541ce83d104f20be2056c0f3015a0bf2079c5692b8a22ac452846305a602b417e85b508c615a4ae288a9271603cca168aa681e715a4ae288a90cd6118c1b5808902ea175405683ad024a1e9cc1986bd01e6135422785692b8a22b446988a9110216d43b88303155a131c3588c7b0e6a5d5c2398c8f33e903ce55688c9102102b60798ab3055602b4079836b24ea062c40d8907295a2fdc6c242ab81e62acc05680f301fe0aacc7982b396d22bec1f98b54855715c4ad180eb01120e6405680f300aa201c13c944d23b61f9c61388e70e6a0aca056c089015a0aac02a839d32b60dac0ba80f30ee20d94590877116ca2cfc32c873506b20c8c93491c886cb4d54be3876b0baa0fb4a2094272e9d02b607980ad309a2fe2191c359239d02b604480f3181e1dc49e3836b1642204405688131e062bea056c7330b72171c33580ac81e703cc2b495c51156229423182d285ff4e2445294ca85a72eec55c40f388c602240798c51055714141b58175073a175402a81252aa61e9c3e78c1f2b4660cc52f81eb01f20a4c2fa818681e703cc2da95a301d65e3a0bac055158903ceaf080f2815b02b432d40f388c61dc454c8bc6815b144407583e1181902260a58089015a2c3a076c73b01ea0aaa056c08906d6015405680ed16220a04ce4856b06de16d4a3788a7274e1e643e292ad154a2bb4615824722dd03b62da856b28de229c9d3879902e9001607980ed000905d655293c115d902b604480ad162902260ba8089015a2da43cc805505022acc57d8c8922de0904aad417581120b4c0ba8089015a2da2169c0ad01121ffc5b48461020201545598afb16ca14c4191934f159a2c84480890504f2568c9c4885126ce03ac087810b05a630ac2b781a102e6113211ec8111e4e2c820bacab316ca31545a54089811215ac1c995f8811302b455c80ad011226e49718b2681130fe409281750ad602b4044836b00aa08f414099c906de57e44af895b15a656c40e88687102217142bb879311a21c3a11ec5b50ad626e455e95c513fa2d4435896d5303905d6056836b02e902b604493710fe20154044875f26e202b49ac872b047a15acaa28b02847b015404480ad26e208f4154856b00aa0dacae288ab271204048e8941d021d02b60449371015a15acae288a711524ab433594dd19822ed47818d18839b1584a8c4089839a2d9c0e68b13039a02241b2836b05fe50dc59292e327010d962b58df92b8a22ac9c485c5182d07361b28b0f06ca07341cd8c030ffe19a21cdc365039a56e41cd941b0a8d0e6e09d857131225e2c472934d17650d962b481cd2b3e118c6308bbc839b0d94587836515660d941b5805507360a04bb381cc87370d940808571039a04ec092955307360a5c5a68bb919ed0d96acf84631549062e7248b208113062c9e380892bea4f1c0c580892b720d946538bf886cb56e4a08984d114a0f3c92e8e048113)) (q (ReplayFast.packedGroup 6 0x15414595e9136104462898507014a080c1f2900509be2a4c523898d00aa0a3c14595e90222287c166836714d6130cb7c451384060f94c6386bd200a4f9c528897714ba0e5cabd4507840640149f3850714a225dc2898a5c8a0f080c1f28f690146631c35e856f0a0e0e0435489811856206c48396408d53080c1f28381318e1af428982cd12f216eca3788a7274e5902283c20307ca3da4051900515262634166837f185629ac95685bb09866332101c2030a0e02944e6894a8407175c101814c8a2715ac1c195772daa24143e286bd0956379425a80a30d52177a283c5130b823c84052875f31c2141ca58857b2c5e25441018935122624fc03f892e93fb22cc1af943c935316d44afc0a50ba60f6c1ef89b50e561ec43d987970f3e1354092835f13e5144e4a8894b0ad6144c4d4893f13fa586440888a927161ac44af49fda4be22ac9c484bb122526a605283db07be171cad74513adea144a4afc203126a0f6c4da872b2be1144e4a58951040624d449d8f1b11524e2c33583db127e144c40889b50e560d7cb94451381ea144a1dfc05513620efc4af420380aa0a3c007801f003a17ec00b89b313525b2c1e692dd040526a64d9937106ce015400785fb135205b44af49b380aa182400e81f313630154147800f0bf64b7417749a9850e3c824d1c35f0005257e304801d03e608ca33dc1f30adb19ec23bc231051d1136840908d0576405a119c23304060a3a215c42b173633641c18cc8885710ac1bf96aa88572f3c1c08bbe88330dd452442d186f636a2147c477051e257c1688c8508c62e32168c4770ad6571445392ad051e57845ca8f0308990a3e4af828f085611dc20c85b50ada15acae288a90cd64e2ca6e82d10aee268c64393bb134b1cacc0b49a3883211dcae288a7255a0d3c3af89a90e5609ac22089a3134a16343cb95650fa631ac1b79493171926a62bb841907965142147c28f12bf15b44af8b97083211dc2b595c5116621a41a78367085626a41da836f115622945ca94110e9a53624d4c56d172e106423b856b2b8a0d3c1b3842b116621a41da836f1a7d257e20c836708ee118c215834f12be26cc60789b1135126ce2b68cb7136311dc2da93d511564e2407f93871cc60b44075999692bf1cac20c836708ee10ac1a7856d12be15ac2208c692da9257e20c836708ee118c215834f181e257c4d4d72b18ed257e69f836f0e5611dc2b584770832239e1a796d5088123262b48deb0cbd16de26a851688331064464856d0b6e2e5c23b83f919465d144559389024a604c73148c98ada16dc5cb847707f2328cba288a90cd61714464441988ee15ac20c85af0b8a51bccae82d0883316dc092831111ce1e9c20c839f1bb6257c00880091fbe5c6c966495f8b6e1064c19839f256a307a464d4dd05a11c5607582fe8b6f0a3c21587150b6e051c56c4715851e550c21545b788ee15acae288a7255a3c0c0a38ad4851f0a3c2db96c508ed0a3e2db84770ad62e3407f88fd0e2a0a3ca2e83b88e2b11dc5c685b70ad637a456c847701fe15ac47e83b904ba317c23b8463190a15b464384cd313231f464184df0d0e1c522dbc8c906ea16da464cb8d06e62e22428c30903ad14d62e292a72585106646484190a6a31ac5c59727085514d620c8477024a2e2c29a82d10b8a5afa20cc4770ad6106442848e782ba056c4d187a70695214616885c5119210ac23b856b10a2571c0758139022e0494473837b27d9239e464842b08ee645c5c6485190a211da464c8c9028e550c56b814708ee4b8c56c48c9aa8611dc2b595c5115219aca6e82d10b8a6082429c5d92f2115b62b68853154115b6464842b08ee16d4aac88530ada0b442e28ad9024a0d9cb5f48d781d64b9a464c47710a6175c46b485388ee15ac0a3842b1192214c2b682d10b8a0d7c2da8799088221e43959967172923260a3842b08ee222e2ec97e090a7051c2158853070603ac7f3847690a711dc0a3842b06be50e4c934851a71222acae248078bb20ed23f8c56b0b6a21e2361c7351dad15b62b6842b214611da360c55f0b6251bc4559389097515b628683ad15c514d69ed84778a6a666c2b684770a6a052457444778a6a052429a86c10fe211dc57387f10d861b023ffd27d31aa028c35e96d3185511de2bd85c1001a0524a0487ff333e01f4a2f84768fff2b5c3cc85c1001a49b49788117100604e407597ab15b91fc640385348d8314d436099a08adb15b429a46c18d8210ac29a800d0ffe0b4442897050fe12146b9f95d717191ffe29a81490a0a1fc455086c108565c9c56c47f18a6a1fc4c7084b50ebe05242e085d1024a1e9ca5885ad089e1ffc403c14915411ffe07f96d729ae2b823f8c535029215b457446c1829614d6360956a876f0d7c1db853510bd1b065c9972719020eb436087f1196a303c63947f18d8232d45c980ff08560b241bd938706be4da416883b5183a32cc2bb886110c616142c6938b27125f943da872b302a4b0c64f80eb26aa5eac64d46c18f322e4c21583830cd2671465986c105a11f3e1aa973c8d831b041af956a8eaf427415f91d88d871bf463246c18aee03fca9f842b070630741da85850b1a2184608938b01d619b6961872b275d196e260991d0775172eb9997b712021cac9c494a127c515b60a4856d1541160ece593a48adb666c2eb8c9d18c9) (q (ReplayFast.packedGroup 6 0x574006836f06860e041bb89be845b033451a8a91045a0e044e8422d819a28d41af8a9103e609741d8886127161e646058a8b182203ac116872b275e1614bf8897e84a31cacccb4231932e242a0fdc15b02ae05740fd41f383e6080e09881ca83e707cc0ab815d320e04d4101422db2ca665c53b4203819a28d40ad815705de0a3c63a8a0b2e4e25fa0f9c00d0397056c0ab96f3039505b611681ca819b033402a828f02b6055c17740cd879a0154147816d06c603340ad815d068626fc0ad81592789072e842828e82db0154147836300aa0a3c0ad8157210a0f0c8e840cd80aa0a3c1ab815b02ba4e8a062c86b317616dc0f740a590c64e2442f93a7255a51aca05944c813317d4b07407790be219c956936d32c6050a00fc00f02b6562200bc369051d003e00b800f018a406c0664017801e03142e2801707b6007c45597c70e2a149a00fc65f002d00761e684dc802f003c2e283db018a5f1c29380eb20362a3c9738988801f0a14052801f0292003c00b85c1112601dc2fd860301320314346801d001a18343a083db249a3cbc91e921708460d544fb99c71e41007600e816d0132015414782310d66080a0b6c01d018a412c5214099803e052400f80a509b6317200ec01f014a0f6c1ef816d0132136c240801f001a183406285fb0e82182400e8a2900aa0a3c0f9921722aa082c928409982da02640e5801f014a18241ee86030dba1d2a04cc09902da072e30680c50bf61d045148055135e494204cc01f1da602620b6c5fb08c205b400f860d018a1d0405283db050e28ec12886b109de609c9c790fd2f8a072c8cd42878bf6182400f800d0c1a03143a0801d00aa0a3c4d781f32422453c1048fc284a303145218a3314461a5c51d416d814a007c26d860d018a17ec3a083db247a0a2c922401f818a02941ef816d019a5bd400f8a43146628a43998a711446094446798b70d7a0b32128c16d003e03145218a330e665bd4514860d0bf61d049b98a3a803f0f9412882872dea033400f8bef0e6615a405295c51192229c45489e5274e4e2c1df987d14d660e44fd401f84a2033414385690b6a031405283df05fa12acc5b84b50bb6229c9d383bf003e64cc06685b50ad212ac25a85db11562294454938b2ffe1df41f18a71140e60cc4f343e393ee60cc4f1401f819a003c00f801d002e2a0c6108a7114b90efe1c094ac85fb094414380cd014a1af436a8463059a1ccc4be42cdadea0334062860d0bf61d0405283db247a0b3492289c309ae5b6a166c3db018a18342fd8741247a0a2e2348fc884a3182430182510dba1af4b7a80cd050e118c4c282690ad2571445988ad10d2234cca798a12e6227ec60789e484a3379425580cb04a10a1eb7a80cd018a02941ed8a7f14d2157c1438a95291a58643588269115a48e446983e32e62296c35e84d904a10a1e06680c514fe157cb7a8a69014a0f7cae288a7274e0a1cc5b8a5b326629c2143c0c5014a1af436a8a9d0f320e043e240cd819a252a0b6c16d050e033616680cc850f252c0b6c05502da080cb7a89ae850b0314c994231818a2be454a42038c1a03142fd8741326649420b6c14700aa0a3c30680c50bf61d04052800f0c12007411884d703e6080c14289b114d22fbc143873302da0bf2118c203127608c4062895884632044974893e840702942688c5c82230dbc3e9876b21bd03360628a03151d0266052860d07ba17ec3a580992529031606680c50a0e08c412e8203059a04441458a4b2c6227f4b1e428b840608c406a828587b6119a062c231040602941ed83df07ba13649b580c527e903361df80cd0d7a08c412e828504060b341458111150e298453d85bb0aee1ac44af88f511a61c04b8e84b5098a1944365849914a10efe10182cd051604441ed850d077e144c5288a8714c20f8c35892388a2714341df80cd0d7a080c118825d059a04442d885131496298cb1893f7140222b44cc88d304f626bc38045138abe14341df81110a26552452943bf8462080c16680a5001e0f7c1df4513819a1af4118825d2c3222b446997308a0f0a142898506819b08c410184ab019a3792289c28b02220a1451d8203059a28a451b856b2c3222a49c586b113510efe2be936b018a5c32118c28b050a0efc51b856b0a260a2c0888285077e28ec10182cd145228dc2b5961911524e2c33585bb04620da44d794dd12be28ca289c3bf04060b341428a29051628dc0888a3b04620d3c94089f2877f08c41f283bf02220a2c543856b04060b3453185bb069e51bc459886907760ed41308373051e0da450943bf87ca08c41a78269287e0f94134828b04060b3453083db10190cae406896d17dd08c6304801d077e08c40fb8203077e08d414282cd0516044405285d307be04941f28a2b0f4e13541958a2914c62984b5b897886570f941018111014a0f6c007801f003a005c2899879135a0cac134880c8a270a14283c28b146e25d43608a328657294c53e832b13090efe304801d0cf507ee0fd9073057641f2142c11104060b3430485fb00aa0a3c007801d1366670414283e503e605b41df9079135e4544124911089bb015441c828e8517044410180a5001a13742bd906b0d9612ac3af98db019259a42b64111814a273408885130a0e080c1f28f6901460b341458a3712ea28a41cb85bb098657f4615428b8406) (ReplayFast.packedGroup 6 0x7e49e8495183f24aea45ac8b5051d21ae0fc886a929707e4958417183f205c20b2c165051d215e0fc92dc845308a41474227844e0a3a111c223051d07ae0f5828e844b089414741ed83da0a3a0b5c1f902d50a360fc828c83df07e40f7428385060a3a13ec27d051d07d60fc81f4845f08bc147416782ce0a3a13dc27b051d07a60f4828e846b083c0dcc235051d04fe0dc814710ae052409f488f8e724eba336c361111d04fe5b68b330af62ad41c180ff1296217c43080a5255a4e2c07580f5027e20442c2866c92972cccbf08ab490af06e40a3814916662db45b58ab5076f638c2e588108373052c0a3cb65028e06e21b4c56501ea51820dccdb7134636dc0dc828f06d23604b938bfe86a71ce43da41b99a1236dc5ff837f0372273c6f641b996ca13fc6848db703720d4c5ff837f03f25fbc6fd80ab181e0edc706435396ca36dc1b081f92fde34245888bff09fe252a0dccd811b6e34241a98d811a12217c42b81b917fd252ec8d8dfa928f243c3c8493f847e599a49dc2171f7912261b1800286af150c2ab855530550bf61ab82fc836f12240db870e8a6b1a8c302400f801e14d208cc00f023105d6007817487e7003c1f94089801e0222152c00f054909fe007827e926b003c67e40b7801e02da063c00f018d24be00797609243003ca61491b801e3232489c00f253523e600788f8921f003c60c48d1801e2342394c00f0e51242e00793a891eb003c4dd48e7801e6622467c00f2acd20ee007950e9073003c6a5480b801e5e72403c00f32311eee007992a8f73003c944477d801e59fa0e7c00f039d1dbe0079888830f003c0c3474b801e5c8a365c00f2e591b0e0078c8a8d53003ca814697801e1eea093c00f024d1a0e00786828d23003ca9b468d801e4a9a33dc00f2829196e00793e08c77003c9664611801e4a12306c00f2515182e007876e8c13003c9464605801e1842010c00f0041180e8ad9643040e1ee222fc7510f320d8c36142f785ee117c10e82211e9d17f68f790a5034a3c422fdd19522ea08847c2421f843e3d522dbcbf90276380a289c21d04423d1a283d2b5046513be20b869089bb203cc018bde89a34554818850f2289131691699ce8957531c40544998052065c31d4481923643ca0f1c1e321623d5c11090c883c712040f192128903087410d8fc488bf42ec10d8fb887cb0f947ba81f30a1e448a1f2c201041a24821f1c42311410f7e30397a72dba1d221eed049234e0aec8f943dba2b23e3c0ff9126878708fc45043bfaf2a0f341e58055051e3e8410c916e87473cf4817438dabda5c4a166d6c71c51087e166821f2336084416643578422087c8cd82b922b10bf61668f530572084c7bc42cd9f86084c7c4424daa0e4244ab88f9f05723d1a0fdd0cf04323d620f9d11d1ed9033689991f5041a3e8203cc00f002a34ea00dc75f0ec60e8a00ac0cd003625cc00d80cd002a01e451f88d701fe4e1c517857725861cac2b585b52a8a27c40f989e1290e2914166828706de239a0f9c5b527aa22a49c5872b0ad655144f8815702ba641c607834f2bba291203cc771002a17f439a85b52eae03ac03c401b849a006a03cc15702ba418a00dc1f3002a006c03c82fd13160ddc1c087990b6a0d3c2b5946f088222cc3958869077609740fd828f06d226fa17ec2fd002901e600a801b00f20bf60f9825b869e649a03cc36f059a25bc1b98966803707cc1a780150a76006c03c825b06de0dfc4df82cd82b60574092940680f3096c0ad815d06de0e0c5408a1d182a0494663401b82ba005429d81f3069e056c03c836f07060dfc00d8a1d024a118c1a68a9b0f2e15dc961872b15d5006e00a853b003634fc4df401b802a14ec231801b142d01e600a81f300ef0d3c12d401b8f4e175409284d502ba056c0929407073e07cc1b4828f0f4e01dc00a80cd0c16055c00d83f908be62bc03c424d826207ce00a81f306be15acae288b310d2626c10141f382ae0574c834077802a07cc1af824d142226fc4b782690b6a196cc4c837f30be14044ff80770b1a159c05188f313ea49f44fc424d802a0d7c12682cd06ae0bf41bf838313b90bf61af82fd051e0da400142fd8b6a0bf21abc1250b6a056c0ae8287280e0da41b7828f05fb2064137852f32510b3600a824d024a0d7c0ad815d059a501c1cf972b16210b364eb837f002a0d7c4038a96849b260c00a896706be182c0ad81590c0a09a416686dd32a20da414786b322a24444126924e859b04941af85b502b60574a03836f051715acc94428592de118c50b425bad520ed20f9c0150a7607ca116c1311fc107ce00a835f130615acc8b95c52bc24ed44b588b3130e0dbccad8869060260fc4b04015850a07cc116897f06be056c0ae9727141604943d398b9069a0e7c1b4836f13a227ac14794c904c22a2c1d9894710be218441d938b051e055c0ae8015150a61b435991c10572432200ac75f0fa21af44e8801b002a62bc53780c101563fbc12d828913390a1e3d398b8850b00340ad8157046508b60668931019a052451a41f3819a07cc1168149126107ce11681f30292243a0f9c287050a08b400681f304ba055c0ae83b92a4a0292143c22d0292256a142c22d001a03340ad815d06de0d0c1428a45143a0dd44c5428582b60574116800d06de0d0c066828513e20e344e2428582b6)))) (q (q (ReplayFast.packedGroup 6 0x25d60e989749347650481d4975916e1eca4b2c13104611ece3d9896500ee3104c7d8c3092cb2dfcc7d8b769233032c0a64819977e575c5eb42318462426440c91c291bf1c0c1d2888fa45642d415c91b690a748ac85a82c320a920e685e92450586416240cc2c3208506260c48d1a858b00346ac8d2b058a36ba3d9c00d170201dc62144ff801a2fc403b8d9c86a70034559807716610d3689482b720610ce6ce980771c550b4689791ed041a3e6a03bd72700ed098616a8838836f0d3cb1d413d90be218495693a727164e84902407785a20d3c09e81b704c20ce403b885306de0d346a184630f4e547c6a0434d84c201dc1bf834f10a60ce46078d0686731b04130c2d1001a0d3c19c8d3d198603fc07a8565002e0984a2b4339981e0ce40069847001a0d3cbf883b50b0a163443080a5271603d453c8a7506a50ce6006973f1c0909be2db8bee836f04f400681b7067209bc60797be84df04f419c826f036e0054006834f01fe5fc41da85850b1a2184431938b27120d34a6487b5151a2a243958739002e171452698171c1e22543b7855d1bde0fdcc60810e869b15dc1a783b510c24e2cbf8858d0b0a259219cc26f036e0b441d6800d069e27b44f483392fe253241da85851a8e218427f938b111e352219cc00d277909be0db800d069e051c13780ff002e4ef440c426f802e00340db8147069e03fc1378c0f103224641c187351c1d09be00b800d036e051cc118861271617142bb813130ee4f620dbc34f00ee214c1bf89bd116621a413781b7002e608c68741b784de0d3c4de88b310d20eec12e88a9271616d459c806325ce03ac231885305a20d346a78577002e171496183032fda1cac61787b30d0e076410981d3036e0ce21a6c26f08c60d3c4de88b310d20eec12e85b51672018c03b837f10a6005c2e297ed1a2215dc1819447185109be4de88a7110a4b9c075846300ee0dfc1b785050baa1e9c137951f198a60ccc1c86bd0d9e33fc00b81250b8a1354094844f069a5bfc150928319e109be1a789bd116621a41dd82d1181e2c441378016909f15dcc0b44ff8b8a049400b8c0f12e904f642788df027a13fc03b837f134633541bf8ccc934726f4454938b25ce03ac231807706fe0d3c3d9872b258615dc66b44ff827a237c427834f13460e142b586c10a02334209ec8df109e01dc1bf8cd5069e15ac03b837f10a61b0407f83ad05a2118c4de92e7116603ac43483bb19ae3344454938b114e4ab400a834f28825b749ee83e10e56652422087b30b1a16243cb86f90dee04f40518ccb115621dc453888506de5bfc213840509fe54046bb87d91a2d13fe39e9025199e13fc3488b2691bf213c006834f028e03fc9c38d7911be5fc41da94c90b0a163443088631b065f949c593890d621ed46b6872b27ba4d5407599311ac5237e00697d4909f213c1d6800d134a5f2c46f49a5909e0eb4215807691bf00341a78d85141228344cd484f909e003446f8d832faa532246fc84f08c6593403b484f8ebe0054427973f11be15dcc5a999f12160dbc03b800d069e334c61a97f1310216142c68861271625964d287b491bf00341a78d7919a215ac07f837f2b49213e16883ad001a346c42786c11a31213e00a875f3062165c98c97ac85a326dc9c989d711be005c08182c9075a00349b48d83270e1d7c6bc82d1109e051a168c9dd001a237c00b8103270e35e49b48d8306f600541a797f1076a161443197e505a24e24358872b1ada4f744b280eb2f56358a4eec00d11be005c590484fb16a0e8442749d79c02237c00b800d136e4e4c6c249b7869e5caa46fc34f2e56237a4bac577002a17544ba9509302a1b4434648df91be26dc1d688cb02060dec164800d069e0ea49c38e011a1a0984c8d8e051bfe14142e285770606174caba907891bf275c4db83ad119617544ba913f315e1b444db83ad119604941bd8015026a04c44ee88df001a0d3c68089d11be927762bb868d2585237e39d88de93af040c1bd800d069e20640a349b7a6d200344db8e011c1d26de9b4810306f600344db97eb1bdd26de006837b02060d3c40c8147075a25d4465812526d2171c4db8dfd1a162746130991a939f65e424341f587be07d2074c0e9004127164de93b3307d25c607c89709387185431c819f0cc926fec0885e49377460487182492241132e265812889673dd48cd820d1f110f6e88b83db041a3de21f2c3e5096526ce48783ea9363186421187aa935f3e4479f82bb1f9126b681d915f057646824d4d25f0e765cd24d1c6c11af50a3e6cf97551b7907e6bec828e836f07e40db450783f2141a2f1c1f90bc503160fc80c4933b07e4b3240f381e60a3a475c8eb051d05d60ba828e87e70fcc147408981120a3a181c1f906050a96152828e86630cc414741d183a20a3a12fc25f051d26665ab828e80ab0154147436d83f20db20b4c1f902d119f60fc867c83cf079c147499783f240f2489c913051d2636c8f828e931707e455842f183f20bc24c4c1f92761261e0fc93e4930b07e4845412983f204a24c1c1f92a8d26060fc98a492ff07e496a451b83f2146a4bec1f9325925e60fc92f692ef07e4827497583f24f224b9c1f92c8d25be0fc98ba92db07e4aae496bb12a0a3a294c1f90a51259ead1828e92c331d4147495fafce0a3a4adc1f929791de60fc877892b3) (q (ReplayFast.packedGroup 6 0x112c27181a90c661424285854b148665e43a48967267a0ab44d689b71d55290e282804500864e1251dc0430a0a53fc2d2850b01f6546221ac435090924fe2a4853f09ca5f4a139d9852b860a52022ca3b008a09cc50b893e84e728fc20b85090a16164c5249019044e396c4b082ad1486291c1398a44949328fc88440458a7e1524224862d088a28fc51d8a4910ae25fc022893e9493164c2d28a3f027214fc2a484490c5a105c28485050a16258411382ad0e92396c5218a450c3e291c0439938948f388471782bb1c49291671c8ea3057639b2521ce931c6e0aec7354a3f8a0a142cbd74a3b8a0a142cbd785490a7e28ec22484450e1625f40df805501aa0a52139c08704e528ee2d2859328ca04e251bc1bf0f250f8e1f182630a6928ce0a8815302aa4342505ce4b1c9a16b24ffc85700a925ae4da80fa843742cc7d7821b23f51bbe37a86ef12d527ce8e5820d1f25273ecbc8054936310944f991dc935725b44e7497392e616b24c2cfb90412451a4b7c96f1ee208848a5496f841608247de45138a26426a4b5cfc1241e086c86245138a263e7410d909e92a7082c7e241ef92da25bc9a481ee928f65ec0b5800b26590d968bd83651f15250638582348daf1b5c3eb48af8ebe17042bd88af0f761e4a490c90b212e17dc31887090e7124760f78123130a38642e080c50271246e2e2868c92271b54ca544958daa137cca5445188a212e41bf80ab1416050cb1085390929240e2d98b48833b0674a9d42058f4a27fa08ac20502290d5e2a7835686730efc19c48d5802a251a1efc5f707bd0cc613e833083a309f40e847838ebe26aa39cd0ad02d914d601589b086831c9c1a0415b82b614d22f1c5e3044d1c1e177822e82bb0574390860482b3056448d46ff802a4aca149d6770525068e10081a2808f067402345cb8eca1e0a127c707049d16fec4f8912881f53fc11a436bb28e30aa0eec6d3081d04f61b58149139a1e64101813d15ea2ab43868b46827b05241b589cd0b8250243b881dd0f3216ec2df85cb12062abc4a089430279172e2df8aa3123e247409e45bf8706634a1b5c149040616fc1b58ab68b7f0edc551996915590dae1b585bb0706255c4a9813c8b07097411a457996b25b6455b44e78b7a0034ab1978725b2083c079436b94ce29945fa82b586be1bfa0eec203056a27345558799167603fc0ee8af2856b2fac52a8a591b920e0c39c42038292139c1018adb1021080e0a58203029215e459b9555166a1d44653420382920ad4aaa836b04060d844ab89530dfe2ada1b5c2b504061d441b08df72e1d0ad610185792aaa2dbc55c972f164e049407f83610ae216fc0068735270e20442b9830311aa03aca2b82ff1e9261fa101c5792aaa139c0068149039a120c15a80eb0082382413e82030372057c989858315722dbcafd835f0e6a0daa2c1c0eb0b062adc052c3830149160e07585bf001a5294b5388110ae6172c07b8583154e2a940448a4d1241235600685bf0271231e1af82c6814b0294bf0470d81fe07722bcc8d50a8a139c56d85bf2812003415a85790e1a4b3c9fc85a70a0e1f42386c4e70b7e502456d92d7090515e6241827d25ae06e2186d15325ae25aa15ac8d50af215cc2a2814b2aaa139c00698f31c12231c0e685a708aa120c020832125ae424c20082330e1a17d40fb86e5181e1f4c1869855056928be4a8848286830d0480a4a2b9e2e3cbc3d78f2c809f013c00f47398b7604f63cc835f0e7204f4bf04a2982ca06e2207c40f0ce2538250fcfb9042e3e0a50ec52900122872084c529001265e43bc863107be19843bc997914261c840844a139c225b74bae482d916220b43f7804b084601aa28dd0e307c646521edd6671ec10426084851b07b60c8ccbc851b223a0f540aa8979143e070c0d581930a5200ec01187790746448477f90e3232a036c0438423009618e430c8a130fc6193414e88b103c2227a084ca2304320422511cf7704023f120fac529001265e43bc863106ce07d250fc5290012178450ed9790ef218c41ef8660927f389c72f8e7683e708040fd81f31ed63dc449f8eb0942725e40c98529007665e428d8eff2316438c8ca804b292a108c32645358c7a14d228dc52900763acc3bc8f37004600244bc99791f020f547c3861f0a36181c38c87211ef2055406d8f7b038606ac7c28f5b1426012c31c86611ec61a6c0ef948e8a37146c2e28e10942f0704cbb4a13a0d265e475996671f0128466ae8d5908c62efa350c49d0d41277e4b6848489970ccc26548c188d600043fb87fb11821f944ef4a0ba55a229c40b88892f1a14aca514a0782e63a3a501c0cf045d28061248e6093ff175434f950893f71b8ca0246f393f61bcc37c924e93f74904376924293f3203c42949f78032004c06049f1a16a27c49104189801a062203dc41700f527d618286870611207640e965893e7108c20f8f0c93e343fc24f8fb0836f03d40db49ed802e0e9a02fc05f2c0927ae1d090df0c1d27a685588f693cf16ec9c1480f88561374407837300ee2eaa226c44d13ce40cc15c903893cf0adc84a49e5a63e3a424f1d0c320ba0b0c92647f98ff249524f0d07f20620b0c8aa407585ae01d24eed22d1cde392c15c8eaa92c74c7c1d38e908f67258c3d949d7806264f498349b79c0e64d413487350e7634124d2c5d33091) (ReplayFast.packedGroup 6 0x3f603c857b0c62179c00a800d01fa1a4424e85cb0ad903f603c857b05c20a5c2f3814900fa003407e84f90ada1d7c3c990690c621a8c04997470dbe06f43a499030fb6547a07ec6bd00f215ec3af863102be179c25a814b02921cac00a807d001a17542b686a313565d1c36f87490c8e26cc07e81e701d6147c2cc8487089e043c67a8aa929ae2cb2087c52506be0b1c423884b110a4d34087852b0ade124c59d42e180f218c414b857b0bce005403e800d119e0b8433a892f0ada0abc24e81bc85c301e431880150f0a15ec2f3807d0ebe003492c897908ee180449788e3055e0ff493f429780f24064006823484a30d7c1ac8d5083eb03fc0808aa4836b094439c4079829201e20b6c889093501e6b83885d002a1d7c00681b500f2070c33a86810602233c32d892f04a21aa40fa8e7f054e0064394816c84a31a8c0b641f5802a217403c8681119e5c1c0e181b5001a1aa473f833702d901e60da81f510ba01f43af857b04a2542417092fd26e2303c2fb85f900f109460da81f510ba01f400687a70f4a09442bd87a50f4e168c0da81f52e0e217403e800d0baa0f1414b42e180fa0034a8492fd094617dc39c42978e720e843168d1c84a3425c2518738836b5c1c42e807d036907d6b83885d002a01f433f868b119e4ca43af807d10ba19fc33980150efa233c49781f5001a15b20fad2910e5202343f4407d8b826384101980b001a175400a87bb10ba01f43d38d3f024a303c89f86cf0e12578c998834b2bee406411a407d801a170400a88af0af663843dd885d029624841d0999f05ba07d448e82510292502403e836f301602f439582030dce1dc41a2825d0e125424a0282e12fae004407584150c6a0d4c1b582971d5e3afc760849f1d910dae1af8cf486a701f41a9836b0762218442482c7071e3b8c0cc8f14871f10ec1ff436b80fa02f467a98571d890d4e1a9885f076233d45bc8c3f187a0dac61d4353a55a2a7c7248ac0868b00342e08015115e15ecc7087bb10ba052c49083a1333e0b740fa891d04a20524a04807d116e2b0c54f972715810a5e1af985684a3088c92c860711d507d6006856d0b82638400a87bb10ba003438495090f464964119401d803a07d400b836702620a5c3cc845f04a22cd214bc1f5003a04c409a856b002e0d3c3cc89bd33b2110445988110e5621a429383bb32f254ca00ec01d0f320a5a00ec345164a00741a281f50fe22c5a1a2c01d03ea0d141a987512df50d4e1a781f52a462cd21a2c7a1052f04c4128c1f5069e15accec844104a2204200ec055052e20442e283450aee0c0c00e434583ea0d1418b81f508be2ada1a2c1f508be2c9214bc79903ea0d3c1a241f583ea01541a941f5801a07d4590836706a507d60068131069e0c4446583cb07820f3455996eb071e23c414b95cb2c4e2d9cae6971103ea4fc20c5c6a30e1d01fe1db89250316257403f89110ad6172428183d72b8a4b8c453892d09da255c9b8850912650ede0c5895d00fe24442b5850307b216d4ae288a72a62303c496418b923e062c4a1891100fe15ac2e4850307ae0e5cac288272aee5b5448287c50d7a106c1db8dde8837253c03f856b0bde0f542f583d707b2028ca179431127224f426185b32e8a22a4455888110ee11d42398427085201a433188bf0fea1ae4491418b922210d403f89110ad6172428183d707b214c449c818b110a0edc24d418b922203fc03f856b1212200c453974524be177c49e818b10210ede07f92ad11321efc61542ad86e64ed203fc9110e8224cc03f895d0f320e0c15689433242247a156c741126601fc4ae83830976253c4a483b701fe38d449e85bb0d620ab4bf243b780fe257425d894f0e8224cc4a483d507b212d4267893d0b761ac4239887f274e106c48f407f8976253c1db89571292638407f84b500fe133c2928943127213844968145123d13863af83d90f4e535c21ac0ab123d01fe4a48741126603fc1db89570b8263843af84bb129e00342e883d5127a01fc3588ea5247224b421a94d9296253fcafb823289770edc4ab89490e8224cc2e0890907aa080c09e89cd281224f44ae89431272244445780ff0d7e2454180850912490ede4a483b7129e080c49e813b12210ede2b883d5076e20442dc87330a22225c3f384bb12210ede2708755124a1d341db895d0e8224cc4a485c112120f541eb83d90a0a2444b93813b125a24f409287a730662dc449a86bd128624e439a84bf0926505c44344e192920f5460d88110ae2140c1eb8adb1222173c07f813b0ef624f432c84e112710ede3a0893312920edc488474182962522284c103055a4da44ab972b129256c4700881112ba10d49c9892c886b638425a875f0ba20f6409287a709aa542448f849d2b2e250a156c36306be0154499427381aa677a022c435008a06ec13940458a0a0114a7f843525de07040218fab0b261684cbc95c3127e06ac31985090e92290c4ff850b1476259c11382ad1cb629143a087711bc21414408873b1c36394c74e8237009606723a0c5050e8226dc7334435808a10d49774273808a254402a850529fe16842c982728e83142428287411d5510d602285050c66142421a854b0e92000c88c8ea48a9765e411444358a96141402294ff086a468c0eb44358b42164c21a454b808a273c282804529fe152429f81af035a))) (q (ReplayFast.packedGroup 6 0x149c01a832d06520f7450b8169016e0f740c981c30356080401681fb1e56491c887923703e64892100d05b20ae414c767902908460f0a0fdc02d057646e48de90eb236a3c140f9c23f105902de8cd90370576456201ac8cb32f204240af803503e6447405b83a304c6587c1939169142e0f1477f89bb079a146a05bd979223a0424465803509660f9410688b9205a21b415d92f3222e178450b83c51dda07ec05b897f128e447c164817e816f285c7769979223a188c0c981c3223e1cd405b41f3821200d4259997907ca3e1c7b18f371f02262c15d8f790bc20c9c50b83c51efe3acc7ad82491be60f347c24035b2f204241ca81f31e7a0804b158fb3064e00d47d785e10472285c75c83c51ebe066c4168fbd079b070c4bf43c585ae06ac4a341f382120e54cbc8f731eea3cd415d8f650bc20c9c50b83c512fe251c16b81f2878b070c0d581f2872b07fc10c83c4860716b450582c31c7509ce1818273079a04d446581310c060cb47388231072a55d20f3c1e703bd0c0ecbc83cd001a09cc24180d5029909ce1e68135026209cc1ec84ff0672232c1a7905f13522fbc2bb830307ad0f6627f839900ee2fcc4ea8bf484e70ce41e688cb026209cc82f84670a960f5e8648603065a1f1a1e0c3cd119502de2118639016e199a131d14f20f665e48a18623078240bc1e2898104c6195a1e2d14f078204c48174263b2f2450c50b82631de10f06cbc91430c460aec8989127142e3bc4131897f128e452c16482d70c2e435c4368639033e4bccb3e42638062064c0e181ab0376452c86b9121084618e441680b704c619921dbc87111710ec6379919d233e1bac8c943958b42311cc5842f1835662720f7d4f5090e13f422b982e826f144c83a8e791cee0bc48f881372aea07ba178c32d13062564178438f86520cb4265436b86de1f6486f4353868216b2170c1ad2d690b46582814d011e040403c8b350eaa2aa4a008b17011e01e459a85710e6a175c3bb8c6d11ba080c9c58b3330da4a944b34119b05a1c3a076c3590ad609acae2872b1156665c9c499aa811f053408c8811108a0b444e68b33011e2cac3588b370f3203b208cc84505a22734599808f16561ac42dd8b370f3224c45548353160a1d8c57883971b364d3c40188ed120a27643d89367058230aca2680a30ade2ca43f4811885a30b84596408f84062ccc59b808f15520dac168946a86d72aa4b928b36811f2aa459b9725040621145548b3301fe170459b808f01460b440a1408f823a2c5c08b857b04060b845968931296e4a542ab8549011e23e21a9caa9166e1e649ca83951912161c05183530ffe4a5459484050ade17321a9caa9166e4e542c28cfb16550b861708aa886170c049d642e1966e1e643868af085a3206c48394ec85632534b5d99e8853b0e646ce429b9f7e3d5c0cc8f60843b143c5f7421b84360a6c110821d1e950a6e23e90a6852f16c41854295a18641bc0cf8eda847715dc05cc78b01721e320f3c9af041a49440f0d1c10576417a0efd12920620aec8aa4171803a2cda0a9c5c513390546006801d16d103f643d8dba810b41d416885e101fa021443a946502a23d9c1058f9282a30834110912a810b03f40b885e120ea0544042820d21a606a40b585f5257e0a447ed40859eba06a40b5808532f5054607e817100560f5430a907502a218e4025966702a605fc16481e11ece082c34d824903be3e4c7ca894b03ce3e320f0c0fd02e2012c0cf84230056593ca6a41718bc241d40b8820d044244b42a5912a82e3178483a8f971ece152c10589f282a720bc451882910de108cc3886b5138503f62f0907522623e741048087239651942a5887523c2108c01283d50c3203f48f99323032606a4878804b0c9a012c31c815302fe22c416481e102e2469c0f3c29b053a523a07ec2092396152c8f086190e5603f44c0816b32f641241ee85f5000e185c4a3886d05924bcc0bf818d21e103f621183d502a6064c0d490f10c7202dc33387370e5e1f5443692f30be6078445840b78846230c3f785e480fb17e4ae44079829602dc03c801500fa1d7c2bd800d0b82638411d962f1126079c93b87930d2e62c404580fd0db212740de93fd0465079e11d829503ce0d4a14ac0b700fa052414a830114e508ee03c807d04760a5c158829700fa0262158d7470e910a5e11d80790ebe1f5cc4795090f461e943a485f5052e0e8213ccd572b62344a11dc5c10af602dc0a4801500fa1d7c98c823b125e0d4c170423b8af61754006807d002a01e42e0875f016e052414a810f076e09e498c85ff0c8e26cc9ab83010326677cc7094210a0a143412e872b07820f14a8f836f071e08ec075851f08c20ac467a836b0762218442482c72a7a47fa158c3d71ffa3f341588ff087af54f47e743c58f4e5f5c371801129010f062bd800d00fa1d7c05b8149052a043c11943b7a52208ca1c7c5d50f9a0e84092834b12ce57da1a9c07d029202dc14a8301068b1d7c36b42e195a20a5214bc0b70292005403e82950dbe0c0493b892e83cf01e400a875f0b7a4c6439e8690821f06ec51b40b78b82003405b823481fb54242d38149002a01f43af857b24ee1e4c473892f0c82407205bc57b0bce052403c801500fa1d7c006863105c21e4c07e9509125e169c2d587a30f4a1d2492c81ab016e1d6c243851f2a31) (q (ReplayFast.packedGroup 6 0x5408c41ef83de005c02a825f074208ea12fc5c50ebe4c6436680150e0e074c12f982d0d224a3a12fc75f002e01541d087d6847708a40e181c10356064c00b822700aa437c18492272442461487f8f190ee21bdcb0085e883df015400e830881db083c29491bf056e430a00ec9ed002e17142bb86cd0ee2141400e876301e21e4c3c5925913ca203c5b089f10dce15dc00e87630f161e4c00b80f101da08942e286cd24b2005491392211d221bd4374921b245250840f7860f01ce0b642a541ef802a233407c88ef0dc25c54361401d802e17142bb86cd002a0034154823b244e48848db801d0dce1bd437b921b230a08a485a91db0c1e0ae418280f701f248ac0e3827b0a3e07ba00ec017001a0d3c00e814716220e2460999171b0d007611d85770ee2007413e82290a5508ee00b870281db007400b85770ee200341a789ed0476064c0788703244e48848c286150dee3ec446080ec8477171436692590476005c282812d0e0e405425d84d48477007400b85c50aee1b342a88ea11d4e39a43c9878b26321bdccdb8e9102620e9416a98d106024bbc738401d802e258c366823b0e1e005c2e285050a9a007492c8706803b1c3c36685050b8a005c2a68577333e263438b8131002e171412f801c84771c3c38b80170b8a15dc3668505002a1e2c11d99970aa204bc34f88d10f5a059c81284d507861a8212fc57704be13ac44e454da02a3faa2a5c3eb0c8e1a32294d901233a1ba437b919e899f39bc72582b71c7511a616a8230847b065c88a421b807e3eaa107d05f20c21ba482e40bb81762c420c5c1490af6083c0a5828d333e062c03c800d075208f410d420f83160034107418b8af6052c0c5897f08d1062e4cb857b00f21a1c26781bb0a5250ec0c585f70e2e1c3c26d86e4831715ec3438997099e06ec294878b002a0034487818b0ad914a64cb800d121a14a400486610ad9133e3438a0f0c6254e2234c9790171106e3ab91c486cb05541b2420b8c4e2614110820b1edd0bee18298f508d105c600b8367051a303c12e8763026204d406a817105f50ca62a7841a85f70d9c00b834f05f64bbc0a98a2f08ce13fc5f796c9099d0bee00b8e4d1c96152a0b8c125002e057c301832d066a0ca44b681711ce208c42d682fb0cfa62c22a5d5750c0514f614187168a57281c4f84199852a3b8429582b703324172109cf610a22084a295cee1056e409c0d28ecc8a375ecc1e141d593c60a540ea82c3034a3b42289d06f05864452288cfc50dee3efa284d1510dee4532281d2390dee48d227ed22b236e0aec82a44fbaa3e165c3af9319119e0cf227cc86b12e513b636284fa89c3085475c43e9842e088475940b7821202dc1f485e0899f16d426788a927a9133e335938b099e1ae421a44cf8b6a0d3c4d498691b6911ce2da93d5115219aca6e847319bd132e39e9996855b01dc156800d2bae1cec9bd8bc8897755d435343e7b27e0f9c37b86ed243d0f9e1f3921c896715dc63c44a3921a07da24fc73d0e7e1b2c0f6860489370094ca64493970601dc622447d896a03444ba4353a45a0d4a23ad2ef313a5e0c50980072f3511b645a81f6855b003423682ad07ae01dc5fc42ad8ad611cc40c82ad178d11ce03b8b1f1aad11b65d1807719bd11a686f904688bf092c7304429885201dc432423f860e11a48ab91e0810b05a404241718a9a154caba4151847e20f200ec17102a2007459399171629113e1a78b98889b5fd43e2443ba2c63fe48ea965321dd03b60a38b11107e02ec0768d5a886b53745f744299ab6575c6d8441b8aee191c00744158ad2197c9b788a7115622cc2c48885114a21a43bb83bb29d60ed2202d31719c2190c6ac43899ab60e246df43ff9aae318c6da43e9865a178a1f3c6f124450f9664c80772d262dda056d6490b0a02b21f1c73528d10f7609895692b9a18a497243dba45a087c1c697b10e4e0b34976438d871a56021ecc62b26290f5e0068d592bae36ba1c6c2c307190f36303801903ed0f169a881f687874a8c117405f80be156a193c3a7101e39d2174c087064d039617480e48747009404b40b787ba02dc10c903483f707ec84140b7816e3ce21cac5c7090d0c9e23789d685fb0e7cc198a4d02b6307a015c6150dee18e40158423138622f445f92f310de59f41f383e9020211b4a69415584ba54cc19c8a231f8a055410b8fc71f5a256c8bb81091e623ec4cbc832705fa09147db88570c5a3efc7d08a1703560f6c75d433984ba086410a81ff242645440849251067200fcc4581e086730864cbc923910ae65ec316924923ea285c0d58f2d07c644420aad53304ba288c7e286ed0d32085c7d6810932f23f247db861d07aa0c9c0c982fd10ae17e4316971f1f7e3e4431b81550e363e8464885f303821cdc43687d51d750bf601f82fc864f65ec4c082fdb11626ba131c2d52ce1084e79896531f7d08462e28fea840314f461e41fb928a08441098f9c806b00d4139883483e700d413981f303f6232c1778131065a11320fdc1f3006a09cc1e5950705de04c40fd41f3826200d413981f305de07ee01a832d2b06232a0f9c21f05fa3d1415d97130432408201ac3bf006902de7cf82bb1f1900d6cbc82730212232c09881350a4e00d419689af04e604c4084813532f2149c01a80b713560ce205bc8cb04e604c4084813532f2) (ReplayFast.packedGroup 6 0x1541a781bd03a202fc0f88da10ad64a020f8c1f10d4e0e520f8c0b700aa07445208a3d0f3e16d41138225069e0f841f68d952c7a159c45488ab26164e2c43b86af0d561ed439881f10dee195432e8f8b211e17cc40e41f1884e101c59a84d31b5502fe8c992410de61bdccdd923f090618f405f41d1896a131c2608da126fa36aa0ded5e101d906de0c480e701da020405b8055001a36f41478d5b0ad2635c2da88f726da176c25a937d09060fb4b03418981ce03b404080b7044e089402a8745326a49440978dbd2bc2356a097d0cd0c423f248d086f70dda1be49269253248a59a480980830422064cbda963681cf03b405b805501ce11cc40c40e78036020405b805501ce007405b822500aa0624097880f230906262e28505016e089c02a86a712c64434c74880f25da1314307412f816e015412a880f2452489c80386ed048e338a073c5c50a0a006c05b85d52a3e16ac10f80e681db02ec00d8081016e089402a8015001a34ac1eb85c501da1d8c2bb9319025e233c078826708064612097c0b700aa00346ac8081028e006c11281db069e36ec5ec811d2f96378c8c2922710b21bb447f844c81db02dc02a800d1b7203b46dd84050cd103b605b8055001a36e439a83d7017634ac00d876b0fa62f6409d84ff0b320fdca908403245502ee00d80b700aa04bc05d834f32ca113c3cb951e817704bc05d82c9003602dc02a80ed07fd04be1648081016e089c112805506120f741d291f522de47bcc7a86f7235a0a646ad40bb8592006c05d80edac12039e09880e681770b2400d80b700aa007438191db0f0a213a00dc0b700aa006c07680bb058a0dbc0978d5732c22062097c01b016e015407680bb2b620b146948d130abe06da05dc36f003603b405d825b031102ee05b805501020dbc00d80ed0176076c006834f025e06f46bc8299063e2164680886130b506f61b7834f06d104be1b7825a817700341a78147162202ecc8b851481db006c05b82270262046448680ed047657342fc846c81db02dc113813101da089416a820481db02dc113801b0e8a03b4098811988d255a2076c01b0e8a02dc11383a5026208c415383cd0efd039e05b8227044a081200dc0b700aa0e9c098801a812314a492592490dda465a00dc081001a02dc02a80910a0a1714b4086a7037a27242d5821f0f46443400d836f044e08941a782312b7e03b43a1862f0a8615d40a383952a3a370c41f828e812302dc28285c500aa5a0435381bd139216ac10f83a1280a276c00d8081044e089400a857701e24c643c9841d0cb60b7c4958253116e124c09880ec803702dc02a96810d4e17142828227044a024400d81d1037a1f442d5821f02620812048c0b7044e0f7402a830f074e02dc11383dd00aa020418482d50d4e17142828015037a5014c0281ed0f461a0c9348964810302dc113822500aa005407381f10a0a171408c812f0baa098c1e180810f9a1c3c3a5830e810304bc05b81f10a0a17542e280e70232098c048821f011a0204373801503e6242a116c03111724b0404b41f3826207ca108c02f0ff107ce30980b7044e089402a82311346097c307862f061e3ccc0c980970fee4b1c41088432cb209d41228fce825f0844090812f03e5084605b822703a2039c02a81f10a0a17144b1880f216a1a9c26a821f2f4646dc15c922a83a302dc02a83a6823307c428280e7016e089c112805507ba1c3c08c82110baa0c9a08cc0b7044a039c11383dd0e1e1b8c04881f10b8a14142ce821f02325e8c8ae4119816e0894073822707ba1c3c0f885c50a0a1a9c02a85cb037a046411681312b7e5c440e882fa845b02dc113822c84c702dc02a86e3280a0c220fdd70b321a1f4a0f8c0e70e8a07ec09a824d016e089c4ee81f11d06087a126c091078907c605b822713ba1a9c02a81f1043e1674062421f8d4e0d4c58c85ad0f4622d20f8d3432f620b5439381f083f702dc11380e70e8a2592073c13101cd07c64f285ac81cf02dc113822500aa07c428285c5332e132c39f80e72b9a1e1408c801c81cf02dc02a80e7116a2c64b4d89e483e302dc113822500aa07ec38781f10cf208ec3c2823104c627e20fdc6e30d4e02dc113822503f604d410285cb116907ee371801903e702dc1138055074e203c42992b70c1d07c605b8225002a05a6403870e818b3ab450582c31c7902de05b81f3143a25b405b833506660cb41c984d5121a198428b84cf026a0e3a05bc3c1016e042441a40b7816e05a446540b7816e0d9c43580c507961e3419c83db049903161e580c506ce21acc7a89890e42039c4bb9015059a1232062c10906ce07ec711812f018902de05b83672f4e07c205bc131079602dc1c6821e8673261c05b41f386ce05a609883c7044e05a4214832d067226b423e828903e511f6006814c88530cb44d743c7865a25921d2d15d2ad20cb49a14389aebe0b42102c01700aa27ac11781352b9a08c43c284cf1ce2005c02a8205003a146c2514205ab9a0c041188787099e39c402a8b61025a133c09a8205002e57341188301045e268c12f87851ce207dc1e1871f07121cfc08c800d00aa268c1338e71099e0f0c3cb82310e560d3c575438980aa00340a680170e9211f4309862f0e2e1ecc133842909920f1c281425f9f223d5c15b8f3e84775734c1d956883df01540f783088233))))) (q (q (q (ReplayFast.packedGroup 6 0x39c11c99cc8017009c09880cd001a08a439580330036002c7798ed11d763bac7968109005a653423088c52efa53fa005c0270262033400682290e56006c005819325de02fc0cd91251f16467440681090935002e013813502620334006872b002e006c0408fab0386002cb0a8043017e04640ef84d105aa65ac0fd8c331882314c1bb91408233012c01382c90262033400682290e56005c084817910521fd407389af05aa65ac0fd83e51f6104261248237135a0b548c240bf80364364888902b1ec20ba4880408184521cac00d80812e9a118405f90d921ce44447b0910b0c3a1a6c07386f730f502fe164872b017e0314084882905aa1fd407389ae817f012c164801b224a14240ef82d502a24502040c2c90452006c05f804b01020b5408491250a12580441e41098096031441487f51066039411b80e71f8a3efc39a819c81cf021c1d140e59f1646748c2808704925ac2062c04b02f205fc11b9196810302fc114872b0036077c0f089af135a0094040823708c26532013c131019a0034114872b0066006c182819302ca059c0e181ab03de02fc01381df03c226bc4d68087335a20dc96383a3013f00cc76882bb1e0d009e09880bf025a04d411480170066006c91682a705521c9c0138ef31e023b4475d8f2d046e00b4062994d29fe2312013c131017e08a400d809f22a240c48928509229a187401387ab0a6a105c2009144813f04c405f804b0452027c7e28fbf1f16144430e82370e6a655a04fc131017e012c096813504520094043808108c2031404f9249233a1fdc31c82372cd90206114872b29fe020419540c588c22dc4ca68237049627dc7f740bf845200cc00d90d921ce3bac888902b1ec2442c30e869b0dee009c043809701021feca7f87e5269500363958131046203bc00680bb83620b5c182400d8e56033407781310462006c4f080bb002e2774019800d018a039c05f885301ca0b2416c82db021207540cb8e4d1eae4324012994d08c211bc23590b710724a4c3858e728213012c0bc8829103e20cc08486252cb904267ab96b32191039600b830504f60e2205fc0ef026208c40968135002e277400681190efe039418286010e4a1c9c13d827d017e0eac3e8974705260ef424e9475056620e2073c0ef00361cac09889e10492092c429808b1f960b0c7e740cd802e232a062c513205502160f784610592047c00040818e5600cc0408623010a3aec7b08fbf0a2214d2042c033010e00c404b87f70fda04bc79692492222108c2f240819e3a44047db9239006b0094cd680872669005e01a8017003604c48188f3f041a417a01ac017006a020408480ee8103005c1b3801b01020a3407381bb019902060a980350e8a005c1b3801b010225e40b88305214a44cc10381368103005c1448272806b03ac00b836700360314301808112fa003401a814d0512251c0428171061d054e0758017003617140a9852732f2180a0a9c017006a1b9c01980e732f2054c08481a9037625f478890f323c614d48f740e781ce005a0aacf2d2472492429a9110823f325c0bf40ed810e009499a9022818b006c0f340bf818a16b41818eaa817700cc76d8ed105863cba019c03301763e82019c131017602fc07680330076632450b80b720d217e44d7830f0172005ccbe96608067006c30180bb0262097c79f8f5705863f2401980ed017e03bc390877f1f623d5c00d8f77060a65bc16482d71f7e3d8414d8639293e09240bd40ef80361c1a076c01b00aa0f2450b82ee817f006c0e381c10e0d02ee05d8055017e11f205dc0bb01cf006c30140bf8176006c3018a028177519401d98c9010203b4981978325de184c07380870176047c05f80ef01a2119a08fc087249248e408f80d1248104be23780ee817f46848c6873b045902ee076803b2f0651940408055319202ec27b80b8817751940408055017602fa077c69b00021fdc3fd88710fca1aec28186f710564932073c03b01da4bbcbc194650102006c8a880e722aa451400087f70e760eda076d465038202fa073c01b22a21184235846f229259548a240bf803645bc89981ff045e47d401d98c923de1bdc05f930325de17d48f188d9046e5a8c87940bfa3ea185437b869b032606b48798639008e068c20b846125b25c6205dc1c1061d02de0e0872c8103006c03bc155233a0c8c7c5401b816e005c05d801b010202dc02a80e7017e01dc40780b7044e08948c28fb1244e42d413886b101dd01de03b8bcb2dbe301a05fc0bf01ce02ec03b801b010203b45e5812f03125784602412f802a1cd439d8c0509f62fea076c01b017e039c2da80bb00ee020405b8055069e03b439a992524de005427d82ac81db02dc113822524a2062409740bf81ce16d405f801b069e1cac0db876b01da1f4a0dbc0bb01ce1cac03b834f036d062603b834f0312547c0dbc56b04d611043cc8bce831316d41a780ed8f2e27a43da40e7817601dc00d8081016e0894006814717922e941348373230902fe05d80770036003405f8bb717920dc414c91b72c1263d407340bf817e02ea073c0b7044e0154429934311bd02fe2da834f1a9a649205dc1b70312039c07680bb003602dc02a834f0b6a02fc6ae8d130ad21cd40de87b511ee4db49fb96190bb635446a984b531bd06f63cb94832fe902fe0db818901ce03b404080b7044a) (q (ReplayFast.packedGroup 6 0x2c0a7422580161ee210fc00b0afd08660059906842b002cbeb421180165462104c00b1175081e005989e840b002cb2841ff8016257a0fdc00b1fbd07ce005942883e3002c8dd41ef8016393a0f3c00b2d85078e00593e883c3002cad041df80163ba20eac00b0c7507460058608838f002c7d441bd80163e920dbc00b23fd06c60058f128347002c8b8419f801648520cec00b216106660059050832f002c7444139801604e20c5c00b06910626005834682ff002c8e7417d801645ca0bdc00b1d6d05e600591c682e7002c7be417180160d2a0b0c00b0685054e005913a82a3002c7fb414b80163e4a0a0c00b1e1104de0058fac826b002c903413180164832097c00b21f104b600591d0823f002c90b41198016400208ac00b23f9042610a821900550156005848900a903be1f48efe81db002c0768af71f4d03b61108a1e81cf464410a8fb8802f002c00b916c81cb1d4c0a340dd88ae5f6a06dc1232afd033676c83cf07350316209855b00ba193a05fc00b0f36546205dcf2d2492067c888408582960212045caa716ba2a92042c2030bae021403c8c6d010a0d7c04540858b825024101808f027a2d145a88ab91082175c101808f027a021455c80ff0b8250245a2856f15b6136c5ad818b06be02ec075944d10064ab42668b008177002c2b9808f0b82258427381390562097408b9778813f002c78b409d801645ea001c00b0005025e36182f48117602c03c808b001602f42bc90008117002c04585c12812602c0a5820323a2025c5568aaf155612dc903809d00162a9c05e8aa320020dcc8fe83a105ba43e4120825722f61c2490a409d80f2303c01440978016602c10185d7027602f4a7b9000811701e40a582030bae31b2042c87316dd0206005856c808f002c11940358016160a019c417064100be0058234805b02743f5402b8016484a014c00b075a553a013c0150c090076ad88d228037002c0f14017802e45441108f76802f08244a9400d86ca002e1df81310066006c06680170452009c014800b1e5a45448ce911101ce08dc0cd804b0fee1fcc3f088310bda05f2005c029004e002c00680cd002e0074114801b005e4bbc016802b21b24404cb6808701ba442a015c0cd002e08a401380290016003401792ef005a0074bc1802314261c8401a819b32da00aa01ac01b1466449481d880d231a439c8af8087257a0f5402580db289500be00e82290036064c0e1802f005a009401a9125101a439c04092bc806b006c01590d92216440404380dc8057006c01a914500564532016c03300363bcc7688f011dd6231411b802d329900be0e18165003a18c41148033003600bc7798ed11e023bac794869b046e00b430a86f7329a011c2308036805f00740e181930452006c012802f224a439c04380970103006c89287f70fe61f8441880c501ca408c14c94fd22bd00be0e1801b005e442c01a914c805f064c00e801b0c2a1bdc01790d91caa395c043869b01ce03b43f987fb258e20c43f288432d621aec13b960108ca11c43cf97ff29fa23b4876831b113500be01281c302ca08a401987ab082e4b6404295128053009c066801704520034005803300363aec7bb8fc51f163d8434d819b0052070c2888fbf0c2a18e4015804703464c3c7db4029819a005c1148f8b00663aec0138f6103363f14005800d003a4bbccb68fb700563efa013c00b001a033400b801d035611d200ec2290066006c8aa8f2f1f924684928808701ce1fcc418832f335a4284809911502c2494a00bc00d001600cc00d80ef002e455479790cd1f9208c492880bb222a186c0cb8a012026022c429401781de003400b84cf1ce20074013802920dd009e00e80ef002e39c4267800d004e00a60d88b610f0e0c3a013d0ed056e40aa00ec0cd01de005c12f8173004e00a4307808b028200bc00e845f0f9100be019801b20fe3b6ccac87f3124500a6019801b005241fc76d90c92132092402583190596272a014c01d14021f22013c017001a00cc0c9996d0331007600d834c802f04b4066800d002e00cc00d94fd31ea0b5c16d802720fe3d5c76d8e4d219242d48378025003a0924317994d08de42da013c00d002e63d416d82d729fa04b406680330036009c7798e1f1d763cb478c8eeb003a00bc124862f118a6532013c01b001a005cc7a82d720ca4adc06c82db059253f409680cd01de009c86c8e5922223d84310801d0c5218bc8859101034a11bc08a401d8e424d5ca7e801525ca1d243c2801d07d60ca484b40278052033400d804b032e009c8a88fc5244e021c1248179105220cc2f887dc804f065c0258029019a0034310874f265e208c2f786390fc665bc00d914d010e3efa006c00b002e00cc00d91f91e2244cc73e8e81019a47d434d8fa1010e0034114916f01ce03b43f987fb258e20c43f28843335a0cbc85096b121e63fec8fb82392cc64fbc8ed819323de25a437b8615235a09dc35d831b063a5ffc2dd84650b1d00367d091f50066006c89980172b9a429495b801301de18840438211090263642fe400b802e232c005801b2266002c0198f11001604c47d0800d010e5544114801722de47d482680e705761fcc8d688312d6208e44b491da801b5544114916f23ea00d4879400b819a0034114872b003604c4013800b05ae0b740ef81e1135e26b404f84fd010e) (ReplayFast.packedGroup 6 0x3fc5b1414b80aa052459441038fe2029201ac0a5006a16d43cc835f182a040cc924035814a15ac3cc89bd06be1104459872b10d226d4c5583bb25de00d208fc771023e052c0528c0f2b3e2ec20a5c4630149047e05380a50296029408f80a68297118c5f640a79bba2fac05282b9168605046e49745114e60f467840a580aa36440a58d6317ce02946eb813b1b8a05040a640a580aa05e46c8814b1ac602945f3400582020de42dc8147309e5facc4c86b10b16163408d885f10c2218c956888127164e24c5187b12b8e029c287800508f21fdc80f4179800e2cfc6768be700aa36440a3835f0296358c0a08acf1b8905461aa95e504d25ce20a5cbe700aa5c9c6c840a5967e33b407f81411b8a37641c187990cda02944b085c5270e374a052c0eb014905061fc85c702960fe40a08146829713aca3e80c119da03fc09285c7027203ac26680ab102a205c40d93891112241cafd8dd7000e12446ec414187f233b41fc812501fe171c09c86fd15be376406087a727a6134c3e58b7081d303a45f5814117ce01e45f6813d0f322fa41af9265173d05060cb8be902f62ec40748beb06be050418089c516f5050602a819706be2aac0608be90982175c0bc84f508c226f4459814b10d22464068983f02a206840a0419781d22fac0608007137a229c9d38bed0f322fb45cf94c72c9505ee555814917ce26f4459886906be0ed41bc8b9e81d3030407880e917ca1ccc5f3811f17da197c46488a917624e2cc3e8bc130662e7c35e835f082903a60788be7137a22ac38a817b0b8a04d40748bc082f717145f38569137a4ed44558bc10e2a04d60928138823f50d402a87bd0955040e1c08cea81e3052455540e986e62e7a060c0c11b96052459d40c197c601546c680c111163742060c0c108c6373a060c0551b1a03041bf8ce88183015407f856b000e37346c688fd313233a205cc1030ad65b3204fc54906ad01de0d8846f02f5017e01d802e803b442c2119100802f06dc04f84210269003e02a80b8801318440744007802e1d7c00386870f1603c408f85d500ee1b4436a80090f4e5364092800f02e2007416781b3011a59e406081d300b640642ad401d8012005c08f80070d0e03c43af86e7003a065c04e81310232017c097800d2ca5017e3d385d52c8a017a00ec35f00f2005c08f80070d0e03c43af80770daa00242ea878b0da2536400781250f4e05c40b481b501ae563c278809309aa00720dac11f000e1a1c068871682d301540a6400f824a0054ada800f02d1002600b80070d0e00540048245121603c41564009823e002203bc055002e001c34380f1068900261b68076800f015408f8015002e001c18280090e1e015400b875f002a001c18280090f16303c08f86cf036a25e412940098f0a19e413088ce800f047c0178055002a005ca8588070f76244c3af878f00f25e0c0038009029a0304127401d80aa007422c81e482d30cdccd98706823f005c3af801510161e2c08f999f02d225e44bb860282d30a0c1614129824a074208fc055002e1d7c00a880b0f260c140cc827c802f05a41af821d0252005c2be857704d61cec128811e84d701e41af8df51a0209dc1358d7884ef015403c8c0f1a7a05345fc89d104ed08760948169043a1af41af801702d215f42bb875f00f20a0416294d906de04b41da878710be047c442873b10f90b166b18d791ada35146b942818f3e0a0210ec01702d215f42bb8079227e54243cb835f043a0a06ce2826bae4e2fe210ecd63265635e2094c05500f2005424a814c802f05a42be85770aba14fc03c85d50252165c2d587a7043a01540a6801704ed087602a879706be053460a821c802f005c15984f8843b0e14a3788a927162fbc44a828304d60a9a094c1690aee547c1b78129070a07fa094d51f06de542436781690afa15dc2ae853f00f2175410e85b50251087602a836304ee0532094c055325205342e3825d04ee04a403b41ff86be64920b4c57d0aee15743af807902d2303c3d398af003b01540f281ff003a363a0f2c05503c907fe02a87a703fe369466f977f17ad07fe02a873b2b62526c25e8d2682d305a40ccc363000505a6161857d050615dc13b826b002a07fc0b480790aee15f43718517043a0664128c7870259087602a8251043a0a02161c05500f2053210ec05506b2356410e8d52850301541ac8d5683f31cfc39e81e907e61b2c0c28280839f09ec0fc81eb039d0aee2e2813885730e0c2ec83b881db015418240e781da039c01542b7a2fe3bdc211917c8567005400880090a2e0752158c5a902710ab602a83a0855347748f3846f060d087653882c1295d067e01581310dd2067a0ccc11f036e0664153821c8017002c38242a780164cea152c00b08350a6e00582fc8533002c63741b5801606d2105c00b04150a3e00597a8851b002c96f428980162502143c00b145109de005830c84eb002c515427380161bba135c00b081d07e600581f884cf002cabc42638016141a12fc00b050d096e00582f684af002c2fd41cb8016072a079c00b01e5094e00588ea8113002c044424b8016307a124c00b054909160058330839b002c0e641b9801606e211dc00b13310136005804c8473002cc734237801616fa11ac00b2df908ce00584768463002c7a8422f80160eba114c00b2745089e0059160829f))) (q (ReplayFast.packedGroup 6 0x236c08b97c883eb0dbc3d381f510220a7c39981250ae2175c13482a90ac62a92154c73302760e6ca528b0901d608420fac12503ea175c1548aa515da270456f899f16150aa62b8829f04d20d7c1f1429fa9922a8a135c36f010a532455a41458bae0da4292831b01fe09ac0428317006a0a7c190839f063e0514b8b8304853f0b24168424b84962c940b4808506462adc1a787ce84970e945b782a90ed605a404285c112aa60cc1cf8ab70496078407f93870d460a7c15088110a0a22440fd80f90d8600845af929685530c8c1af8b13064605a457f808505520d3c0808ab715be2d641bc94230b1a23ccb8b8b4e874b2adc0b48323010a0aa437e8afe874707ac0f48186874326c48f240bd82925c5c05e436186c266e21cdc3910eaa15c407f9345253a236c956884d0286090459742a98bae04fc03c8b6a847f08fc154405580aa5a02100c05504010dae02a836a84f3015413c408f80aa023a14ec05505390b4602a82d081fb015407e439980aa28421c9c05513e90e3e02a89e4871b015440c438980aa24621c1c05509b9044602a811087030154215437780aa0e621b8c05510010db602a882486d30154636436780aa437a1b2c05513910d5e02a996e869f0154ca942f380aa0bca1a6c0552d1d079e02a81e68697015451c434980aa28c21a3c05514590d1602a8c428687015451a433980aa34c219ac0551b450cce02a8c3c866301546cc432f80aa2f4a196c0551a490cae02a8a24865301546ce432780aa289a191c05516690c8602a8b04863f015458b431d80aa2cc218dc05515510c6602a8ac2862f0154599430f80aa36aa186c0551b590c2602a8d54860f01545ea430580aa2cb2181c0551a4d0bf602a8da685f701546da42f780aa355a177c0551b5d0ba602a8b7885bf015462042dd80aa357216dc05518610b6602a8d1285af01546a942d580aa3562167c055061d0b3602a83a68597015466442c580aa3372145c05519c10a0602a8ce284ef015465d426b80aa2bc2130c05517b9097e02a8bd884a701545ed425180aa2eba127c05517ad08ee02a8bbe843b01545ce420980aa2f7a0ffc0550751079602a8d2e839f01546de41b580aa36e20d9c0551b6106c602a8ce6834301546df419780aa36ea0bdc0551abd05e602a8d5a80a30154028805d10a105d690c8421243505b602a8308829b0824922414bb2f2006a0a0c6c33055047e28f874881e315f4a4e40458a0a011496b40e9888e00d2060caa532462a9a053c70d0b1a02ac3868d2d24d6162440b853702d90296229951b006901c602a8ce4806b03040a5803500e203a4c0580a5137a22cc43480a717822d4c5cf4071818201c45f440c1818201c405380f11ac9030605c80a5006a029c0608463000e359a060c14b06ea02e4cb080a4806b00d40538d69018203c6b93814a818300d45f640a7806a052c06080f1023e029c5f6800717d5029e060814b01e2047c0538141000e33c20a0c0c1014e00d467940a782960dfc05340f182960304052807117d20fe46778dc706fe16cc0ff40c180e205245a080b982920212053c14b1ad6029203fc8b310d2263a038c0b9014e0524052807f173e0494038814b02020f4cc50856b17c2218c9f58210814f029c03f8bc0814f029c05cc07f1555029e0538071322e052a038c071176201fe038807f160e029c0a5807100fe2c1c2eb853b1a2a050469981a1197901fe03f814b06be5caa03fc07f014a01e40a5814926d22d0a03fc035168a01fc053c149014901fe01a8bed006a052c0388d3506f6029c05c407180e200d40a5807f014f09a4679407f82960534038803502922d12038c14b00fe5c9c0a5807f00e2030407f8adf181e332a038c14b06be01c403f8463014a0524078814b014e0eea078c463014a04ec43193892bf603ac14797171ac101fe03f8c0f178101fe03895e101e20292038c071029601fc0528b9f04d2040a03fc07917d501c60a5807100f201fc6b381790f9d01fe038807901fe295c2e0876b0baa1b9c3d39833024a0e7c0c482a1270e37542828573112207ec07c86cb0d86156c208972080e3052c052817b0a7601fc3d39833024a0e7c12f818903160a7c15086a30362065c11d81b304e209a4612830102ea01c40e741b38206052a0d8c14b0206029e053814a83430d7c2da8acb0a5e14020cbc3610d6600aa03fc14b312e052c052835f0b6a052c145807f029505ee052814b181e359c536817984d233c2053c26915e501fe1348cca806b01fc07880a50296029c70085b506be64941c08035197901fe0a5838302f2052449b807f06be266a0bcc14b111602920a6c0a5020727f44de40a78296029c0818beb1ace04740a693b9014905360a68103814e052c0bc96a71781029e0a580a7020605245558179a866052a053c0a7014a05360a48b42814f1ef40a585d7014d052e02a8b2900aa2f440a68d9702f235440a58317014905e602a8bd1029a12ac66d80551b2e01540a580a507f2362c2d9958501fe4f54b6a8d93114e1c34956952d0182050c35e84df014612bc258859508b6104402a814b014a0fe46c585b327aa22a43358a2129ba60746c786b90d9625820a6c05517a2052c05284631b2a001c66d80551b2601540a580a5029a0fe458f8d50829b01540a580a51b1662f43588903114e22b495688d3303a) (q (ReplayFast.packedGroup 6 0x118c1bd88ad098e1ac446983e501d60854c028cd70d7a09a438043e5a5ce040208bc5c703ea04042b595c5022e22ac09c93890a8d05e609083c100421b0c0bc43cd879a0f8e0fa8100879b0b74231823a822f045c2d5811127d9040e6b580f302050efe4418bce86f735bc2318bc2869735f42318bc6822b04b41d681148503022c1de84b081e70d2c1bd8101050204fc1348cb901e62e6a1bdc07906090d2e0fd812c85ab008436196ec850307ec096826917361b0466840f386de09742e287630aee066400a92e701d64b0c39f802f01e64c0c0ea830125d507ee0038304828b0f5c0a280d6839f023c07441b3811e04b20c5c42304d505e61b4855a8293164c2d28138827f04fc0804147800e04b208ac3c701160f32080c11505a900160fa812d027e051c0a48d790aca0014075944d2712218cc508cd2800b04b409f8147029235e42b28a09141a040408b82111ada001466941018202613c66941498b8a0dec080835f26d25fc404283b51b06045c2c2872b10c615dc09c97e52c1a4e2407586b12f560f0c6b64147827e07d45e4413f9e9a35aa09ac1a1011600d2097d9ab0a4504b60968149027e073c0a381490b6a4f54454866b025e53740d9412f839e04b40a381490b6a4f5445593890ad617140978b1125c6571c09a8178825f17142bb8505039e04b40a381490b6a4f5445392ad025e1d7c1a585d505023c0c0bc87a7024a0e7cc1984d5031607ec4b683f90472258425380f90d86156a0e7c12d025e01e40a4813f827e073a03ec3bf00f90ef61de807c811f023c03e407380e601f2037c06f00f90f76275807c87b713a403e43d789a601f21d1c4df00f9032e065807c81ab035403e40cf819e01f2068c0d100f9034e069807c84f709ec03e406d80da01f205ac0b500f902ce059807c8187030c03e4283850601f21d0c3370745041e1d080e880a3041c028413795fa04da1e9d26f04c10cfe60789fa862f0dec18b42e98abe0ba206ec5c701b909fe3b184b2822304441824207840e09fa14fc593053d093619f824c841b0834811438f80aa0e3a1e8c41707f50f3e20b8400806b112c01a43cd888600d21e5c44500690f261fa8034878f135c01a43c5886600d21e1c3ed00690f061f88034877f139401a43bd89b200d21dcc43700690ede2188034876710bc01a43af8d1200d21d6c685006901ce0398034875719dc01a43a987de00d21d3c67300690e9633f8034873710fc01a4399887200d2037c06f00690e0e2ba803486d3103401a4253881600d20d0c57d006905662bb815882d359dca4b4089839602220a4c07d0292051c09686c1028e04b44de88ab271205a46b58e6306fe03ac0d189610b8a340a0b4c12d1ad60dfc1b4413f80fa118c0a48146825f04bc2eb813e825f04b40a385b5022a0684aac93d502f222a4335800329ba0d8c0d985c511ae2582096c11504a5046612f835f02d209f43738193025a02740d581c3025e04c431c8e150232032c29e429584be0d7c1da8c1110c6300c17f8007180108861108f22834b0a541e881a50f810e062d385a90126062a082c10531950dae3458034814f1b2405343698a763352179c66f179e0bcc6c4435d8df21bac8b540d781ae01f21a7c59f02710a7e2d0804508fd095e223803504ae0d3c14f8efa869f107c2128ef884af111c01a918f1dfa10848c440ef81de000a110d23f084648c210bd249037b3cb4211923883470d740014109837a085c08481a2838f095c084893b038d03be07783e909c1085e0de81090442462a0decf811f66085c0de42439faa090c7f442a38ece00ec00c82a3016e031a1a2d38929765394085432386d60c12190cba916fa118c62641f383e6415218fc35907310c7631798b08493081c124417582ea3c6218dc12502e10c66792842124650a0e0cc8282860b0c141c18380862f0e441a681b0860b33e420c838085d316c4a5940a1a2d63dec77a90db01423f8a168cecb2012108c805401d803a3baa163c2cf05510b0e8cf90111f8e444c79d8c9700010aa63ce8f10853f461c211918e851f15dc9a086ca851b26fc000413581d604d2135c4490069092e271803483eb052403e40c9819201f20aed89d005d054617492e70689051641d807c811f13c401a407d822a023c18d814504960544c26807d102105460a2824b0636118c18e41458586023a08ac35f00050306a0694a88117102401a4085983a34dc1da407d8ae6175c00a85c500f2022c12581150ae201f41b482d112e21dac04289350eea00d44729477269a0c64a2680eb03aa4f8c14797ce80fb01e408a824b01fe05442b9824b2f4e54a4a64814506de01f4060815d2a420a34b5c4085810a175c125831706d20b4432c8935006903062b9824b028a01f40ae81e1018105161af857101d657eca2b880504ba21240a282c682a34f8c07595fb100a4e24424886306be0eec163825d028b057c01741158e6a092a060c0c1002a0d7c553814501162a8c1b98114828b092cb538ab88183274c125408b828a092c135836f0b820214045876b073e0304408815101fe5c9ca528aef01d6613c08b813882a32a9ccd783552e7261f2060c24b010a53245538aa3335e0d540a883b3155a218c49a88a533ea5dd2045c26b06de07d4a6485c1018220442b9808a818303043999727294a2c0c07593450272) (ReplayFast.packedGroup 6 0x9ca02ec12f006b01d424192ef008e17742b085c727f251f401a8210808301042fa864f018a017201ac4570bfe07dc97785f5006a081c3b487d130aa047a01ac4570bfe07dc97786e1006a0cdc08f40358082115c2cd85a10c0217fc2fa8015046a495c07186c3030e008434a8035059d01d6141913680bb094c36583ce806b17d407887610c02104c327805300ea01740f38159079e00d200cc4830022006422b87470dfd047e30085f50432047c0f1414995ca0d748f4916482870ab41b386e307cd050612983ab04d504f6048870f0259048601a80e903a60e0ca7f41018c7a13ba07ac1c5015103ce38b812c818360cc00240b9874604b2054c39d012b1c44096407982c2001202ac3dd0399001606081f5020200142d8823b01ea2afa003c08b077a0f2a002c09503ea04042b5807900aa02e417b8bc7000a0e14a378b39114e22cc0348869013e35fc00382470259027e15c969704ba09c405181b301ad002e2c8834e800b02e403c80051a321d8c5e38a0503ea040402a85c7013e01a40d0807d25ce03ac0a4813903be002c2cf8178813f01e45e381f50152040204ac1f5020201e4031809501522f1a04ac1f50202018c14b4079871e050c06a809503ea040405c813d00f215dc2e280550326057c090813901e626441e588cd013d03ce2e2809502be048409c80f9017201540c9857704d2066407981f5020204f43b180150a0a147c3c883a7076e0f6436181412f620bac39385ad08b605a419182a4828302e402a81930aee09a48ae4121817207d4080813d0ec600542bb850500aa064c09181210256665cb6e92b7079205020afc14301aa025405c81f5020204f43b18079002a15dc2e2817b0792057c09186110d860da41f5417b93220d5c074415f8a0a02e402a81930aee0b8c1348079034a171405c8055032615dc13480470d4e135404a8015253e1e141d3865b059a0c141a9888e828702e402a81930aee09a401740f3850606e204ac079017201540c9857704d214140348095025a0a0c00381fb059a3c2c70b82e30329025602a806903ea040405c85770b8a132478d8345115501e605c857700aa064c13480cf005d015605c807902f60c043b180150332050c0b28055002203cc15981d5012a115c9ac851f090d025605c80790332050c0b280550022005407981d501d60acc2bb816702be07d408080950ade00dc4c8872b2b8a22a442488c725ce08ea081c301055503ce03c81f5020202542b785af28de22cc43485c50b8e076405c835f077603ccc92405583ea040405c80550b8e171408181d880ab01e40cc814302ca00540bd827b010202e4180876304b228fc13c801302420b5402a8b1884f300540bd80b900f20c043b1802131ba5e94bd8425980f2066413d80810286059405c817b06021d8c00a813903aa0934c6e4247b13233420ecc07903ea040404a82d72a920bda060c1f5018204020bdc1f5027a04020a1c079027f0664097c27b005d02561f180b906d6068404a937b0e560c2c00286c117590256039819904f602e41b581a1025e04f418093ad03ae07643188183030202545e38cd105ee0dfc6b54095802a171439e8139004e147c365849f01d211740658094827b001409e412f80e6066413d80150172068400285a50b3e00bc0b2861106d204bc09ec2d906ce35aa097c7632682245a08bc3ad025901e65bb899513260b6c05c8117020201e415a8c38822f0b6c060c1030171001600280b9000e030411d817b03ea26e40804005800a08ec0fa8101027e04b408b813d05ae1ac4263856b059202e4ae288ab271222a444085b504f260742e28577025e1624bfd413d88a60f5c9fc411783ea04042b5813f2b8a229c9568309330e0b2a05cc1f501720b4c08b40b9879a030405c8bac822f0f3405c8d1f018307d409f40b9817203045e683cd19ae0dfc08b80eb1fce040208bc0c119ae045c08080b981720bcc096411781822f341e6837f01fe0b746b7813d0b6611449ea8d75114e4ab40a180a3022e091409686d5074612ba060c1f50202118c0fa813d05e604b40808497048a15c4ae288a7110a16d416e8bc3018209645e284b90506023c12386bd2b6653e405185392ed6035a123c3cd03ea040424b8215048d096604583c72ad909162ca82b0818304f4179812d079a07d408085712b8a22cc4348b9b06c2229c44285b505ba2f0c142880916ee09140608bc503ba1b5432d8247864635aa060c4c31fb2324c123825901810bce08b813c85bb0f8c16e82f3092e0732179c56b0b8e12d41ee807d295204b432c892927f622acadb8537114a21dca3984270a1e0d2a16ecbcd01fe0f342b5813d022e571409688a7255a335c1bf84cd0a66050a169c463020109a697791cd313a583209ec2dd027a04041df8269142a286415a8bcc827b0b74169812d040604f417942dd85a604b416e82ff0bae080c11d813b05ad0bfe16e817b0ae2318408042d3879a0b4c0fa83bf02010b4e16981f504d10b4e6c481f5179a0b4c08042698fe2040208bc37b022e0f345e68bc307ca0bfc10a81f502022e6c263811104d2030217fc0eb06be1cd417f987e822f045c5e68571079a07d408095c5092e22cc10a886902224f345cd43e58d620f941bd8bc287cb07d4080849703be084419f856101aa02021bdc117079a07d4080856b2b8a)))) (q (q (ReplayFast.packedGroup 6 0x36e3d38004819b1b5409640c98d0e04b2063c6d3025902fe338812c814b1b9c36f40a18dce1b7204cc1890009023e092800480fb0a840024037a08a04c2019c08f00660354017803301aa034401b807d038e03bc21199790211023e01980d5005e00cc06a808100a20e5403e83dd006e034406580bf08aa00fc09683d7011e026436f928f260618d410b82d1003a064c04b850304263cec64b8e40812f465c8c68f8b05223c02047c03301aa00dc09e4059a31a3c042119196806f171c019819900a20f7409683db07ae118401b805901a2032c0408487017e16842cd86a704361a7404b8193055e000c050835f011d028627680a10dda1b1c889409b8742031a04bc199006e00cc028922f017d023e14583f9043900de01b803280b30354019403583d60012019c097050604b42e3808f00b21214a3e8483048a00cc0fa80cf006a026c13d8191097e1324627806904e9026e10f85c7090a120c4b6896f041665e413940358b8e12142418059012e0a0c315803509de09ec0df896d008d01d61ad800280b301641d4848280b3171c24284830786025c12280dd078215842ee803501f64f3c071817113be09ec0c684830022025c13d85610bba171c24283c3019e091406e8205078211542cd85a1011e0a0c0968059019a0edc1dc80db0ee501662418011012e09ec0fa85c7090a0f0c12280eb01ba03241f0808f014a0a0c02c80ed306601d47e392432022432c04d924e80b3120c0088097019e016206ec4830d4e06640088046811f025c141808e80ab1c4c02a40db921e18fc34740bd83d2001205ac411016a12b204bc4830123052c027408f8b8e12142ee85610b4200d4149406186b2000a02ec05d0009016e91092290dd2489a02cd1f51e22429424c90f2801f003c167405181aa013e008802e808b42d47d890072442063c78c4043849a0d0426a403781aa00ba00fc22503d20e841cf8096803304c437b809c802307d4977827b0102013c0ab80430c6627bc00c94ff00a200dc008801f016a0da402c804507560ebc1e2929100ab0ec4096404581960482008c6330086006401b804f25de09ec06b808f025a0ef41d980df0102055c4f794ff00a2011402a80570022008448b81428023055c022863300864bbc4f7801929fe00dc1c1804f04f6020406b80df07660ef4047805500ae175400881ed2546075433d99bd0f2a520413f80dc80af17540498125067608e202ac0570259014600980f703a9013e00c8633008600dc0bc4019a5de00640368051042216a44b3804f0032004c319804313de4bbc0ab805527f201f40fa827b028a0f3c02d999701b9016e02d8081042a259c00880610dc61f42030c96700264adc10a8111059a07ca02dc783025a194c38e81a900af1b84048405580a20844065856080a300649e783c3009e004c319804313de4bbc0228157025609ec036814500a2035c02d805701b618cc02189ef008a4fe401a815902f6166c3ae94a680a3055c977827b00da004c0218145279e0f0c28e851f025a1184319804508f6032c02885530baa153c03086e1035e0242028c06d04f6020402a85ad017a180431a8413030a156c0a4833d00a1052613d8081025a064c7d5815b058647d4376916e817b04b40ab865b0db6058476a809080ab055c2ac85510aaa194c2d68917035e06ac32586a511aa182a027c01900aa4f3c1e1863300860f3c977827d010263cc1018019002627bc022851d017a013c1c4913727f2166c22a815f0dca1c4a05ed2ef04fa006403683dd01ad0066319804313de055c0ea8149079e1b2c22b801907ba4fe200cc0430c6627bc0ab81d502920f3c36580bd0031058619e8fab26b1036e096803502d23b541ce40bd808618cc4f7815703aa05241e786cb00664bbc06880db0ab202f404081e903ea5204a2280dd8006058400240db82ae010c31989ef03aa05241e786cb017a055c021863313de07540a483cf0d9602040f481ed025a03dc28e8611008a05141c780dd01b61b8480a89c701221c8c27994a681b704b433d865b2e42574404840bd8446036c05e8388829301f40a4417980e64bba0a4c0430c6627bc0bc92ef006a51f40968181037e3eac04092910291060613d817b81024a440544179a5de09f412583af0e2d05861a8831e82bf056406b87652681056601a848508aa009a09fc1810306049c1f981d105ce08da097c283025901761b2805c8253020404680d6823f3c4407482e523bd03c61cf800481cb04a4002405381ca035c02996832b8202a2072d663167a02a203cc19d036e0a9c4d3405d8452017403c40c5875a0f1c09a405d80ba215203ac7df05d2039202ec315062644a2020c27d02ce00ba01ac6010bea00d43a485c30ac2120c28f8138806b120c020813f00690106020863d006a01d409681bf03860522020c05d32f200d40b2829f00ea04b42fa85c70ac21774242947d0422166c22b80f10082191432380c50a3a0f3c07d98750732047c4fb80d6823f088c0dd831b000a07c49e191ee818b00542ad86c3290209ec028404180ba00d414f85c70ac212142cd8457042201d400a80a903525844062804081e317fc2fa876101e223540dd81c10102035c4fb9341003d031609685ff0bea005448786450eda05b48fa892723d501762fa8075025a01742e385610272096c118801904c6) (q (ReplayFast.packedGroup 6 0xcc03a8201065e0b1419880ab1fa901d62d993d7114e2214a3f807480af00cc285810502de4c0c09980a90bea015c372407584a209dc18180ab048656ca027c073018a04bc017801101a2005c01485d700ea00cc167823f053900ee0198063002e00a42eb803b053a0cbc1628331028e029c19a403b8b6612e400ecb39060d005e0d18033009a00a42eb812f039600d401d801d002e01fc027802f010204a404280770c5a23d40028f11047e0c8408889bd016601a433788a7013e2e82002c62d050e06bc0024085825e00bc00e8017059e070c079407f803a04bc01798c901e5005e00e812f009a00d40a3807f005e0044021835f002e017cc649303015217d4372807500f64f3c12280b4802f005c08b407f80761d8c026801d01920c0409781cb005e02040208287002202f400281ad00ed007601d812f009a00d405c80d1003a051c03f810301921b9409e407f825e00bc00e81b3005212d4b1e88a90cd60144021803306be53741538bee808715dc134401d825e013401d80b901a2032c0d9811100a200d40e5802f010202f403f8143008602140c9816702ca04fc3028635017e0b440aa801d1c2a025a042c033059e5c6447d91f8808700cc04985050b8a5df4b0a960d0d961b0c2a085430a8a010c0a48917059e0bd203fc0330126023ca9487450c6203ec37284d5010a04f40e18e82807702dc097804d005200d401d816d036612d4b1e80d1008a0044048807f06de05a431682a8816f02dc0228011007605b4014804d047e041c1be8d6a820f00cc09097991ad60d7c0bf8735198a2fd205bc02906de35aa022c12f005d00ee0978771028e0df40ff803b008a041c05b809513e21924ba840b7808a04bc06b8771012a54344f8404581a2032c0c380448077051c0ff837d002200ec06880cb016e041e0c191da816f06cc09782b7016e03b40d59221020e3b94b298ec6820f108c801965321f502de788822f0846474a01dc011025e051c0ff837d020e030cc64803b0bea059c17080ed087500ee01d98c9025e02dc98181ad0875041e0ba811681230df40ff91da810b57cc349813c80ef0674788811f0842041a014c1f500ee01340478029010a051c1af984718061e64cec81bf17f203ac15d4085806600a46008bf1009a023c04281390b8a14841374085806600a45f8804d00ee16ec600857101d61cd41af8879174a498c601837902222eda014c03300ee00a4042838728662a2454682b4810b00a403b812f308e0d7c07f9387010a042c39585c50aee02444c8410b94f229d415a8e04806b00d404040c5825e0032014c1470066031402680771bde03fc014803301b61754047815701e206a49c384d50b6d0316019807732aa327467b40b384ca089a03bc0b300ee07d4019811d065102ce0fa825e80ef07d403b8147032d01de02681f5011e0a2c0978397014e1e6417e80b900ee1f0c480890527124d9c61580a301660bbc15d80eb01ae018c08540b383ea0a2c1cb8799014e0bf403b897b0f8501de01980b906520d0c026874d0a5a043435e80b305de01dc08a8595095e028c615920b102501de05c80ff025e03ac03b80a3018630ac17680c480ef03ac03b9375050102ce2e2811501ee02cc07c9602816714142e980b3051d04560478138821b14b405c8799009a023c07f812f0f8a54b44828803111a4d9c61580a329ba0bbc2e2813900ef03ac086806301ad01d60d08114809b00cc03b80d1025e01d40fa879f0296013409d825f17e20d541b985bb029e21849c587b7005e04645c0826502e611ac0be414f876a097a09dc9bd26da013409781f500ea052c43388f702760d642da879f038e1ed4395802f002226d41da8180827706e40e3404d825e07d403b814b01861e7c781881310b20d64026411d827606d2026c38b023a0c940ed8707029e058c026414b829604740e8811d039901de0fa8077039e052e5d281d3037257840a541d3ad8a08720e7c1f500ee04740e781d186b20a2c1ba97f0839f047403b81cd88c64fb40dc837500e101de01981f5039a01dc0e7825f17e230041b989e6839f1e7c1ac812f023a0e2c724881310b20c940ed808080ef07343cf8359025e07d403a804f0372045c017808103b601dc08e832510b64d9c7814077806600ac5f8811900ee01a45c041cd86b204bc03a804f039a06e40e781170ace4ed208bc1170339073e0e7879f025e013c2b58441149e06020e7c1b932c1073658f81c7838e0dcc6b541c7abc209820e2d111220211bc7b0409da34202743d7919c81371b9c157400581360012080c6e702010176188805c803f007c002405780ae001209fc13f000904b6373969c818b031409641bf852a04b20dcc12d062207ea0d4c38100090106020812c82330464096419d839e04b20cac3a1000906460fc8004831f0a6c002418d86220c8a0c4c6e704a9061e144812c830b07740964105820a00120c1c39302590606188838c82f76674002417987e60012044c089000905c6124800482d3081c00241618dce14620afc6e709510566373869c82af04b4c1c800482970c441e94149abee00120a2c31106c9050e526800482631b9c21e412b92c20012093c0050ede04b2092c127000904860f080048223303c00241098dce4d4a07dc60d000903be373929081c71b9c94740df86221b8a06ec7a90009) (ReplayFast.packedGroup 6 0x494401582bf0582432410d905e8013002c3148009001a0724a948028801b002c31480092a5200a40e1802e8017002c00681bb003609ea006c0090e8a1714bd39529001604f401780130baa002431881bb316254840b6808125460cfa005c2cf00131e143c3803300160c74004400b80061e140068019006600d43c08787003e08ac00a801b008e002c03f862f015a014409a401584560054318810f336609b41ac80e4803f006410a800d006a00543c08787003e18c408799b31c2205ac300822300ba039200fc7850071002e00d800b0f0a1e1c13d801e8073029c15e90c3219601ec86440358f0a5b742e282150272048c04781990022011c06f818d028a016a019c0cf0019006600687850f0e021401980190a16141401c800880673a147508e970a9e062c70f40198f0e1e0400680490036006200fc1f501aa0b8c233805501d20694010801e80331e1c3c0800d009202143c2801900660b8c02380cf034a00d41ac80bd007e022419f80ec807f0054115864701f2156c36180ec806b099c03c403384f6003200cc00d04f61e1405487870f02003402480eb05c6033c0d281f506be0542006c02f001a00443c2906900661e1c09e91cd045666cc1ef803f003200d402c80772f82417201ac785027a1e1c01a403f8f0a46749248041248200fccbc8050807f1e148348033027a1e1c8e683df042e08ac01ac26b011600d2019d01920d21e143c08787010a627417887790066095c02a80e90082010c18c403383ea020401f813d0066128425289a504d60b440708059042e143410980a5010608b2019c6a30066050401a4049821e627201ec00d010200bc008880d08ce00f40528fb7247218b403a923b07fa02bc0029009118a122c1de80831246012405987f3035e1ff405881c4807b00f40378fc4807b003401780110b02119c406803108de01b406580d1201e231449180490fee1f843f6803d2492085c0d3806a807b3a9c316803d0132444201ec19b007a1794059924e80db11bc017806d038647d2036c00d005e004423380d1118a11bc4068081249204f410b83bd00fa444406588a10482403a02ac22101d1013e8c980e71d323a6c7dd809b01ae4904040802f00aa01dc0468011247e028c91884670c5a02540ad833f07aa187c0278001003a441438c805300da4b1c0bb889e8137034406791eb005e41a40a6400581360012059c1010009016e02d8004803300640024033800a00cc09640ad80660f42055c033035102a60cf8004814f083c00240a58a060012051c189000902860198376813f5614002409982c2001204bc15f000902560ac8004812704c4002409180665df2044c10900090216019879480ff03bc002407d81c6001203dc6e9000901de37b800480eb1bb400240738d5e0012038c6b3000901be358800480db1aac002406780660cd2032c0330665017e0198bee80af00cc197405380660cb2027c033065501360198328808b00cc19340438df20012020c6fb000900ee37a8004806b02940024029a6360012010c4c90009007e0198c4a803b00cc162401786c600aa009c0a1000900262a48e1d1d2a062c74f4005802e00a4002801d028e004c12880090411004e0198029003a04bc0a38005002e004c00f80d701460084a0783352e8a229c956831730cd0086019812f0026007c06b80a3003a051c002801700520cb419c9745114e4ab41a68c2a803f00cc014801d028e001400b80b90366007c196830306723f643648276803f06cc01484b52c7a229c95680b9003a051c00b80ad061a661c0d8401d806604bc009801d01ae028c00280170052175c14e801f04a2567c130401f88c601c40f2974501fe0e449df401d806606cc01485d7096a58f445588a5114e221405c8005002e0a7400e8c93003e09840558070803f159c231989104a1002650d821c800b00cc00980c5002e00a42eb804d008a00440028021003e0a7400481b3047d0026008954900121714095922f058d007e01980c50022005c00f8028804f00cc21a402180660314008801700520b3c00fc1170086159c1c2946f115219ac004954908690026019838505be0be41274005806603140228011009a023c009812f006a072c00b80290bae059c00281c30602067414e9675114e4e9c004801f01ba01f404c401f8066175c14e8605024e061400e8fd906e2118c1b6401d860e118c187400986de03c42eb80fd027a1af4b204005818a01140b28167009a04bc0e580050ed6007a002c0c5008a05940b3804d002604bc0e5808123ea001400e8178800b00cc062816502ce01340978081032a02f404480110026072c00b80290e3205ec0a1876706de1cac00298dd033a0084004856701b203ac07b88e1070a2fbc17d824f068e0d2435b86ad27fe4fb458687590236019c032401d827e02fc0eb40138066007401d80c5025e00bc008805f01a2005c01485d7004e01ec00980b5048a62744b584670539009e00e80c5009a04bc04080bd00be00bc0688035039601b402081ad01ea008406680c7004e05c415181fe803b00ec00b8029009e00744559674803b00a400b804f0b660344031812f10ee00747ec842d0d7a194404a404f80660cbc1628331015614c201dc0c5009a04bc04080bd00be00bc06180d100c600d40e58017005201bc03981250042013c01d805300ae))) (q (ReplayFast.packedGroup 4 0x19ac0508003000a001c04780450baa030400586d9026a009c48d83a5031d001602685b500ae4f5445392ad0009000e0fa804d0b6a015c9ea88a90cd612d41de80090006002a006c04d0b6a4f54454938b0cd64eec013872b2c19002e2ea808f01b603c405584d5004d00260fa804d00ae001e033809f00390016781801c800723a400e40018002005c0018001001200aca6892508007000c00480370012000c000800700220274020814d000a03440de4005826e004491c8031000e00140c981c1035609d4888803d0519001609b8081027a025c00280bb222209d4025806b007a00b2003c011044600dc91c813722a22c6c06a814c800b0e6c007400180060024038807300de00dc01d8077029a02740288001044604dc0028007010e07f421180d304e9001e0a987af22a9001691e87af036d00060388009000600dc01d814d00a201dc04e806f026e034c00082750fee208443894b930e242da001c009001601c40378003013a010c03a814d005e014431681c30436632404882330126017c24780050166001a001c00b00de01c400481c9000618b410d92ef2606088c0488023026e017c26892bd0fe620c4030820c8007002c0048137039207bc0378071019e0004167827500061fdc3c480250f5e208475590cd13420b8c11e400b8012) (q (ReplayFast.packedGroup 2 0xe0fa800301a2000c02685b527aa22a433580450002066401380510b8a028406a8577235226d4006815d03220202001c04d0b6a4f54455938900060084002806900ca066413d804e800b15bc02b80ff0225000e02b80ff03ea01342da856b27aa22ac9c4800300c6044a001c1f5009a16d402b93d51152) (ReplayFast.packedGroup 1 0x300de00048fa400380020a640cc800300a6015c0fa804d0b6a15ac9ea92e3115222ac33593892b8e009c07585c50255)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38491 : (runProg 6 (evenMask 217) (s38491,get4 s38491 0) p38491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h70 h76 h78 h79 h80 h87 h90 h118 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38491 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R (R Z7144 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1099,Z4527,Z7782,Z1099⟩,⟨Z1781,(R Z5304 u79 79),Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z5851,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3672,Z7423,Z194⟩,⟨Z1242,Z4690,Z1242,Z1242⟩,⟨(R Z1991 u70 70),Z5459,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2669,(R (R (R Z6567 u28 28) u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3883,(R (R Z7551 u64 64) u128 128),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1448,(R (R Z4825 u8 8) u87 87),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5572 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z970,(R Z4236 u79 79),(R Z7663 u118 118),Z970⟩,⟨Z1581,(R Z5203 u79 79),Z1581,Z1581⟩,⟨(R u45 Z2299 45),Z5743,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3082,(R Z6975 u70 70),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z7198 u118 118),(R u65 Z34 65)⟩,⟨Z1115,Z4554,(R (R Z7811 u64 64) u128 128),Z1115⟩,⟨Z1850,Z5326,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6034 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3735,(R Z7450 u28 28),(R (R Z273 u8 8) u14 14)⟩,⟨Z1293,(R (R Z4769 u8 8) u79 79),Z1293,Z1293⟩,⟨Z2028,Z5484,Z2028,Z2028⟩,⟨(R u113 Z2719 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z3996 u8 8) u87 87),(R Z7574 u118 118),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1488,(R Z4854 u8 8),Z1488,Z1488⟩,⟨Z2202,Z5662,Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R Z6870 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1001,Z4312,(R (R Z7687 u64 64) u128 128),Z1001⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5227 u79 79) u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2322 109),Z5765,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3121 45),(R (R (R (R Z7000 u28 28) u64 64) u70 70) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,Z7246,(R u65 Z70 65)⟩,⟨Z1154,Z4579,(R (R (R Z7839 u64 64) u118 118) u128 128),Z1154⟩,⟨Z1882,Z5376,Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6304,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3795,Z7480,(R (R Z352 u79 79) u87 87)⟩,⟨(R u26 Z1326 26),(R Z4788 u8 8),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2057,(R Z5526 u87 87),Z2057,Z2057⟩,⟨Z2796,Z6734,Z2796,Z2796⟩⟩,⟨⟨(R Z748 u16 16),(R Z4021 u8 8),(R (R Z7611 u64 64) u128 128),(R Z748 u16 16)⟩,⟨Z1510,(R Z4872 u8 8),Z1510,Z1510⟩,⟨(R u107 Z2227 107),Z5695,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2993 u126 126),(R Z6933 u70 70),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z1029,(R Z4379 u87 87),(R (R (R Z7729 u64 64) u118 118) u128 128),Z1029⟩,⟨(R u80 Z1654 80),(R Z5259 u79 79),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5787,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7031 u70 70) u118 118),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R Z7291 u64 64) u128 128),Z139⟩,⟨Z1203,Z4632,Z1203,Z1203⟩,⟨Z1943,(R Z5421 u87 87),Z1943,Z1943⟩,⟨Z2649,(R Z6456 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7507,(R u65 Z434 65)⟩,⟨Z1393,(R Z4806 u8 8),Z1393,Z1393⟩,⟨Z2086,(R Z5546 u87 87),Z2086,Z2086⟩,⟨(R Z2837 u87 87),Z6795,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4190 u79 79),(R Z7643 u28 28),(R u26 Z894 26)⟩,⟨(R u62 Z1534 62),(R Z4891 u8 8),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u43 Z2244 43),Z5717,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1046,Z4474,(R (R Z7750 u28 28) u118 118),Z1046⟩,⟨Z1731,(R Z5277 u79 79),Z1731,Z1731⟩,⟨(R u80 Z2474 80),Z5818,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3322,Z7104,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R (R Z7157 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1103,Z4533,(R Z7787 u118 118),Z1103⟩,⟨(R u107 Z1815 107),(R Z5311 u79 79),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z5859,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,Z7429,(R u1 Z206 1)⟩,⟨Z1246,Z4697,Z1246,Z1246⟩,⟨(R (R Z1995 u70 70) u118 118),Z5464,(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨Z2673,(R (R Z6598 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z3895 u8 8),Z7558,(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z4841 u8 8),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5577 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R Z6839 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R Z983 u87 87),(R Z4244 u79 79),Z7668,(R Z983 u87 87)⟩,⟨Z1585,(R (R Z5208 u79 79) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2309 45),Z5751,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3098,(R Z6980 u70 70),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7211 u118 118),(R u1 Z38 1)⟩,⟨Z1132,Z4560,(R (R Z7816 u64 64) u128 128),Z1132⟩,⟨Z1859,(R Z5339 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R (R Z6064 u28 28) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z318,Z3759,Z7455,Z318⟩,⟨(R Z1302 u90 90),(R (R Z4774 u8 8) u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2038,Z5494,Z2038,Z2038⟩,⟨(R Z2731 u118 118),(R (R Z6709 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4005 u8 8),(R (R Z7587 u64 64) u128 128),(R u109 Z664 109)⟩,⟨Z1494,(R Z4859 u8 8),Z1494,Z1494⟩,⟨(R u43 Z2211 43),Z5666,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2942,(R (R Z6877 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z1016,Z4330,(R Z7694 u28 28),Z1016⟩,⟨(R (R Z1623 u79 79) u87 87),(R (R Z5232 u79 79) u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u109 Z2326 109),Z5770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3150 109),(R Z7004 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R (R Z7253 u28 28) u118 118),(R u1 Z89 1)⟩,⟨Z1159,Z4589,(R (R (R Z7845 u64 64) u118 118) u128 128),Z1159⟩,⟨Z1887,Z5382,Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z6336 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3813,(R (R (R Z7485 u64 64) u118 118) u128 128),(R u80 Z387 80)⟩,⟨Z1360,(R Z4792 u8 8),Z1360,Z1360⟩,⟨Z2066,(R Z5532 u87 87),Z2066,Z2066⟩,⟨Z2807,Z6743,Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4031 u8 8),(R (R Z7622 u64 64) u128 128),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1516,(R Z4877 u8 8),Z1516,Z1516⟩,⟨(R u107 Z2232 107),Z5701,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6937 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1033,(R Z4388 u87 87),(R Z7736 u28 28),Z1033⟩,⟨Z1662,(R Z5263 u79 79),Z1662,Z1662⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5793,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3237,(R (R (R Z7036 u64 64) u70 70) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3619,Z7405,(R u12 Z161 12)⟩,⟨Z1210,Z4640,Z1210,Z1210⟩,⟨Z1956,(R Z5430 u87 87),Z1956,Z1956⟩,⟨Z2653,(R (R Z6492 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z455,Z3866,Z7517,Z455⟩,⟨Z1398,(R Z4810 u8 8),Z1398,Z1398⟩,⟨Z2090,(R Z5552 u87 87),Z2090,Z2090⟩,⟨Z2841,Z6803,Z2841,Z2841⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4200 u79 79) u87 87),(R (R Z7648 u28 28) u118 118),(R Z930 u90 90)⟩,⟨(R u78 Z1553 78),(R Z4897 u8 8),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2248 43),Z5724,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),(R Z6962 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1076,Z4493,(R Z7756 u28 28),Z1076⟩,⟨Z1755,(R Z5281 u79 79),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z5825,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7171 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1107,Z4538,(R Z7792 u118 118),Z1107⟩,⟨(R u107 Z1828 107),Z5317,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z5870,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R Z7434 u28 28),(R u65 Z237 65)⟩,⟨(R Z1250 u87 87),Z4706,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2015,Z5468,Z2015,Z2015⟩,⟨Z2677,(R (R Z6628 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z3983 u8 8) u79 79),(R (R (R Z7563 u64 64) u118 118) u128 128),(R (R u12 Z589 12) u28 28)⟩,⟨Z1466,(R Z4845 u8 8),Z1466,Z1466⟩,⟨Z2176,(R Z5585 u87 87),Z2176,Z2176⟩,⟨(R Z2889 u118 118),(R (R (R Z6847 u28 28) u64 64) u128 128),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R Z988 u87 87),Z4256,(R Z7674 u118 118),(R Z988 u87 87)⟩,⟨Z1589,(R Z5216 u79 79),Z1589,Z1589⟩,⟨(R u109 Z2313 109),Z5756,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3102,(R (R (R Z6991 u64 64) u70 70) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R (R Z7226 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z1145 u70 70) u118 118),Z4567,(R (R Z7822 u64 64) u128 128),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1866,Z5363,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3763,(R (R Z7460 u64 64) u128 128),(R Z323 u8 8)⟩,⟨(R u26 Z1312 26),(R (R Z4778 u8 8) u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2047,Z5499,Z2047,Z2047⟩,⟨(R u62 Z2748 62),(R Z6718 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4010 u8 8),(R (R Z7593 u28 28) u118 118),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1499,(R Z4863 u8 8),Z1499,Z1499⟩,⟨(R u43 Z2217 43),Z5671,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z1020,Z4346,Z7703,Z1020⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5249 u79 79),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 Z2330 45),Z5775,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R (R Z7015 u64 64) u70 70) u128 128),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R (R Z7264 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1164,Z4604,(R (R (R Z7851 u64 64) u118 118) u128 128),Z1164⟩,⟨(R u45 Z1892 45),Z5403,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z6384,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z397 80),Z3825,Z7490,(R u80 Z397 80)⟩,⟨(R Z1383 u28 28),(R Z4796 u8 8),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2078,(R Z5536 u87 87),Z2078,Z2078⟩,⟨Z2818,(R (R Z6763 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4036 u8 8),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),(R Z4882 u8 8),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2236 107),Z5708,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),(R Z6941 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1037,(R Z4402 u87 87),(R (R (R Z7740 u28 28) u64 64) u128 128),Z1037⟩,⟨(R Z1673 u128 128),(R Z5268 u79 79),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5801,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3258 u128 128),Z7086,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z179,Z3635,Z7411,Z179⟩,⟨Z1219,Z4656,Z1219,Z1219⟩,⟨Z1963,Z5448,Z1963,Z1963⟩,⟨Z2661,(R (R Z6532 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z3875,(R (R Z7527 u28 28) u118 118),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1407,(R (R Z4816 u8 8) u87 87),Z1407,Z1407⟩,⟨Z2094,(R Z5556 u87 87),Z2094,Z2094⟩,⟨Z2847,(R Z6814 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R Z934 u90 90),(R Z4212 u79 79),Z7653,(R Z934 u90 90)⟩,⟨Z1573,(R Z5193 u79 79),Z1573,Z1573⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5731,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3052,(R Z6966 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z1090 u87 87),Z4514,(R (R Z7763 u28 28) u118 118),(R Z1090 u87 87)⟩,⟨Z1770,(R Z5287 u79 79),Z1770,Z1770⟩,⟨(R u49 Z2500 49),Z5831,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3359,Z7121,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z7191,(R u65 Z28 65)⟩,⟨Z1111,Z4543,(R (R Z7802 u64 64) u128 128),Z1111⟩,⟨Z1840,Z5321,Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3716,(R (R Z7443 u64 64) u128 128),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1255 26),Z4720,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2021,Z5473,Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 Z631 45),(R Z3991 u8 8),(R Z7568 u28 28),(R u45 Z631 45)⟩,⟨Z1477,(R Z4850 u8 8),Z1477,Z1477⟩,⟨Z2193,Z5657,Z2193,Z2193⟩,⟨Z2893,(R (R Z6862 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z993,Z4284,(R Z7682 u118 118),Z993⟩,⟨Z1599,(R (R Z5223 u79 79) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2317 109),Z5761,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z6995 u28 28) u70 70),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,Z7236,(R u65 Z63 65)⟩,⟨Z1150,Z4574,(R (R (R Z7829 u64 64) u118 118) u128 128),Z1150⟩,⟨Z1878,Z5372,Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R Z6218 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z348 u79 79),Z3773,Z7474,(R Z348 u79 79)⟩,⟨(R u26 Z1316 26),(R (R Z4783 u8 8) u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2051,(R Z5521 u87 87),Z2051,Z2051⟩,⟨(R u62 Z2754 62),(R (R Z6727 u70 70) u118 118),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4015 u8 8),Z7602,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1505,(R Z4868 u8 8),Z1505,Z1505⟩,⟨(R u43 Z2223 43),Z5682,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z6907 u28 28) u70 70),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z1025,Z4367,(R Z7714 u118 118),Z1025⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5254 u79 79),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5780,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 Z3183 62),(R (R Z7023 u70 70) u118 118),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R (R Z7282 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1168,Z4611,Z1168,Z1168⟩,⟨(R u109 Z1930 109),Z5411,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,(R (R Z6400 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z406,Z3854,(R (R Z7500 u64 64) u128 128),Z406⟩,⟨Z1389,(R Z4802 u8 8),Z1389,Z1389⟩,⟨Z2082,(R Z5541 u87 87),Z2082,Z2082⟩,⟨Z2830,Z6790,Z2830,Z2830⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4040 u8 8),(R Z7639 u118 118),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z4886 u8 8),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u107 Z2240 107),Z5712,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3016 43),(R Z6946 u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z1041,(R Z4408 u87 87),(R Z7746 u28 28),Z1041⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5272 u79 79),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),Z5810,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,Z7092,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z190,Z3656,Z7415,Z190⟩,⟨Z1238,Z4675,Z1238,Z1238⟩,⟨Z1968,Z5453,Z1968,Z1968⟩,⟨Z2665,(R (R Z6556 u28 28) u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z503 78),Z3879,(R (R Z7538 u64 64) u128 128),(R u78 Z503 78)⟩,⟨Z1411,(R (R Z4820 u8 8) u87 87),Z1411,Z1411⟩,⟨Z2098,(R Z5565 u87 87),Z2098,Z2098⟩,⟨Z2856,Z6822,Z2856,Z2856⟩⟩,⟨⟨Z957,(R Z4224 u79 79),Z7657,Z957⟩,⟨Z1577,(R Z5198 u79 79),Z1577,Z1577⟩,⟨(R u107 Z2273 107),Z5738,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3076 u28 28),(R Z6971 u70 70),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z1095,Z4522,(R (R (R Z7768 u28 28) u64 64) u128 128),Z1095⟩,⟨Z1775,(R Z5298 u79 79),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z5842,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,(R Z7129 u28 28),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7145,(R u1 Z8 1)⟩,⟨Z1100,Z4528,(R Z7783 u118 118),Z1100⟩,⟨Z1782,(R Z5306 u79 79),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z5854,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R Z7424 u28 28),(R u1 Z195 1)⟩,⟨Z1243,Z4692,Z1243,Z1243⟩,⟨(R (R Z1992 u70 70) u118 118),Z5460,(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨Z2670,(R (R (R Z6568 u28 28) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u43 Z531 43),Z3884,Z7552,(R u43 Z531 43)⟩,⟨Z1457,(R Z4838 u8 8),Z1457,Z1457⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5573 u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2865 u64 64),Z6834,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z971,(R Z4238 u79 79),Z7664,Z971⟩,⟨Z1582,(R Z5204 u79 79),Z1582,Z1582⟩,⟨(R u45 Z2300 45),Z5744,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3087,(R Z6976 u70 70),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7200,Z35⟩,⟨Z1122,Z4556,(R Z7812 u118 118),Z1122⟩,⟨Z1853,(R Z5328 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z6044 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3739,(R Z7451 u28 28),Z300⟩,⟨Z1296,(R (R (R Z4770 u8 8) u79 79) u87 87),Z1296,Z1296⟩,⟨Z2029,Z5487,Z2029,Z2029⟩,⟨(R u113 Z2720 113),(R Z6694 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4001 u8 8),Z7576,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1489,(R Z4855 u8 8),Z1489,Z1489⟩,⟨Z2203,Z5663,Z2203,Z2203⟩,⟨(R u113 Z2930 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1002,Z4326,(R Z7688 u28 28),Z1002⟩,⟨(R Z1620 u87 87),(R (R Z5229 u79 79) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2323 109),Z5767,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3143 109),(R Z7001 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R (R Z7247 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1155,Z4580,(R (R Z7841 u64 64) u128 128),Z1155⟩,⟨Z1884,Z5377,Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z6310 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3799,(R (R Z7482 u64 64) u128 128),(R u80 Z384 80)⟩,⟨(R u26 Z1327 26),(R Z4789 u8 8),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2060,(R Z5527 u87 87),Z2060,Z2060⟩,⟨Z2797,Z6737,Z2797,Z2797⟩⟩,⟨⟨(R Z749 u16 16),(R Z4023 u8 8),(R Z7614 u118 118),(R Z749 u16 16)⟩,⟨Z1513,(R Z4873 u8 8),Z1513,Z1513⟩,⟨(R u107 Z2228 107),Z5697,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z6934 u70 70),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z1030,(R Z4380 u87 87),(R (R Z7732 u64 64) u128 128),Z1030⟩,⟨Z1656,(R Z5260 u79 79),Z1656,Z1656⟩,⟨(R u109 Z2360 109),Z5789,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3234 u64 64),(R (R Z7032 u70 70) u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7292 u64 64) u128 128),Z141⟩,⟨Z1205,Z4636,Z1205,Z1205⟩,⟨Z1949,(R Z5425 u87 87),Z1949,Z1949⟩,⟨Z2650,Z6476,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z440 65),Z3862,(R Z7508 u118 118),(R u65 Z440 65)⟩,⟨Z1394,(R Z4807 u8 8),Z1394,Z1394⟩,⟨Z2087,(R Z5547 u87 87),Z2087,Z2087⟩,⟨(R Z2838 u87 87),Z6797,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z906,(R Z4192 u79 79),(R Z7644 u28 28),Z906⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z4893 u8 8),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u43 Z2245 43),Z5720,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3035 107),(R Z6959 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1064,Z4480,(R (R (R Z7753 u28 28) u64 64) u128 128),Z1064⟩,⟨Z1742,(R Z5278 u79 79),Z1742,Z1742⟩,⟨(R u80 Z2476 80),Z5819,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,(R Z7108 u28 28),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R (R Z7166 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1104,Z4534,Z7788,Z1104⟩,⟨(R u107 Z1818 107),(R Z5313 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z5861,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3690,(R Z7430 u118 118),(R u65 Z231 65)⟩,⟨Z1247,Z4698,Z1247,Z1247⟩,⟨Z1996,Z5465,Z1996,Z1996⟩,⟨Z2674,(R (R Z6599 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3910,(R (R Z7560 u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z4842 u8 8),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5578 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R Z6840 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z984 u87 87),(R Z4250 u79 79),(R Z7669 u118 118),(R Z984 u87 87)⟩,⟨Z1586,(R Z5210 u79 79),Z1586,Z1586⟩,⟨(R u45 Z2310 45),Z5753,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z6981 u64 64) u70 70) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R (R Z7214 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1142 u70 70),Z4564,(R (R Z7817 u64 64) u128 128),(R Z1142 u70 70)⟩,⟨Z1861,Z5353,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R Z6068 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3760,Z7456,Z320⟩,⟨(R Z1304 u90 90),(R (R Z4775 u8 8) u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2043,Z5495,Z2043,Z2043⟩,⟨(R u62 Z2736 62),(R (R Z6710 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4006 u8 8),(R Z7588 u28 28),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1496,(R Z4860 u8 8),Z1496,Z1496⟩,⟨(R u43 Z2212 43),Z5667,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R Z6879 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z1017,Z4331,(R Z7695 u28 28),Z1017⟩,⟨(R (R Z1624 u79 79) u87 87),(R (R Z5234 u79 79) u87 87),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u109 Z2327 109),Z5771,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3151 109),(R (R Z7005 u70 70) u118 118),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R Z7255 u28 28),(R u1 Z91 1)⟩,⟨Z1160,Z4592,(R (R Z7847 u64 64) u128 128),Z1160⟩,⟨Z1888,Z5392,Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3816,(R (R Z7487 u64 64) u128 128),(R u80 Z388 80)⟩,⟨Z1371,(R Z4793 u8 8),Z1371,Z1371⟩,⟨(R Z2075 u8 8),(R Z5533 u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2808,(R (R Z6747 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4032 u8 8),(R Z7623 u118 118),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1517,(R Z4878 u8 8),Z1517,Z1517⟩,⟨(R u107 Z2233 107),Z5702,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z6938 u70 70),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z1034,(R Z4392 u87 87),(R (R Z7737 u28 28) u118 118),Z1034⟩,⟨(R u80 Z1663 80),(R Z5264 u79 79),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5797,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3250,(R (R Z7052 u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3620,Z7406,(R Z164 u8 8)⟩,⟨Z1212,Z4648,Z1212,Z1212⟩,⟨Z1959,Z5443,Z1959,Z1959⟩,⟨Z2654,Z6506,Z2654,Z2654⟩⟩,⟨⟨Z459,Z3868,(R Z7518 u118 118),Z459⟩,⟨Z1399,(R Z4812 u8 8),Z1399,Z1399⟩,⟨Z2091,(R Z5553 u87 87),Z2091,Z2091⟩,⟨Z2843,(R (R Z6805 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z931 u90 90),(R Z4206 u79 79),(R Z7649 u28 28),(R Z931 u90 90)⟩,⟨(R u78 Z1559 78),(R Z4898 u8 8),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5726,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u107 Z3044 107),(R Z6963 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1077,Z4494,(R (R (R Z7758 u28 28) u64 64) u128 128),Z1077⟩,⟨Z1756,(R Z5282 u79 79),Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z5827,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3352,(R Z7114 u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7172 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1108,Z4540,(R (R (R Z7793 u64 64) u118 118) u128 128),Z1108⟩,⟨(R u107 Z1830 107),Z5318,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,Z5972,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3712,Z7435,(R u65 Z239 65)⟩,⟨(R Z1251 u87 87),Z4708,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2017,Z5469,Z2017,Z2017⟩,⟨Z2678,Z6646,Z2678,Z2678⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z3984 u8 8) u79 79),(R (R Z7565 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1467,(R Z4846 u8 8),Z1467,Z1467⟩,⟨Z2177,Z5653,Z2177,Z2177⟩,⟨(R (R Z2890 u118 118) u128 128),Z6849,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z989,Z4269,(R (R Z7677 u64 64) u128 128),Z989⟩,⟨Z1590,(R Z5217 u79 79),Z1590,Z1590⟩,⟨(R u109 Z2314 109),Z5757,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3103 u128 128),(R (R Z6992 u28 28) u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z7227,(R u1 Z43 1)⟩,⟨(R (R Z1146 u70 70) u118 118),Z4568,(R Z7823 u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1875,Z5367,Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,Z3764,(R Z7464 u118 118),Z330⟩,⟨(R u26 Z1313 26),(R (R Z4779 u8 8) u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2048,Z5500,Z2048,Z2048⟩,⟨(R u62 Z2749 62),(R Z6719 u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4011 u8 8),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1500,(R Z4864 u8 8),Z1500,Z1500⟩,⟨(R u43 Z2218 43),Z5672,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2958 62),(R Z6902 u70 70),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z1021,Z4348,(R (R Z7704 u64 64) u128 128),Z1021⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5250 u79 79),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 Z2331 45),Z5776,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7018 u70 70) u118 118),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R Z7268 u118 118),(R u65 Z117 65)⟩,⟨Z1165,Z4608,(R (R Z7852 u64 64) u128 128),Z1165⟩,⟨(R u109 Z1918 109),Z5407,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2633,Z6394,Z2633,Z2633⟩⟩,⟨⟨Z398,Z3829,(R Z7491 u28 28),Z398⟩,⟨(R Z1385 u28 28),(R Z4798 u8 8),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2079,(R Z5537 u87 87),Z2079,Z2079⟩,⟨Z2819,Z6779,Z2819,Z2819⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4037 u8 8),(R (R Z7631 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,(R Z4883 u8 8),Z1521,Z1521⟩,⟨(R u107 Z2237 107),Z5709,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3007 43),(R (R Z6942 u70 70) u118 118),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1038,(R Z4403 u87 87),(R Z7741 u28 28),Z1038⟩,⟨Z1678,(R Z5269 u79 79),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5802,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3260 u128 128),Z7087,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z186,Z3639,Z7412,Z186⟩,⟨(R Z1222 u8 8),Z4672,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1964,Z5449,Z1964,Z1964⟩,⟨Z2662,(R Z6534 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u12 Z474 12),Z3876,(R (R (R Z7530 u28 28) u64 64) u128 128),(R u12 Z474 12)⟩,⟨Z1408,(R (R Z4817 u8 8) u87 87),Z1408,Z1408⟩,⟨Z2095,(R Z5558 u87 87),Z2095,Z2095⟩,⟨Z2850,(R (R Z6817 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z936,(R Z4214 u79 79),Z7654,Z936⟩,⟨Z1574,(R (R Z5194 u79 79) u87 87),Z1574,Z1574⟩,⟨(R u107 Z2269 107),Z5733,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3073 u64 64),(R (R Z6967 u70 70) u118 118),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z1091 u87 87),Z4516,(R (R Z7764 u28 28) u118 118),(R Z1091 u87 87)⟩,⟨Z1771,(R Z5288 u79 79),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z5836,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,Z7125,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R Z7192 u28 28),(R u65 Z29 65)⟩,⟨Z1112,Z4544,(R (R Z7807 u64 64) u128 128),Z1112⟩,⟨Z1841,Z5322,Z1841,Z1841⟩,⟨(R u49 Z2526 49),Z6022,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3719,(R Z7444 u28 28),(R Z270 u8 8)⟩,⟨(R u26 Z1257 26),Z4726,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2022,Z5476,Z2022,Z2022⟩,⟨(R u49 Z2688 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z633 45),(R Z3992 u8 8),Z7569,(R u45 Z633 45)⟩,⟨Z1483,(R Z4851 u8 8),Z1483,Z1483⟩,⟨Z2195,Z5658,Z2195,Z2195⟩,⟨(R u49 Z2902 49),Z6863,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z995,Z4293,(R Z7683 u118 118),Z995⟩,⟨Z1602,(R (R Z5224 u79 79) u87 87),Z1602,Z1602⟩,⟨(R u109 Z2319 109),Z5762,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z6996 u28 28) u70 70),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R (R Z7237 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1151,Z4576,(R (R Z7831 u64 64) u128 128),Z1151⟩,⟨Z1879,Z5373,Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3774,(R Z7475 u118 118),(R Z349 u87 87)⟩,⟨(R u26 Z1317 26),(R Z4784 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2052,(R Z5522 u87 87),Z2052,Z2052⟩,⟨Z2757,(R (R (R Z6730 u64 64) u70 70) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z738,(R Z4016 u8 8),(R (R Z7604 u64 64) u128 128),Z738⟩,⟨Z1506,(R Z4869 u8 8),Z1506,Z1506⟩,⟨(R u43 Z2224 43),Z5683,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z6910 u70 70),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z1026,(R Z4376 u87 87),(R (R Z7722 u64 64) u128 128),Z1026⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5255 u79 79),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5782,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R (R Z7026 u64 64) u70 70) u128 128),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7283 u118 118),(R u65 Z127 65)⟩,⟨Z1173,Z4612,Z1173,Z1173⟩,⟨(R u109 Z1931 109),Z5416,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,(R (R Z6446 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R Z7502 u28 28),(R u1 Z414 1)⟩,⟨Z1390,(R Z4803 u8 8),Z1390,Z1390⟩,⟨Z2083,(R Z5542 u87 87),Z2083,Z2083⟩,⟨Z2834,(R (R Z6792 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4046 u8 8),Z7640,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1528 62),(R Z4888 u8 8),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2241 107),Z5713,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R Z6947 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1042,(R Z4412 u87 87),(R (R (R Z7747 u28 28) u64 64) u128 128),Z1042⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5273 u79 79),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z5813,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R Z7097 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3658,(R Z7419 u118 118),(R Z191 u76 76)⟩,⟨Z1239,Z4676,Z1239,Z1239⟩,⟨Z1970,Z5454,Z1970,Z1970⟩,⟨Z2666,(R Z6563 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3880,Z7539,(R (R Z509 u76 76) u90 90)⟩,⟨Z1412,(R (R Z4821 u8 8) u87 87),Z1412,Z1412⟩,⟨Z2099,(R Z5566 u87 87),Z2099,Z2099⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨Z958,(R Z4228 u79 79),(R (R Z7659 u64 64) u128 128),Z958⟩,⟨Z1578,(R Z5199 u79 79),Z1578,Z1578⟩,⟨(R u107 Z2274 107),Z5739,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6972 u28 28) u70 70),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1096,Z4524,(R Z7772 u118 118),Z1096⟩,⟨Z1778,(R Z5299 u79 79),Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z5843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3380,(R (R (R Z7136 u28 28) u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7149,(R u1 Z18 1)⟩,⟨Z1101,Z4530,Z7784,Z1101⟩,⟨Z1784,(R Z5307 u79 79),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3680,Z7425,(R u1 Z199 1)⟩,⟨Z1244,Z4694,Z1244,Z1244⟩,⟨(R (R Z1993 u70 70) u118 118),Z5461,(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨Z2671,(R Z6588 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u107 Z554 107),Z3885,(R (R Z7556 u64 64) u128 128),(R u107 Z554 107)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z4839 u8 8),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5574 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z6835 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z972,(R Z4240 u79 79),(R (R Z7666 u64 64) u128 128),Z972⟩,⟨Z1583,(R Z5205 u79 79),Z1583,Z1583⟩,⟨(R u45 Z2301 45),Z5746,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3093,(R Z6977 u70 70),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R Z7201 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1123,Z4557,(R Z7813 u118 118),Z1123⟩,⟨Z1856,(R Z5331 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z6058 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3756,(R (R (R Z7452 u28 28) u64 64) u128 128),Z315⟩,⟨Z1299,(R (R Z4772 u8 8) u79 79),Z1299,Z1299⟩,⟨Z2032,Z5488,Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R (R (R Z6698 u64 64) u118 118) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4003 u8 8),(R (R Z7577 u64 64) u128 128),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1490,(R Z4856 u8 8),Z1490,Z1490⟩,⟨Z2204,Z5664,Z2204,Z2204⟩,⟨(R u113 Z2934 113),(R Z6874 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1005,Z4328,(R Z7689 u28 28),Z1005⟩,⟨(R Z1621 u79 79),(R (R Z5230 u79 79) u87 87),(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u109 Z2324 109),Z5768,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3145 109),(R Z7002 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3551,(R Z7248 u28 28),(R Z87 u70 70)⟩,⟨Z1156,Z4586,(R (R Z7842 u64 64) u128 128),Z1156⟩,⟨Z1885,Z5378,Z1885,Z1885⟩,⟨(R u113 Z2612 113),Z6316,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z3800,(R Z7483 u118 118),Z385⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z4790 u8 8),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2061,(R Z5529 u87 87),Z2061,Z2061⟩,⟨Z2801,Z6739,Z2801,Z2801⟩⟩,⟨⟨Z750,(R Z4024 u8 8),(R (R Z7617 u64 64) u128 128),Z750⟩,⟨Z1514,(R Z4875 u8 8),Z1514,Z1514⟩,⟨(R u107 Z2229 107),Z5698,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z6935 u70 70),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z1031,(R Z4382 u87 87),(R Z7733 u28 28),Z1031⟩,⟨(R u80 Z1657 80),(R Z5261 u79 79),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5791,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7033 u64 64) u70 70) u118 118) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3617,Z7398,(R u12 Z150 12)⟩,⟨Z1206,Z4637,Z1206,Z1206⟩,⟨Z1953,(R Z5426 u87 87),Z1953,Z1953⟩,⟨Z2651,Z6486,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z7509,(R u65 Z446 65)⟩,⟨Z1395,(R Z4808 u8 8),Z1395,Z1395⟩,⟨Z2088,(R Z5548 u87 87),Z2088,Z2088⟩,⟨(R Z2839 u87 87),Z6798,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z921,(R Z4196 u79 79),(R Z7646 u28 28),Z921⟩,⟨Z1547,(R Z4894 u8 8),Z1547,Z1547⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5721,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3037 107),(R Z6960 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1065,Z4484,(R Z7754 u28 28),Z1065⟩,⟨Z1743,(R Z5279 u79 79),Z1743,Z1743⟩,⟨(R u80 Z2479 80),Z5823,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3328,Z7109,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R Z7167 u118 118),(R u65 Z22 65)⟩,⟨Z1105,Z4535,(R (R Z7790 u64 64) u128 128),Z1105⟩,⟨(R u107 Z1819 107),Z5315,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),Z5865,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,Z7432,(R u65 Z232 65)⟩,⟨(R Z1248 u87 87),Z4699,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2006,Z5466,Z2006,Z2006⟩,⟨Z2675,(R (R Z6600 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z3918 u87 87),(R Z7561 u118 118),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1464 u76 76),(R Z4843 u8 8),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2155,(R Z5580 u87 87),Z2155,Z2155⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6842 u28 28),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4252 u79 79),(R (R Z7672 u64 64) u128 128),(R Z985 u87 87)⟩,⟨Z1587,(R Z5211 u79 79),Z1587,Z1587⟩,⟨(R u45 Z2311 45),Z5754,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3100 u128 128),(R (R Z6982 u28 28) u70 70),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7215,(R u1 Z40 1)⟩,⟨(R Z1143 u118 118),Z4565,(R Z7819 u118 118),(R Z1143 u118 118)⟩,⟨Z1862,Z5358,Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z6088 u70 70) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3761,(R Z7457 u118 118),(R Z321 u8 8)⟩,⟨(R Z1305 u90 90),(R (R Z4776 u8 8) u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2044,Z5496,Z2044,Z2044⟩,⟨(R u62 Z2742 62),(R (R Z6712 u64 64) u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4007 u8 8),(R Z7590 u28 28),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1497,(R Z4861 u8 8),Z1497,Z1497⟩,⟨(R u43 Z2213 43),Z5668,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 Z2947 62),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z1018,Z4332,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1018⟩,⟨Z1625,(R Z5247 u79 79),Z1625,Z1625⟩,⟨(R u109 Z2328 109),Z5773,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3153 u126 126),(R (R (R Z7008 u64 64) u70 70) u128 128),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R (R (R Z7256 u28 28) u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1161,Z4596,(R (R Z7848 u64 64) u128 128),Z1161⟩,⟨Z1889,Z5394,Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z3817,(R (R Z7488 u64 64) u128 128),Z389⟩,⟨(R Z1381 u28 28),(R Z4794 u8 8),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2076,(R Z5534 u87 87),Z2076,Z2076⟩,⟨Z2810,Z6750,Z2810,Z2810⟩⟩,⟨⟨(R u80 (R (R Z828 u76 76) u79 79) 80),(R Z4033 u8 8),(R (R Z7626 u64 64) u128 128),(R u80 (R (R Z828 u76 76) u79 79) 80)⟩,⟨Z1518,(R Z4879 u8 8),Z1518,Z1518⟩,⟨(R u107 Z2234 107),Z5704,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z6939 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z1035,(R Z4400 u87 87),(R Z7738 u28 28),Z1035⟩,⟨(R u80 Z1665 80),(R Z5265 u79 79),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5798,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3252,Z7075,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z173,Z3632,Z7408,Z173⟩,⟨Z1214,Z4652,Z1214,Z1214⟩,⟨Z1960,Z5444,Z1960,Z1960⟩,⟨Z2659,(R Z6518 u118 118),Z2659,Z2659⟩⟩,⟨⟨(R u12 Z463 12),Z3873,(R (R Z7521 u64 64) u128 128),(R u12 Z463 12)⟩,⟨Z1403,(R (R Z4814 u8 8) u87 87),Z1403,Z1403⟩,⟨Z2092,(R Z5554 u87 87),Z2092,Z2092⟩,⟨Z2844,Z6806,Z2844,Z2844⟩⟩,⟨⟨Z932,(R Z4208 u79 79),(R Z7650 u28 28),Z932⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z4900 u8 8),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2250 43),Z5727,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),(R Z6964 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1078,Z4495,(R (R Z7759 u28 28) u118 118),Z1078⟩,⟨Z1768,(R Z5284 u79 79),Z1768,Z1768⟩,⟨(R u49 Z2495 49),Z5828,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7189,(R u65 Z26 65)⟩,⟨Z1109,Z4541,(R (R Z7795 u64 64) u128 128),Z1109⟩,⟨Z1833,Z5319,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z5984,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3713,(R Z7440 u118 118),(R Z244 u70 70)⟩,⟨(R Z1252 u87 87),Z4712,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2018,Z5470,Z2018,Z2018⟩,⟨Z2679,(R (R Z6650 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z3987 u8 8),(R (R Z7566 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1468,(R Z4848 u8 8),Z1468,Z1468⟩,⟨Z2178,Z5654,Z2178,Z2178⟩,⟨(R Z2891 u128 128),Z6851,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z990,Z4271,(R Z7678 u118 118),Z990⟩,⟨Z1591,(R Z5219 u79 79),Z1591,Z1591⟩,⟨(R u109 Z2315 109),Z5758,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3104 u128 128),(R (R Z6993 u28 28) u70 70),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7228 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1147 u70 70) u118 118),Z4570,(R (R Z7826 u64 64) u128 128),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1876,Z5368,Z1876,Z1876⟩,⟨Z2575,Z6186,Z2575,Z2575⟩⟩,⟨⟨Z333,Z3765,(R (R Z7467 u64 64) u128 128),Z333⟩,⟨(R u26 Z1314 26),(R (R Z4780 u8 8) u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2049,Z5502,Z2049,Z2049⟩,⟨Z2750,(R (R Z6721 u28 28) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4012 u8 8),Z7599,(R u80 (R u78 Z713 78) 80)⟩,⟨Z1501,(R Z4865 u8 8),Z1501,Z1501⟩,⟨(R u43 Z2221 43),Z5679,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z6904 u70 70),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z1022,Z4356,(R Z7708 u118 118),Z1022⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5252 u79 79),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5778,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7020 u70 70),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R (R Z7271 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1166,Z4609,Z1166,Z1166⟩,⟨(R u109 Z1924 109),Z5408,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2634,(R (R Z6397 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u80 Z399 80),Z3830,Z7492,(R u80 Z399 80)⟩,⟨Z1387,(R (R Z4799 u8 8) u87 87),Z1387,Z1387⟩,⟨Z2080,(R Z5538 u87 87),Z2080,Z2080⟩,⟨Z2821,Z6781,Z2821,Z2821⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4038 u8 8),(R (R Z7632 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 Z1523 62),(R Z4884 u8 8),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2238 107),Z5710,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3009 43),(R Z6944 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1039,(R Z4404 u87 87),(R Z7743 u28 28),Z1039⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5270 u79 79),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5804,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3261 u128 128),Z7089,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3641,(R Z7413 u28 28),(R Z188 u76 76)⟩,⟨(R Z1224 u8 8),Z4673,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1965,Z5450,Z1965,Z1965⟩,⟨Z2663,(R Z6540 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z3877,Z7534,(R u26 (R u12 Z475 12) 26)⟩,⟨Z1409,(R (R Z4818 u8 8) u87 87),Z1409,Z1409⟩,⟨Z2096,(R Z5560 u87 87),Z2096,Z2096⟩,⟨Z2852,(R Z6819 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z941,(R Z4216 u79 79),Z7655,Z941⟩,⟨Z1575,(R Z5196 u79 79),Z1575,Z1575⟩,⟨(R u107 Z2270 107),Z5735,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6969 u70 70),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1093,Z4518,(R (R (R (R Z7765 u28 28) u64 64) u118 118) u128 128),Z1093⟩,⟨Z1772,(R Z5289 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z5838,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R Z7127 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,Z7193,(R u65 Z30 65)⟩,⟨Z1113,Z4550,(R Z7808 u118 118),Z1113⟩,⟨Z1847,Z5323,Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3722,(R Z7445 u28 28),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1258 26),Z4728,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2025,Z5480,Z2025,Z2025⟩,⟨(R u49 Z2694 49),Z6682,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3993 u8 8) u87 87),Z7571,(R u45 Z634 45)⟩,⟨Z1484,(R Z4852 u8 8),Z1484,Z1484⟩,⟨Z2196,Z5659,Z2196,Z2196⟩,⟨(R u113 Z2921 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z996,Z4294,(R (R (R Z7684 u64 64) u118 118) u128 128),Z996⟩,⟨Z1605,(R (R Z5225 u79 79) u87 87),Z1605,Z1605⟩,⟨(R u109 Z2320 109),Z5763,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R (R Z6997 u28 28) u70 70) u118 118),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R Z7238 u28 28),(R u65 Z65 65)⟩,⟨Z1152,Z4577,(R (R Z7832 u64 64) u128 128),Z1152⟩,⟨Z1880,Z5374,Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3793,(R (R Z7478 u64 64) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨(R u26 Z1324 26),(R (R Z4785 u8 8) u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2054,(R Z5523 u87 87),Z2054,Z2054⟩,⟨Z2787,Z6731,Z2787,Z2787⟩⟩,⟨⟨(R Z746 u16 16),(R Z4019 u8 8),(R Z7608 u118 118),(R Z746 u16 16)⟩,⟨Z1507,(R Z4870 u8 8),Z1507,Z1507⟩,⟨(R u43 Z2225 43),Z5693,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2975,(R (R Z6913 u70 70) u118 118),Z2975,Z2975⟩⟩,⟨⟨Z1027,(R Z4377 u87 87),(R Z7723 u118 118),Z1027⟩,⟨Z1652,(R Z5257 u79 79),Z1652,Z1652⟩,⟨(R u109 Z2356 109),Z5783,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,(R (R Z7027 u70 70) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7286 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1201,Z4620,Z1201,Z1201⟩,⟨(R u109 Z1936 109),(R Z5419 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2647,Z6450,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z417 1),Z3859,Z7503,(R u1 Z417 1)⟩,⟨Z1391,(R Z4804 u8 8),Z1391,Z1391⟩,⟨Z2084,(R Z5543 u87 87),Z2084,Z2084⟩,⟨(R Z2835 u87 87),Z6793,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4047 u8 8),Z7641,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1530 26),(R Z4889 u8 8),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨(R u107 Z3028 107),(R (R Z6949 u28 28) u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1044,(R Z4418 u87 87),(R Z7748 u28 28),Z1044⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5274 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5815,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3660,Z7421,(R Z192 u76 76)⟩,⟨Z1240,Z4680,Z1240,Z1240⟩,⟨Z1980,Z5457,Z1980,Z1980⟩,⟨Z2667,(R (R (R Z6565 u28 28) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z512,Z3881,Z7543,Z512⟩,⟨Z1444,(R (R Z4822 u8 8) u87 87),Z1444,Z1444⟩,⟨Z2100,(R Z5567 u87 87),Z2100,Z2100⟩,⟨(R Z2861 u64 64),Z6824,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z959,(R Z4232 u79 79),Z7660,Z959⟩,⟨Z1579,(R Z5200 u79 79),Z1579,Z1579⟩,⟨(R u107 Z2276 107),Z5740,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6973 u70 70),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1097,Z4525,(R (R Z7775 u64 64) u128 128),Z1097⟩,⟨Z1779,(R Z5300 u79 79),Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z5844,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7138,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R Z7151 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1102,Z4532,(R (R Z7786 u64 64) u128 128),Z1102⟩,⟨(R u43 Z1789 43),(R Z5309 u79 79),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z5857,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,Z7428,(R u1 Z200 1)⟩,⟨Z1245,Z4696,Z1245,Z1245⟩,⟨(R (R Z1994 u70 70) u118 118),Z5463,(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨Z2672,(R (R Z6597 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u107 Z558 107),Z3886,(R Z7557 u118 118),(R u107 Z558 107)⟩,⟨(R Z1461 u90 90),(R Z4840 u8 8),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5576 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R (R Z6838 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z982,(R Z4242 u79 79),Z7667,Z982⟩,⟨Z1584,(R Z5207 u79 79),Z1584,Z1584⟩,⟨(R u45 Z2308 45),Z5749,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3094,(R (R Z6978 u70 70) u118 118),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7210,(R u1 Z37 1)⟩,⟨Z1126,Z4558,(R (R (R Z7814 u64 64) u118 118) u128 128),Z1126⟩,⟨Z1858,(R Z5335 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R Z6062 u28 28) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3758,Z7453,Z317⟩,⟨(R Z1301 u90 90),(R (R Z4773 u8 8) u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2034,Z5489,Z2034,Z2034⟩,⟨(R u113 Z2726 113),(R (R (R Z6700 u64 64) u118 118) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4004 u8 8),(R Z7584 u118 118),(R u109 Z663 109)⟩,⟨Z1493,(R Z4858 u8 8),Z1493,Z1493⟩,⟨Z2206,Z5665,Z2206,Z2206⟩,⟨(R u113 Z2937 113),Z6875,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1008,Z4329,(R (R Z7693 u28 28) u118 118),Z1008⟩,⟨(R (R Z1622 u79 79) u87 87),(R (R Z5231 u79 79) u87 87),(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u109 Z2325 109),Z5769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3147 109),(R Z7003 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R Z7249 u28 28),Z88⟩,⟨Z1158,Z4588,(R Z7844 u118 118),Z1158⟩,⟨Z1886,Z5381,Z1886,Z1886⟩,⟨(R u113 Z2613 113),Z6332,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z386,Z3810,(R Z7484 u118 118),Z386⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z4791 u8 8),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2063,(R Z5531 u87 87),Z2063,Z2063⟩,⟨Z2804,Z6740,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4030 u8 8),(R Z7619 u118 118),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1515,(R Z4876 u8 8),Z1515,Z1515⟩,⟨(R u107 Z2230 107),Z5699,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2996 u90 90),(R (R Z6936 u28 28) u70 70),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z1032,(R Z4384 u87 87),(R Z7735 u28 28),Z1032⟩,⟨(R u80 Z1659 80),(R Z5262 u79 79),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5792,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3236 u64 64),(R (R (R Z7035 u64 64) u70 70) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3618,Z7399,(R u12 Z156 12)⟩,⟨Z1208,Z4639,Z1208,Z1208⟩,⟨Z1955,(R Z5428 u87 87),Z1955,Z1955⟩,⟨Z2652,(R (R Z6490 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R (R Z7511 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1397,(R Z4809 u8 8),Z1397,Z1397⟩,⟨Z2089,(R Z5550 u87 87),Z2089,Z2089⟩,⟨Z2840,Z6801,Z2840,Z2840⟩⟩,⟨⟨Z922,(R (R Z4198 u79 79) u87 87),(R Z7647 u28 28),Z922⟩,⟨(R u78 Z1548 78),(R Z4895 u8 8),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2247 43),Z5722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R (R Z6961 u28 28) u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1067,Z4492,(R (R Z7755 u28 28) u118 118),Z1067⟩,⟨Z1754,(R Z5280 u79 79),Z1754,Z1754⟩,⟨(R Z2482 u128 128),Z5824,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3339,Z7110,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,(R (R (R Z7169 u64 64) u118 118) u128 128),(R u65 Z23 65)⟩,⟨Z1106,Z4536,(R Z7791 u118 118),Z1106⟩,⟨(R u107 Z1827 107),Z5316,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),Z5867,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R (R Z7433 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R Z1249 u87 87),Z4700,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2012,Z5467,Z2012,Z2012⟩,⟨Z2676,(R (R Z6626 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z3982 u8 8) u79 79),(R Z7562 u118 118),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z4844 u8 8),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2175,(R Z5583 u87 87),Z2175,Z2175⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z6844 u28 28) u118 118),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z986,Z4254,Z7673,Z986⟩,⟨Z1588,(R Z5212 u79 79),Z1588,Z1588⟩,⟨(R u45 Z2312 45),Z5755,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u128 128),(R (R Z6988 u70 70) u118 118),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R Z7223 u118 118),(R u1 Z41 1)⟩,⟨(R (R Z1144 u70 70) u118 118),Z4566,Z7821,(R (R Z1144 u70 70) u118 118)⟩,⟨Z1864,Z5362,Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z6094 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3762,Z7459,(R Z322 u8 8)⟩,⟨Z1306,(R (R Z4777 u8 8) u79 79),Z1306,Z1306⟩,⟨Z2046,Z5498,Z2046,Z2046⟩,⟨(R u62 Z2745 62),(R Z6713 u70 70),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4008 u8 8),(R Z7592 u28 28),(R u78 Z703 78)⟩,⟨Z1498,(R Z4862 u8 8),Z1498,Z1498⟩,⟨(R u43 Z2214 43),Z5669,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2950 26),(R (R Z6883 u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z1019,Z4340,Z7697,Z1019⟩,⟨Z1627,(R Z5248 u79 79),Z1627,Z1627⟩,⟨Z2329,Z5774,Z2329,Z2329⟩,⟨(R u62 Z3176 62),(R (R Z7012 u70 70) u118 118),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7263,(R u65 Z115 65)⟩,⟨Z1162,Z4600,(R (R (R Z7850 u64 64) u118 118) u128 128),Z1162⟩,⟨Z1890,Z5398,Z1890,Z1890⟩,⟨Z2626,Z6356,Z2626,Z2626⟩⟩,⟨⟨(R u80 Z396 80),Z3818,Z7489,(R u80 Z396 80)⟩,⟨(R Z1382 u28 28),(R Z4795 u8 8),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2077,(R Z5535 u87 87),Z2077,Z2077⟩,⟨Z2815,(R Z6760 u118 118),Z2815,Z2815⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4035 u8 8),(R Z7628 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R Z4880 u8 8),Z1519,Z1519⟩,⟨(R u107 Z2235 107),Z5706,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3002 43),(R Z6940 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1036,(R Z4401 u87 87),(R Z7739 u28 28),Z1036⟩,⟨(R u80 Z1668 80),(R Z5267 u79 79),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5799,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3255,(R (R Z7081 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z174,Z3633,(R (R Z7410 u64 64) u128 128),Z174⟩,⟨Z1216,Z4654,Z1216,Z1216⟩,⟨Z1962,Z5445,Z1962,Z1962⟩,⟨Z2660,(R (R Z6530 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u26 Z469 26),Z3874,(R Z7523 u28 28),(R u26 Z469 26)⟩,⟨Z1404,(R (R Z4815 u8 8) u87 87),Z1404,Z1404⟩,⟨Z2093,(R Z5555 u87 87),Z2093,Z2093⟩,⟨Z2846,(R Z6808 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R Z933 u90 90),(R Z4210 u79 79),(R (R (R Z7651 u28 28) u64 64) u128 128),(R Z933 u90 90)⟩,⟨Z1572,(R Z4902 u8 8),Z1572,Z1572⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5729,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3047,(R Z6965 u70 70),Z3047,Z3047⟩⟩,⟨⟨(R Z1089 u87 87),Z4496,(R (R (R Z7762 u28 28) u64 64) u128 128),(R Z1089 u87 87)⟩,⟨Z1769,(R Z5286 u79 79),Z1769,Z1769⟩,⟨(R u49 Z2497 49),Z5829,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,(R (R Z7117 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z7190,(R u65 Z27 65)⟩,⟨Z1110,Z4542,(R (R Z7796 u64 64) u128 128),Z1110⟩,⟨Z1837,Z5320,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6000,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3715,Z7442,(R (R Z268 u8 8) u14 14)⟩,⟨Z1254,Z4718,Z1254,Z1254⟩,⟨Z2020,Z5472,Z2020,Z2020⟩,⟨Z2680,(R (R Z6652 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z618,(R Z3989 u8 8),Z7567,Z618⟩,⟨Z1471,(R Z4849 u8 8),Z1471,Z1471⟩,⟨Z2179,Z5656,Z2179,Z2179⟩,⟨(R (R Z2892 u118 118) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z992,Z4280,(R (R Z7681 u64 64) u128 128),Z992⟩,⟨Z1592,(R Z5221 u79 79),Z1592,Z1592⟩,⟨(R u109 Z2316 109),Z5760,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R Z6994 u28 28) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7234 u118 118),(R u1 Z45 1)⟩,⟨Z1149,Z4572,(R Z7828 u118 118),Z1149⟩,⟨Z1877,Z5370,Z1877,Z1877⟩,⟨(R u49 Z2576 49),Z6206,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3767,(R (R Z7473 u64 64) u128 128),(R (R Z347 u79 79) u87 87)⟩,⟨(R u26 Z1315 26),(R (R Z4781 u8 8) u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2050,Z5507,Z2050,Z2050⟩,⟨(R u62 Z2751 62),(R Z6722 u70 70),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4013 u8 8),(R Z7601 u118 118),(R u78 Z716 78)⟩,⟨Z1503,(R Z4867 u8 8),Z1503,Z1503⟩,⟨(R u43 Z2222 43),Z5680,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2962 26),(R Z6905 u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1024,Z4365,(R (R Z7711 u64 64) u128 128),Z1024⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5253 u79 79),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z5779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R (R Z7021 u64 64) u70 70) u128 128),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R Z7274 u118 118),(R u65 Z125 65)⟩,⟨Z1167,Z4610,Z1167,Z1167⟩,⟨(R u109 Z1925 109),Z5409,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2639,(R (R Z6399 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R Z402 u70 70),Z3832,(R Z7497 u118 118),(R Z402 u70 70)⟩,⟨Z1388,(R Z4801 u8 8),Z1388,Z1388⟩,⟨Z2081,(R Z5539 u87 87),Z2081,Z2081⟩,⟨Z2827,Z6788,Z2827,Z2827⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4039 u8 8),(R Z7633 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1524 26),(R Z4885 u8 8),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2239 107),Z5711,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1040,(R Z4406 u87 87),(R (R Z7744 u28 28) u118 118),Z1040⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5271 u79 79),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,Z5808,Z2435,Z2435⟩,⟨(R Z3262 u128 128),(R Z7091 u118 118),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3654,Z7414,(R Z189 u76 76)⟩,⟨(R Z1227 u8 8),Z4674,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1967,Z5451,Z1967,Z1967⟩,⟨Z2664,(R (R Z6554 u28 28) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),Z3878,Z7536,(R u78 Z492 78)⟩,⟨Z1410,(R (R Z4819 u8 8) u87 87),Z1410,Z1410⟩,⟨Z2097,(R Z5561 u87 87),Z2097,Z2097⟩,⟨Z2853,Z6821,Z2853,Z2853⟩⟩,⟨⟨Z954,(R Z4220 u79 79),(R Z7656 u118 118),Z954⟩,⟨Z1576,(R Z5197 u79 79),Z1576,Z1576⟩,⟨(R u107 Z2271 107),Z5737,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z6970 u64 64) u70 70) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z1094 u87 87),Z4520,(R (R (R Z7767 u28 28) u64 64) u128 128),(R Z1094 u87 87)⟩,⟨Z1774,(R Z5291 u79 79),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z5839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,Z7195,(R u65 Z32 65)⟩,⟨Z1114,Z4552,Z7809,Z1114⟩,⟨Z1849,Z5324,Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3733,(R (R Z7449 u28 28) u118 118),(R Z272 u14 14)⟩,⟨Z1292,(R (R Z4768 u8 8) u79 79),Z1292,Z1292⟩,⟨Z2026,Z5483,Z2026,Z2026⟩,⟨(R u113 Z2718 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z639 u14 14),(R (R Z3995 u8 8) u87 87),Z7573,(R Z639 u14 14)⟩,⟨Z1487,(R Z4853 u8 8),Z1487,Z1487⟩,⟨Z2201,Z5660,Z2201,Z2201⟩,⟨(R u113 Z2924 113),Z6869,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z999,Z4295,(R (R Z7686 u64 64) u128 128),Z999⟩,⟨Z1611,(R (R Z5226 u79 79) u87 87),Z1611,Z1611⟩,⟨(R u109 Z2321 109),Z5764,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z6999 u28 28) u70 70),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,Z7239,(R u65 Z69 65)⟩,⟨Z1153,Z4578,(R (R Z7836 u64 64) u128 128),Z1153⟩,⟨Z1881,Z5375,Z1881,Z1881⟩,⟨(R u113 Z2603 113),Z6296,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3794,(R Z7479 u118 118),(R (R Z351 u79 79) u87 87)⟩,⟨(R u26 Z1325 26),(R Z4787 u8 8),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2055,(R Z5524 u87 87),Z2055,Z2055⟩,⟨Z2795,Z6733,Z2795,Z2795⟩⟩,⟨⟨(R Z747 u16 16),(R Z4020 u8 8),Z7609,(R Z747 u16 16)⟩,⟨Z1509,(R Z4871 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2226 107),Z5694,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R (R (R Z6916 u64 64) u70 70) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z1028,(R Z4378 u87 87),(R (R Z7726 u64 64) u128 128),Z1028⟩,⟨Z1653,(R Z5258 u79 79),Z1653,Z1653⟩,⟨(R u109 Z2357 109),Z5785,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3229,(R (R (R Z7030 u64 64) u70 70) u128 128),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R (R Z7289 u64 64) u118 118) u128 128),(R u65 Z130 65)⟩,⟨Z1202,Z4624,Z1202,Z1202⟩,⟨Z1939,(R Z5420 u87 87),Z1939,Z1939⟩,⟨Z2648,(R Z6454 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z423 1),Z3860,Z7506,(R u1 Z423 1)⟩,⟨Z1392,(R Z4805 u8 8),Z1392,Z1392⟩,⟨Z2085,(R Z5545 u87 87),Z2085,Z2085⟩,⟨(R Z2836 u87 87),Z6794,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z883,(R Z4048 u8 8),(R (R Z7642 u64 64) u128 128),Z883⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z4890 u8 8),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u43 Z2243 43),Z5716,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3031 107),(R (R Z6955 u70 70) u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1045,(R Z4420 u87 87),(R Z7749 u28 28),Z1045⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5276 u79 79),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5817,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3321,Z7099,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3671,(R (R Z7422 u64 64) u128 128),(R Z193 u76 76)⟩,⟨Z1241,Z4684,Z1241,Z1241⟩,⟨(R Z1990 u118 118),Z5458,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2668,(R (R (R Z6566 u28 28) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3882,(R (R Z7545 u64 64) u128 128),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1446,(R (R Z4823 u8 8) u87 87),Z1446,Z1446⟩,⟨Z2101,(R Z5569 u87 87),Z2101,Z2101⟩,⟨(R Z2862 u64 64),(R Z6825 u118 118),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z960,(R Z4234 u79 79),Z7662,Z960⟩,⟨Z1580,(R Z5202 u79 79),Z1580,Z1580⟩,⟨(R u45 Z2297 45),Z5742,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,(R Z6974 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z1098,Z4526,(R (R Z7781 u64 64) u128 128),Z1098⟩,⟨Z1780,(R Z5303 u79 79),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z5846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7142,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38491 ok38491)
