import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 1279072873654468628) (lf 6862900447727854010392) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399665325) (lf 1728700) (lf 103916399665325) (lf 103916399665325)) (node (lf 794719) (lf 12752191550) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 16912449564) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 828755799051681800) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 8781587017975575740452) (lf 860233) (lf 860233))) (node (node (lf 918813498284261508) (lf 13086916636) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 7379508369780556333096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1062950676525318156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260282928) (lf 8707746005082144538672) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46731190509587) (lf 1135014321366990912) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 13422461000) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 8707628896098669903892) (lf 680007) (lf 680007)) (lf 16980484317))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 950367285326413872) (lf 4228341791) (lf 4228341791)) (node (lf 1925349) (lf 134153170223166) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 109956800512028) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 6051171644292049518604) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 855787294433984550) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 1135014320024813612) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436199) (lf 8265042157312772997160) (lf 7449436199) (lf 7449436199)) (node (lf 1712209) (lf 96766553096206) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 1062952878098710578) (lf 7852564565) (lf 7852564565))) (node (node (lf 83572884127876) (lf 837748699420655632) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702859493557) (lf 8265042167208377647162) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004269683425430) (lf 91270471270436) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16980385985))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 810734797835190300) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575609) (lf 1099008065611399276) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 828755800930730020) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 114358605185036) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1098979475557613610) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 12885426211) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 112162266251316) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 8781388847497343172622) (lf 5436448785) (lf 5436448785)) (node (lf 1693418338862825560) (lf 1071971072872398928) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 711652314142883974) (lf 7084360451406527102992) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973658265) (lf 9298086860234290741312) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007709) (lf 12617826342) (lf 1007709) (lf 1007709)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 837764092583575580) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 104462731952136) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 855785095276511268) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932933) (lf 864780748853870616) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577771) (lf 10603888670) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 8707610877302113878028) (lf 130305886871749) (lf 130305886871749)) (node (lf 909391) (lf 9002812845468741419056) (lf 909391) (lf 909391))) (node (node (lf 792713258540826760) (lf 15033983072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318323159184) (lf 9298167918430513791028) (lf 97318323159184) (lf 97318323159184)) (node (lf 1008921229322158224) (lf 9003056021156922195982) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056427) (lf 1044949475376562256) (lf 2056427) (lf 2056427))) (node (node (lf 7969822186296669536392) (lf 8265006115321614434320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399648923) (lf 116011094343692) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867216195738) (lf 134151828045866) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3473689)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 7084306412609045069848) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 15839420524) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600517712) (lf 15839199340) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289445) (lf 927843783054671900) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 8560081958509419560968) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 9002776811174164250662) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828891648401540) (lf 878300893987373086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 105564391079976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 936852085981970444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 8781587024572645507120) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 1008919579315667022) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447603) (lf 123158993305676) (lf 103916265447603) (lf 103916265447603)) (node (lf 581655) (lf 8707655917696434176020) (lf 581655) (lf 581655)) (lf 139104664527037))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 7084387477402337886232) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 116011094655026) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 134154378182736) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 3473785) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251147) (lf 112155823800348) (lf 3020251147) (lf 3020251147)) (node (lf 128106595131529) (lf 828743704692031500) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 9003083055948826001446) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 837768490630152227) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228177935) (lf 9297969755648862617644) (lf 4228177935) (lf 4228177935)) (node (lf 44535523155985) (lf 107761669537806) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576181) (lf 114361827262544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966248267908) (lf 927820693310242832) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 8265069188806141919290) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 12349374500) (lf 5973385241) (lf 5973385241)) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 918821190502694940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 7231754255613330292744) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 9002776810074652622884) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 9664225296) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 6862999530218191224862) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1062952877561839658) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750792) (lf 13422362659) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 7084387492795500675124) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223377) (lf 7674611224670521081870) (lf 6510223377) (lf 6510223377)) (node (lf 206715971502168) (lf 1071986466035187820) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1261056275853262868) (lf 109960827043856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101716906541208) (lf 8265060189303468556360) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007643) (lf 129753513033766) (lf 1007643) (lf 1007643)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 837768490630152220) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 6493992579054663139336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1062950678135930916) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 1135014318682636312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8264979101420431556638) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 8707628891700623392780) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 1044936280431722544) (lf 7449976937) (lf 7449976937))) (node (node (lf 936845489248256136) (lf 107214866645050) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 12349243412) (lf 679955) (lf 679955)) (node (lf 2072701) (lf 1071984267280367720) (lf 2072701) (lf 2072701))) (node (node (lf 2080612379) (lf 8265060158517142978576) (lf 2080612379) (lf 2080612379)) (node (lf 138001528610987) (lf 116010825924622) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389402717) (lf 107763951239216) (lf 8389402717) (lf 8389402717)) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 8264916047727113371672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135012671898730676) (lf 116011094540324) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1585320401457315920) (lf 13154877508) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261111943) (lf 3441009) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716705222793) (lf 900825483422728220) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 1062950676256882696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 8707655927592038826022) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789811215) (lf 86867056025630) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485355) (lf 123156577386536) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967695) (lf 1098981672567603212) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 8781713125362212110384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 83572547584016) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995749) (lf 138552290541646) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 103366442254356) (lf 2023641) (lf 2023641)) (lf 2056383))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 7600923333064909127704) (lf 1351717) (lf 1351717)) (node (lf 21475369022) (lf 116011631607876) (lf 21475369022) (lf 21475369022)) (node (lf 1990891) (lf 130857722298476) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 1008919572671741980) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560226109437932765320) (lf 91268860657676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501035) (lf 9002803834970951778346) (lf 8389501035) (lf 8389501035))) (node (node (lf 927828394321764490) (lf 107214463991860) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328850567661961230) (lf 112161729380396) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 6510223439) (lf 130851414065166) (lf 6510223439) (lf 6510223439)) (node (lf 138554908754100) (lf 134153036562548) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1677910023) (lf 6862900443329807499280) (lf 1677910023) (lf 1677910023)) (node (lf 6936804533563976614036) (lf 7600959383852160712768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729161) (lf 114360215797796) (lf 729161) (lf 729161)) (lf 3318163))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1134993975837704220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8781289765007005958152) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 7231916400593078714404) (lf 16443580645) (lf 16443580645))) (node (node (lf 42332338626571) (lf 1008913528579162128) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926672416805) (lf 7600869293167915466782) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 828752500785184780) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 8707800044979138199594) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059469) (lf 13826023502) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 7600923348458071916596) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573321) (lf 855787292823371790) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389615675) (lf 936853188714823742) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462613) (lf 123154966773776) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 950356287525617672) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 97867943788586) (lf 2056413) (lf 2056413)) (lf 3490065))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (node (lf 57727112224777) (lf 1135006070465789980) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 7231862342004387381256) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 1044938478649671716) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 1335324) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 7600923336363444011038) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 8781442889593360089100) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944113) (lf 855787295105073200) (lf 7449944113) (lf 7449944113))) (node (node (lf 10134659219) (lf 1135014320964337722) (lf 10134659219) (lf 10134659219)) (node (lf 102816485367955) (lf 109964048269376) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 134150351650836) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436586065690716) (lf 9003056047545201262654) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671579283) (lf 864774695634042904) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 950356288330924052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 130853695766576) (lf 6241820701) (lf 6241820701)) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1597575) (lf 1597575)) (node (lf 104464276209814) (lf 102264782405656) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564735) (lf 1044951123167608870) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 15973449838) (lf 942181) (lf 942181))) (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 1008911876090232860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 1044938476770623496) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 855785095410728998) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080497671) (lf 900827139132686376) (lf 2080497671) (lf 2080497671)) (node (lf 4228259855) (lf 7379562412976084877352) (lf 4228259855) (lf 4228259855)) (node (lf 936862535504150670) (lf 7674512145478718750734) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679221) (lf 855785096216035378) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840616371454885892) (lf 756683904920027152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 7379562422871689527354) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 1098979474081218580) (lf 1728663) (lf 1728663)) (lf 137455464202430))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 9298077831044803428376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691421881) (lf 130856045215854) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990819) (lf 828753601907441700) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 92369580261406) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1663051) (lf 12349177868) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 855785095679164458) (lf 8389500973) (lf 8389500973))) (node (node (lf 9346855575561) (lf 12482723875) (lf 9346855575561) (lf 9346855575561)) (node (lf 401453) (lf 138550008840236) (lf 401453) (lf 401453)) (node (lf 5436448841) (lf 846766899428884494) (lf 5436448841) (lf 5436448841)) (node (lf 974963) (lf 1062957276547874884) (lf 974963) (lf 974963))) (node (node (lf 10671562903) (lf 7084306408210998558736) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 7600977398250670227520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 134151425392676) (lf 15101272217) (lf 15101272217)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 126455112851618) (lf 900812289282998300) (lf 126455112851618) (lf 126455112851618)) (node (lf 46734412161093) (lf 93467615510536) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 9002803831672416895012) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 878300893584719896) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532859376786243596) (lf 105563719991326) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947084) (lf 8707601870102859120652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 9003083058147849257002) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 97316510998665) (lf 1597524) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 9298059832039456702516) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 1098981672701820942) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980599027) (lf 1098982775300456510) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428007049) (lf 9297996761853464100880) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104751532957843482) (lf 14161117196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728667) (lf 107763548586026) (lf 1728667) (lf 1728667)) (lf 3293461))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 13690830876) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 828753600028393480) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 7231979450987862016036) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 109964249595932) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 900806792530427934) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 103366442188812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315529777) (lf 1062952877964492848) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013756563) (lf 918841539252813888) (lf 12013756563) (lf 12013756563)) (node (lf 1089970077883973778) (lf 123158187999296) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729171) (lf 9002749779680795328532) (lf 729171) (lf 729171)) (node (lf 16980598973) (lf 9003056057440805912656) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627467) (lf 1134990677302804504) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 14161362986) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 104465550524466) (lf 15101305037) (lf 15101305037)) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 1279072873654468620) (lf 7084261376612771282968) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139100906021045) (lf 14161576004) (lf 139100906021045) (lf 139100906021045)) (node (lf 778319) (lf 13154844740) (lf 778319) (lf 778319))) (node (node (lf 79791760605869320014209030) (lf 3309923) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160359) (lf 864793387331960860) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 846770197561163784) (lf 57729796874309) (lf 57729796874309)) (node (lf 860201) (lf 9003074047650059616292) (lf 860201) (lf 860201))) (node (node (lf 7527046280383705464964) (lf 123156241842204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 810740297540993064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 1098979473544347660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385142991847472) (lf 8781532981377116962864) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46732801122323) (lf 1008916280780783688) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987412517) (lf 123158724870216) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 6567833605142233874452) (lf 974931) (lf 974931)) (lf 16980484285))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 10201235480) (lf 319523) (lf 319523)) (node (lf 106115691405471) (lf 950373882396278832) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 129755526299716) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 1008916274136809500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 6124958620587021942796) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 882808892198256678) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 12080021539) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228210703) (lf 9298059825442386935848) (lf 4228210703) (lf 4228210703)) (node (lf 44535523156041) (lf 12349194254) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852433461) (lf 1098981675117740082) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966248267922) (lf 864770297587531792) (lf 98966248267922) (lf 98966248267922)) (node (lf 101716973625493) (lf 9298059835337991585850) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 93469494558756) (lf 6510288981) (lf 6510288981)) (lf 16913268928))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 10603446300) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575601) (lf 76974940848136) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 846770199440212004) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 89619861569552) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 6641602572536254922782) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 127552744914956) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 855787294702420010) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 12886237248) (lf 26939175837705) (lf 26939175837705)) (node (lf 532529) (lf 12080283700) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 846767998940528654) (lf 6510223433) (lf 6510223433)) (node (lf 206716105818216) (lf 1098992670636671056) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1253401) (lf 9297969740255699828752) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 1008911876090396736) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 104464745218086) (lf 761883) (lf 761883)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 918828887084204060) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 114358336749576) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 882806693040783396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 878307490654584856) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059301) (lf 123155906297886) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 6494019602851450667020) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 103366442483760) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 16912449571) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564995944592) (lf 105565599039546) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 90169885884436) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056379) (lf 1062963873886077008) (lf 2056379) (lf 2056379))) (node (node (lf 972878684850667656) (lf 9298023783451228373008) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 103916399583387) (lf 1062926485121818636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 12349472816) (lf 1810525) (lf 1810525)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 6641602569237720039448) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139101174472877) (lf 15973638254) (lf 139101174472877) (lf 139101174472877)) (node (lf 12986944728738600517712) (lf 15973417070) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3285391) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168319113) (lf 102260219002908) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 8781442887394336833544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 828759099599880230) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (node (lf 3288686631) (lf 109962437656616) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 1044938477039058956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8707908134668730171440) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074117) (lf 123158389325908) (lf 46730922074117) (lf 46730922074117)) (node (lf 101716973740197) (lf 138552156323916) (lf 101716973740197) (lf 101716973740197)) (node (lf 974871) (lf 9002803822876323872788) (lf 974871) (lf 974871)) (lf 9335178535360133824700))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 9297996766251510611992) (lf 1368227) (lf 1368227)) (node (lf 105565935583390) (lf 1062965522482430002) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990887) (lf 129757942218856) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7181017131) (lf 1008918473160097820) (lf 7181017131) (lf 7181017131)) (node (lf 128107668971721) (lf 846758103201513484) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 828759099868315690) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 837768497676632116) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600039) (lf 102266124582956) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412361) (lf 114358739402766) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461493) (lf 127555966795880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 1008885487810871312) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 9298086856935755857978) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 12617809956) (lf 6510288969) (lf 6510288969)) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 927828389891653660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 78074452492296) (lf 12953526449) (lf 12953526449)) (node (lf 7852564517) (lf 6567833613938326896676) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7084360459103108497438) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 6125057699778824273932) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 1071960076816597034) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605734408) (lf 13422362691) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477613) (lf 9297996781644673400884) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 846773496498749454) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056315) (lf 1099008063799459948) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853262856) (lf 112159850332176) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105565532782744) (lf 9298077857433082495048) (lf 105565532782744) (lf 105565532782744)) (node (lf 104576584825608356753915930) (lf 130853024677926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375377))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 864790088797028380) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 828752500516749320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 1098979475154960420) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098442) (lf 89620801110044) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 9297996769550045495326) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960662733) (lf 828759097855049740) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976913) (lf 1062950678941237296) (lf 7449976913) (lf 7449976913))) (node (node (lf 936845489248239752) (lf 1008908582051905594) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11289668610479358230546) (lf 12482936890) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728707) (lf 12617678868) (lf 1728707) (lf 1728707)) (node (lf 14020088513050675347548) (lf 1099005865044639848) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378251) (lf 711652306021744664) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 116011094360078) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 114361021104176) (lf 6510321693) (lf 6510321693)) (lf 3473693)))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 1138823) (lf 1138823)) (node (lf 105014032031887) (lf 98966247473176) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671898730668) (lf 1062965521542905892) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15101305041) (lf 13960183888) (lf 15101305041) (lf 15101305041))) (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521225897) (lf 918839882200645660) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 1098979473275912200) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541313192) (lf 9002803832771928522790) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5301739535) (lf 86867056287774) (lf 5301739535) (lf 5301739535)) (node (lf 4228259879) (lf 138549740404776) (lf 4228259879) (lf 4228259879)) (node (lf 113813078204559) (lf 8781713105571002810380) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 9003074054247129382960) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 7084234350616960499728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 15033172052) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777815) (lf 882806691967041556) (lf 1777815) (lf 1777815)) (lf 2023663))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 864774696976515096) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028272) (lf 116012436914256) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 134156257230956) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 1135020364117164060) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262138234951729288) (lf 93467883945996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 828760199379959850) (lf 7315742797) (lf 7315742797))) (node (node (lf 927828394321764486) (lf 1008913530995081268) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450033) (lf 113261241024556) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 134149948997646) (lf 53331750412305) (lf 53331750412305)) (node (lf 134706416615604) (lf 1044939579503476798) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2080563219) (lf 7084261372214724771856) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 900825484228100160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 127554355527716) (lf 5973286937) (lf 5973286937)) (lf 3326211))) (node (node (node (lf 1006706695) (lf 3440973) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 11274616860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 828743704423596040) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 8560081973902582349860) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 107212584484888) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416781) (lf 810734799982854174) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 846766899294666764) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8781587021274110623786) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316511015049) (lf 688163) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477585) (lf 864790090139303988) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 882808890587643918) (lf 114912858284177) (lf 114912858284177)) (node (lf 8255332411) (lf 1044939579771912254) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462601) (lf 138548129792016) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834533905444192282) (lf 116010825875464) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810587) (lf 12349423658) (lf 1810587) (lf 1810587)) (lf 3522833))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128457) (lf 12482723868) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 8560027915313891016712) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 1062952877159186468) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 1597468) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511117) (lf 864777995511398430) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 828760197366693900) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449747505) (lf 882808892869345328) (lf 7449747505) (lf 7449747505))) (node (node (lf 10403094675) (lf 900825483422728227) (lf 10403094675) (lf 10403094675)) (node (lf 133603213615283) (lf 112163071557696) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 6493992585651732906004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711436585663037532) (lf 8707800059272789360708) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579275) (lf 918817891967795224) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 116011094409236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 134152230699056) (lf 8389369933) (lf 8389369933)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 1204363) (lf 1204363)) (node (lf 104464276209806) (lf 105563317338136) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592315) (lf 950357389721616432) (lf 4362592315) (lf 4362592315)) (node (lf 942187) (lf 16376103028) (lf 942187) (lf 942187))) (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 1135012667535654940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 1071960074534895624) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1044936279760633894) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794823) (lf 1008913530189774888) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449485327) (lf 864783493069537320) (lf 7449485327) (lf 7449485327)) (node (lf 1071971074416656526) (lf 90169483231246) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566565) (lf 882806693980307506) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 774698303697944592) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 7527136375461634375738) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023623) (lf 1098981673104474132) (lf 2023623) (lf 2023623)) (lf 2072801))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 1008889885857841176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 134154580099188) (lf 106115691421873) (lf 106115691421873)) (node (lf 8929278100447367282850) (lf 846768000416923684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 7084306415907579953182) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 12617613324) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 882806693443436586) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175854093) (lf 12483584058) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477609) (lf 102266661453876) (lf 4362477609) (lf 4362477609)) (node (lf 44535388905489) (lf 7010501416418004992014) (lf 44535388905489) (lf 44535388905489)) (node (lf 974951) (lf 1098986073566904388) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 8264898028930557345808) (lf 10268893319) (lf 10268893319)) (node (lf 9002857885867424645268) (lf 8265060184905422045248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564270233) (lf 93469628776486) (lf 14564270233) (lf 14564270233)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 1035920284480454790) (lf 92364614205468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 96766150443016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 828760198977306660) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 10200834072) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 109961766567966) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 8781388846397831544844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 828760199782613040) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 15033172003) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751733905) (lf 9298077846437966217268) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 8781532962685419290638) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980599019) (lf 936856487249707076) (lf 16980599019) (lf 16980599019))) (node (node (lf 828746454143238280) (lf 7379562399781945344016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559987) (lf 950349690724188172) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056395) (lf 114360618450986) (lf 2056395) (lf 2056395)) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 13825064988) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 846767998537875464) (lf 13893165191) (lf 13893165191)) (node (lf 860263) (lf 7674728330355460833316) (lf 860263) (lf 860263))) (node (node (lf 112711552868493) (lf 112163272884252) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 1134993975838146590) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 882806691430170636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 1071960077219250224) (lf 7047094321) (lf 7047094321))) (node (node (lf 7748434236364146507923) (lf 927847087293972544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 138551351017536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 828753600833699860) (lf 729159) (lf 729159)) (node (lf 16980549869) (lf 8781713142954398154832) (lf 16980549869) (lf 16980549869))) (node (node (lf 837756402512576650) (lf 6346391613663047041048) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557187765) (lf 14161412144) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980386013) (lf 129754318340146) (lf 16980386013) (lf 16980386013)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 9297870665461944008728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100906021037) (lf 14161674320) (lf 139100906021037) (lf 139100906021037)) (node (lf 778271) (lf 13960151120) (lf 778271) (lf 778271))) (node (node (lf 79791760605869320014209028) (lf 3342691) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716705222821) (lf 900822184887795740) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 828759097586614280) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 828755801064947750) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 123158389325852) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488486540) (lf 8264952085320225423400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806735) (lf 855787292689154060) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657384043480219696) (lf 8560226095687728234544) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 15944596496389) (lf 1008918479804039244) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 138551887888456) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 828759098391920660) (lf 679959) (lf 679959)) (lf 16980353213))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 1044951123838697520) (lf 12953575611) (lf 12953575611)) (node (lf 1876163) (lf 127557308317776) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 1135017065582231580) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 846754804666581004) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 936852087726800934) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 12080144436) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600043) (lf 9298167911833444024360) (lf 7449600043) (lf 7449600043)) (node (lf 53331750412365) (lf 12617629710) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 8560145031993947045938) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810731505810817156) (lf 900799095143366672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 9298077849736501100602) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 96768029491236) (lf 5973385289) (lf 5973385289)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 864777994168942620) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 828739306377019400) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 7674611236765148987428) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 107212047613968) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 94568603549726) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 129751768203276) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 936852087995236394) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398541) (lf 12885450816) (lf 44533509398541) (lf 44533509398541)) (node (lf 401425) (lf 123157382692916) (lf 401425) (lf 401425)) (node (lf 53331750363153) (lf 828755799454334990) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716105818200) (lf 1062977067757174888) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1261021641035644936) (lf 102264245534736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532881064) (lf 1135012667535818816) (lf 105565532881064) (lf 105565532881064)) (node (lf 1007691) (lf 114360350015526) (lf 1007691) (lf 1007691)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 94563637493788) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878649893058) (lf 127552476479496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 936849888569327652) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 107212584943640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 138549069316126) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 828755799320117260) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 855785096081817648) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105564995911824) (lf 109963645616186) (lf 105564995911824) (lf 105564995911824)) (node (lf 696403) (lf 93468420816916) (lf 696403) (lf 696403)) (node (lf 16846315707) (lf 1071971073140834384) (lf 16846315707) (lf 16846315707))) (node (node (lf 972878684850651272) (lf 7527172381168909221904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015911276715) (lf 1098994316951322636) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 12617908272) (lf 6510321749) (lf 6510321749)) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 94568200896536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905971885) (lf 16376291444) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348696) (lf 16376070260) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325703) (lf 3375473) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 1008908577555300380) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 103366442156040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542600) (lf 846773498109362214) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973579) (lf 10940039198) (lf 1140973579) (lf 1140973579)) (node (lf 4228259883) (lf 113260972589096) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929432590) (lf 1062952875548573708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 8781695110963702595632) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 138551552344148) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 13825114190) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777875) (lf 828760197903564820) (lf 1777875) (lf 1777875)) (lf 2056439))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 7379562404179991855128) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 14161510584) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 130857453863016) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3959775243) (lf 1135019264605519900) (lf 3959775243) (lf 3959775243)) (node (lf 8560262142083443769540) (lf 8707529812508821061644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 846773498377797674) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 864790088797028387) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449403407) (lf 105564659515436) (lf 7449403407) (lf 7449403407)) (node (lf 5436465225) (lf 127552879132686) (lf 5436465225) (lf 5436465225)) (node (lf 138554908754148) (lf 129754990051436) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677910035) (lf 1134986279256293392) (lf 1677910035) (lf 1677910035)) (node (lf 134702859460757) (lf 1008908577555513402) (lf 134702859460757) (lf 134702859460757)) (node (lf 794713) (lf 104464611000356) (lf 794713) (lf 794713)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 86867055984668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305118384) (lf 6051171642093026263048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 828759099465662500) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 878304191582781456) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7379508364282998194206) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 6272631652368769122316) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1098981674580869162) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 13423370312) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 7379562419573154644020) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 8707655914397899292686) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389615731) (lf 1099009163311087726) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261056275853246472) (lf 113259361976336) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864792845361676440) (lf 9298086864632337252424) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810643) (lf 134151559610406) (lf 1810643) (lf 1810643)) (lf 3440913))) (node (node (node (lf 22541129293831) (lf 3391835) (lf 22541129293831) (lf 22541129293831)) (node (lf 26940786647049) (lf 98961684070428) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026932878448541828) (lf 846766899026231304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 882808892064038948) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136196747268) (lf 98959536447516) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915728511141) (lf 7379562407478526738462) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 846773496364531724) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976881) (lf 1071957878195994672) (lf 7449976881) (lf 7449976881))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 11289920812058490978322) (lf 123157785346106) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 127553281785876) (lf 1990867) (lf 1990867)) (node (lf 1711436586065756268) (lf 1071986466303623276) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3959660571) (lf 10200776728) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 1098994317085540366) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 127555160834096) (lf 6241820749) (lf 6241820749)) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 7084360455804573614104) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022429913260) (lf 116010826121254) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709823844560) (lf 15570796648) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289417) (lf 927847081589604380) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 882808890184990728) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108407095464) (lf 828760199111524390) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 2080497675) (lf 1008913529518686238) (lf 2080497675) (lf 2080497675)) (node (lf 3288653839) (lf 7084387486198430908456) (lf 3288653839) (lf 3288653839)) (node (lf 131405532717199) (lf 9003074034455920082956) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566579) (lf 9003083061446384140336) (lf 8389566579) (lf 8389566579))) (node (node (lf 83418980732527781374738436) (lf 7600743184681767469072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460787) (lf 16912449620) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728711) (lf 936849887495585812) (lf 1728711) (lf 1728711)) (lf 2023615))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 9298023787849274884120) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028272) (lf 127557510332520) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 134156391448686) (lf 1925283) (lf 1925283))) (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 123151745450012) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443769480) (lf 96766418878476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501029) (lf 8707664936990316838954) (lf 8389501029) (lf 8389501029))) (node (node (lf 927828394254614662) (lf 1135006073083625524) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703017) (lf 11543412780) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 6125057700878335901710) (lf 5436465169) (lf 5436465169)) (node (lf 138554908639412) (lf 1062953978012991550) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2080563207) (lf 9297870661063897497616) (lf 2080563207) (lf 2080563207)) (node (lf 9002857885867424759956) (lf 8265042170506912530496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 729113) (lf 129753378816036) (lf 729113) (lf 729113)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 127004935774343) (lf 837761893560287260) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 90169080578056) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 8707655926492527198244) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 878294296514854936) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 7231862344203410636812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 8707908131370195288106) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114908697059465) (lf 1335380) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766697) (lf 8265006135112823734324) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573265) (lf 936852086116188174) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255266875) (lf 1062953978281427006) (lf 8255266875) (lf 8255266875))) (node (node (lf 101715094446217) (lf 7084387473004291375120) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909034) (lf 116011094310920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728715) (lf 12617859114) (lf 1728715) (lf 1728715)) (lf 3178773))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824421) (lf 12885426204) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 8781388844198808289288) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1071960076413943844) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 107214866432028) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 8265006123018195828766) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 846774595876175884) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 936852088397889584) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013707411) (lf 900825489529700416) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 113262583201856) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762089264516544363790356) (lf 828752501322055700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599029) (lf 8707908152260916215888) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550660251) (lf 927825091356753944) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 1062965520469164052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 12349489202) (lf 6241755165) (lf 6241755165)) (lf 3440927)))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 104464276177038) (lf 109961363914776) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738356244511) (lf 116010826203184) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 114361960628286) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111941) (lf 3309941) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 918844280247222300) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 1062950678270148646) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301854223) (lf 1134999476013858856) (lf 5301854223) (lf 5301854223)) (node (lf 4228210727) (lf 8265006128515753967656) (lf 4228210727) (lf 4228210727)) (node (lf 1071971074416623758) (lf 91268994875406) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566549) (lf 1062950679075455026) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190661) (lf 810727101253779472) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 8265006138411358617658) (lf 103916265447589) (lf 103916265447589)) (node (lf 1630359) (lf 8560145015501272629268) (lf 1630359) (lf 1630359)) (lf 2072769))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 1134990677303263256) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 1062965523690389572) (lf 12953575613) (lf 12953575613)) (node (lf 7315726437) (lf 8560036937906308562980) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 7527028273677414498334) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 104463000387596) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 1044936280029069354) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 12482797626) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 105565196386356) (lf 3288670225) (lf 3288670225)) (node (lf 6510223437) (lf 7231862345302922264590) (lf 6510223437) (lf 6510223437)) (node (lf 2023667) (lf 1044949475108126800) (lf 2023667) (lf 2023667))) (node (node (lf 10671546515) (lf 94567664025616) (lf 10671546515) (lf 10671546515)) (node (lf 106115288703145) (lf 9298077853035035983936) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866572952) (lf 96768163708966) (lf 123159866572952) (lf 123159866572952)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 126455045701766) (lf 1134999473395925020) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115941660810297348) (lf 12349145096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 846774597486788644) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 10201096216) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511147) (lf 112160789856286) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 828753600296828940) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 7010564485504485965872) (lf 7449960527) (lf 7449960527))) (node (node (lf 114910844559501) (lf 15033720928) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446778294416) (lf 9298086853637220974644) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085524113) (lf 8707800029585975410702) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980598971) (lf 1044942878306795588) (lf 16980598971) (lf 16980598971))) (node (node (lf 972861642219094152) (lf 7527136352371890192400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559979) (lf 950357387305697292) (lf 105016045559979) (lf 105016045559979)) (node (lf 1663131) (lf 127554758180906) (lf 1663131) (lf 1663131)) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 688156) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503777927) (lf 8560036922513145774088) (lf 15503777927) (lf 15503777927)) (node (lf 860261) (lf 8781532974780047196196) (lf 860261) (lf 860261))) (node (node (lf 112711552835717) (lf 113260637044764) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884109) (lf 94569274638376) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 936849886958714892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479568) (lf 1098981674983522352) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1220629) (lf 107215269298240) (lf 1220629) (lf 1220629)) (node (lf 1089973376418857106) (lf 112163608428616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 828755799856988180) (lf 974937) (lf 974937)) (node (lf 16980549853) (lf 8781713156148537688168) (lf 16980549853) (lf 16980549853))) (node (node (lf 1279038238836817932) (lf 6641539518842936737816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557187757) (lf 14161428530) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353229) (lf 134152364916786) (lf 16980353229) (lf 16980353229)) (lf 3178789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 92369177608216) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557138605) (lf 15570985064) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 15570763880) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121808009) (lf 918836583665713180) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 846773496096096264) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 846770199574429734) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 138551552344092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 102265856147496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 882808890453426188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 8707800048277673082928) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 1135019269370642508) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 13690896460) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 846773496901402644) (lf 974919) (lf 974919)) (lf 139104664527069))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 138548666662936) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 1098994319367241776) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 129756331606096) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959791659) (lf 927853678659469340) (lf 3959791659) (lf 3959791659)) (node (lf 119310502109321) (lf 8781289767206029213708) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 1098981674312433702) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 13087703092) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436175) (lf 7527082324569524437036) (lf 7449436175) (lf 7449436175)) (node (lf 5436465229) (lf 104463134605326) (lf 5436465229) (lf 5436465229)) (node (lf 112434676543674628493180980) (lf 104466222612542) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 98966046916740) (lf 918813493921284112) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025301) (lf 927843783457488954) (lf 134702591025301) (lf 134702591025301)) (node (lf 729173) (lf 97867541135396) (lf 729173) (lf 729173)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 900806791724777500) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 846753704886501384) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 8707628904894762926116) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 9663963152) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 98966650126366) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 130851279847436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 1044938479052324906) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605750796) (lf 13087801408) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 138550545711156) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 846770197963816974) (lf 5436416017) (lf 5436416017)) (node (lf 206716105719896) (lf 1099005864776204392) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 10330573011789929414664) (lf 105562780467216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532881048) (lf 9298167925027583557696) (lf 105565532881048) (lf 105565532881048)) (node (lf 614427) (lf 127554489745446) (lf 614427) (lf 614427)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 12080021532) (lf 26940786663433) (lf 26940786663433)) (node (lf 918844288368394372) (lf 6125057697579801018376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 1044936279626416164) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000833945388945089052676) (lf 1008913529116033048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 7084387480700872769566) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 846770197829599244) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 936849889374634032) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 936845489248256140) (lf 878307492936286266) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864788446778294416) (lf 112162668904506) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 942163) (lf 97866467393556) (lf 942163) (lf 942163)) (node (lf 16846250171) (lf 1062977068025610344) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 14161133582) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 104465416306736) (lf 6510321741) (lf 6510321741)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 6862963498122637312024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044787683500) (lf 950356289404665892) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1585320401457348688) (lf 12752224318) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370119) (lf 3408241) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 1135009369000722460) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 1044936277747367944) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108541542568) (lf 8560081975002093977638) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2080514063) (lf 13087522846) (lf 2080514063) (lf 2080514063)) (node (lf 3288686607) (lf 11274977320) (lf 3288686607) (lf 3288686607)) (node (lf 131405666967755) (lf 1071960074803331084) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 9003056039848619868208) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509573) (lf 1135030264486920288) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025331) (lf 123159127523406) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777863) (lf 846774596413046804) (lf 1777863) (lf 1777863)) (lf 2056431))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 7527136356769936703512) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 129756533555308) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 134155988795496) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 113255335444508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7969930299079227113608) (lf 90169349013516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 8707655929791062081578) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 864790088998453300) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600015) (lf 109962706092076) (lf 7449600015) (lf 7449600015)) (node (lf 44535523123217) (lf 129751902421006) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135041812513980596) (lf 130854501679214) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080579607) (lf 86871082516496) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 7527172407557188288576) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 107763145932836) (lf 6510288921) (lf 6510288921)) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 1008893184392282140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 846754804398145544) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 846773497975144484) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559947) (lf 878307490117713936) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 7527082316872943042590) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 6493992581253686394892) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 8560226092389193351210) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316511015053) (lf 13691805772) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477609) (lf 7527136372163099492404) (lf 4362477609) (lf 4362477609)) (node (lf 114912858316945) (lf 846774596010393614) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615723) (lf 882809993186279486) (lf 8389615723) (lf 8389615723))) (node (node (lf 84122774184073) (lf 9664364560) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 1135030259721961556) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 96768432144426) (lf 1810635) (lf 1810635)) (lf 3457297))) (node (node (node (lf 22541666164743) (lf 3490139) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128485) (lf 1008905279020367900) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 7010501413119470108680) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 936852087592583204) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098436) (lf 286748) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 7527136360068471586846) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 8707655913298387664908) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 1098979475960266800) (lf 7449944145) (lf 7449944145))) (node (node (lf 3422724115) (lf 1135009371618508858) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 138550948364346) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 129752305074196) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756252) (lf 1099008064067895404) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3959676955) (lf 837753097467166744) (lf 3959676955) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 14161182740) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 129754184122416) (lf 8389369941) (lf 8389369941)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 87421510402190) (lf 9297969744653746339864) (lf 87421510402190) (lf 87421510402190)) (node (lf 1135012671898681516) (lf 116011094556710) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876645) (lf 15839232108) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3506545) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160329) (lf 105558753935388) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 936852085713534984) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 103366442401830) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 43432789794827) (lf 43432789794827)) (node (lf 7449485351) (lf 8264979106917989695528) (lf 7449485351) (lf 7449485351)) (node (lf 1071971074416656582) (lf 846758103335731214) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679253) (lf 103366442500146) (lf 7852679253) (lf 7852679253))) (node (node (lf 83418980840614172431630340) (lf 711647907975233552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 1062950677062189076) (lf 2023635) (lf 2023635)) (lf 1958079))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 900803493995544600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369008) (lf 129756533588076) (lf 21475369008) (lf 21475369008)) (node (lf 1990851) (lf 6494001601647080685604) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 1135030259721961500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443753096) (lf 97865930522636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501005) (lf 103366442434602) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 1135014320561684532) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 123156845821996) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 828752500919402510) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1098982775032021054) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 92368640737296) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 9298059838636526469184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 130852890460196) (lf 15101272265) (lf 15101272265)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 92370185240710) (lf 864783491727163420) (lf 92370185240710) (lf 92370185240710)) (node (lf 1613893) (lf 91268592222216) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8781442902787499622436) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217674763) (lf 878296495538143256) (lf 42334217674763) (lf 42334217674763)) (node (lf 11068532859376786292748) (lf 102265185058846) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344237589254090412032012) (lf 7674584201973245181964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 9003074050948594499626) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114910844559503) (lf 688195) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 9298023803242437673012) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085556937) (lf 1044938477173276686) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072827) (lf 1071961177536184382) (lf 2072827) (lf 2072827))) (node (node (lf 119309428007061) (lf 8264979093723850162192) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957909018) (lf 950340894631034892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 104465013653546) (lf 2056403) (lf 2056403)) (lf 3277077))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335525) (lf 13422362652) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 6494001586253917896712) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 1098981674178215972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 107215269134364) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 9298023791147809767454) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 8707664920497642422284) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315726385) (lf 1044938479454978096) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376486105250) (lf 12885590080) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 102762974726248130400632852) (lf 846766899831537684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599021) (lf 8781695128555888640080) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627475) (lf 1008889885857382424) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 14161313828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369885) (lf 12617924658) (lf 8389369885) (lf 8389369885)) (lf 3473695)))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 116011094638640) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 127556100358206) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 927851479636181020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013061) (lf 78074720927756) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 1098979475289178150) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 918841537910636588) (lf 87420906365067) (lf 87420906365067)) (node (lf 2886000655) (lf 7527172394363048755240) (lf 2886000655) (lf 2886000655)) (node (lf 1071970524325265550) (lf 93468018163726) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566517) (lf 1098979476094484530) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 9663905808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 7600959380553625829434) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023575) (lf 8781587009179482718228) (lf 2023575) (lf 2023575)) (lf 1843393))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 756691601501437980) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691389105) (lf 1071984268823871592) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 6494019616045590200356) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 756691604454309918) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 107761535320076) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 1062950678538584106) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 26939175854089) (lf 13087752250) (lf 26939175854089) (lf 26939175854089)) (node (lf 401449) (lf 109963242962996) (lf 401449) (lf 401449)) (node (lf 53331750395921) (lf 7674584203072756809742) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023655) (lf 1062963873617641552) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 98965710602256) (lf 10671546503) (lf 10671546503)) (node (lf 106115288703129) (lf 8265069192104676802624) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 12349390886) (lf 761931) (lf 761931)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 11543085084) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 12617580552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 103366442385444) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 878304192119652376) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 113260301500446) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 846767998806310924) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 8707664940288851722288) (lf 7449927759) (lf 7449927759))) (node (node (lf 114910844559497) (lf 15033172035) (lf 114910844559497) (lf 114910844559497)) (node (lf 105564995944616) (lf 1008905279020630068) (lf 105564995944616) (lf 105564995944616)) (node (lf 1008921229322190992) (lf 8781695092272004923406) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056435) (lf 1071964476071067716) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667668) (lf 7600923328666862616592) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648939) (lf 116010825908236) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 129753781469226) (lf 2056347) (lf 2056347)) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3539297) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 15033171996) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 8707610875103090622472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258185) (lf 8707800041680603316260) (lf 7047258185) (lf 7047258185))) (node (node (lf 774698310208405636) (lf 10939432988) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 98967321215016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 1044936278015803404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479536) (lf 9002866888664269963312) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 15944596496403) (lf 1008911880586788928) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 113263120072776) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 846770198366470164) (lf 729111) (lf 729111)) (lf 16980549821)) (node (node (lf 10478164980977407000588) (lf 86871619387416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139101174472891) (lf 1728696) (lf 139101174472891) (lf 139101174472891)) (node (lf 138553499295948) (lf 1540280) (lf 138553499295948) (lf 138553499295948)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p29166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d687688b4a07f18141a0810f207e10ca880c43121ce43fe82b882ca1fb43143a250dd8aca062486e50fb83ea087a87cc71f208142760f6909ca1ef03740ff50f5897a1782879c41b20c943c62ee8500a07716b47c08723207543be0c885f10e46410a876c8b7114543ae3f6887d117943a62f88189035e411a873c75121cb1c7c3b7509fa13e1d02871c6931c2943862e885d307e5437e2b290dd8e3a15da86dc7f90419436630090ad21af21ec43e88332165435630090cd2159434e0be8200a1a3106c21850cf81ba080a866c87b10fa20cc865c41f086143260508fa4a18f1ba43b550c59f42228a861c093010e0092860c75110c1410630085ad0bd24102411c8b7104542fe4518744a17b1cf439f863aa177418c21a50b98d02381a41ac8371069217644a885ca16f062438e9046a16b01dc0e550b386a610da858c189039142be1df81daa15b16b42f5860ca15710a47c350a98b62429e34087468c1316ac2a18608a14b049c7cb50a38ada1782850c0bf0049427e2c38490a13b061c100509b8caa092a84cc59f212f108c7c3505d8bd64172838c82b1066230443e87f110f641c41065095833600923fdd05d035e21fc10688370ff5424e2fc855b0c2942462f585af20ba0724847c8770fbf229c3ef5037a06e0832846c8b7116a1dc2845c82b1066230443e87f110f608342e1860ca0d741ac3f850898a221b9a830c043033e006c083475f8ada1d7c38847f98ff2418421950878ec610a43cc5085824e1462841c54f097a13ea81fc833207e083a840c64f0da141fe25c8500a0fb0d0c21b507b90fa21ea83cc17506e941de0f68200a0eb08043eec7e70fb902b623b85a0815702ac00480aca0e70d0421950718afe1832837c18920871594821506d8ea21dba835c8c110e541a60f9811f042d411e2d48565208d419e7c090658862418e43d906190fa20ca82fc1f51f0e0fcc0de8378a09b0644826505d8b5e183282dc3430865416623984b4a0af22dc45a50558c0a10740f7820ca0a722e44318576a0a321d47c0486190ce21f445e876e908f218445b8846a09f3e6c7c04863914e218a826c5f1209715942d1857720933e8c7c050478aee0724822c861116e1f72821c57710c6229c3f4c7e9040141063b7860d1f373e6c45a503f90fa1fe23f3c8b70fcd40f60348148a0771d1481cc87b10fa22aa81bc4310fe22304415503584021f963f888c10fc940ce0dc8f86a06307cc10c4237807208da817c5b5039519d605e86d88ce719d433985a0a05b18c431a817906f540ae0218106a05322ac3f1c87d0fc5409e40c87fca04b193c34750238ca21a3a810c64f0da5407e11680bd05d20af280ec14f01fd406e35080bd05d60af27f6c66d1fd9042606385e0820b04140058108a0331a8415c50178c9e19b4140868ea02b1e0c20944a58ca61292809c77f0f454046095900f80ba1682252c4a50d19403606182baa01719ac257484190e22102804c8070ff9401e083900589ca13dc2f0500382ea010c0cf50018d321afa21fc43f06c93ffe23b80249ffb18ac311868e9ff7113c2b8845c9ff308bc314863104ba00541be4ff7845e004c00d825d0c560df27fac175034d3fce058813b01c93fc634d86d09fdf07e40fb80249fdb017c12e47c391621f0a3d2c7a5000d3fae0fb83f28f4f1e9c0034fe98cb61b427f3c6a90bc111b622884f508d93f9622786490ae2117a7f1c22900920ea41284fe189e213842f04fdf8faa20664578818913b176c27f47b18f6222727eec45108d9226e227845f0e4e20fc445889a9fb708a402282f90491222602f825a8f6b1ed44444807915e201a7ecc229009a198412746438c86113c01984d308be1c9435f4fd78cce1a3a442c61d0f6a22127eac69d0d3e17827e9c01b05620dea7e8c77f0e5d3f3e336868e903b1a8415d47ad8f5a20727e6c451009a1984234480d88a20134330846a8fb3065c3d8c7b10fb1140e457880c89fb140c2e784fc8f8f21c43e34fcb8f8a20f644f883c9f931c2c1bd4fc784520134330824c910f221c3ffc89f0ffd3f16323803504753f0e35580c905791f063e0883901da064422f46d98d4e0aea36ac6d50c421b627e0c7cb1f7f23043f841338cce3e22098c131002604ca7dec70b07321cca7ddc38f078d3ee615082990caa1a327dbc0c90bc13ed638586510e593ece06186a1057d3ec621a88a5114e20ba425c89510951a562db855d0c291a4e34a861f0d2531ce134826118e53ebe2a68fad897a1462252c4a5092e16827d5c6a70dcd3ea67d486fb0df23d127d4cee90dea3baa3b2c7670eca18ea352cf8b043e12de0f98024896312dc2c784b08d471a9435185e09f4f16ec0f04fa58b76078a7d1c8751f4322dc4304f9f8bd607fc3058f9d8fce3e6e45b88749b5f36bc1428de89f3332bc1428cb490bf08a4115829e8f1b16843c685e08f6f1edc42f4f9788e612f42a585189f2b11cc28e4f9388e6154428c4f918eba1e2a7c7c6a7057d3e3631586310e1e1b9c3cc43f183da0f5a0f2c6ab0bc1076e0f2859303b50fbe1f885df07dd3e2e0de81f1043d3e26328868c9f0f07d410c4f858dde1bac7b34f8383ba077c04f83c49f0318042d185e50c1902fe05d80bf0bc13dfe31a86210092094266ac17506f131c61108236989331c4018802b189131c666a802918e1) (ReplayFast.packedGroup 6 0x47ae34d86d2a3d3199c37350fda1fa15da8f3d1690ed547964248490a39313642e2876a891b472424651e38bb614028f0c4d923bf21543f551dd802a067a056c05d0159476e8a885e0a3b313bc08151218e2644828ebc1c923ab162c3a251d3808200ec27e51d1808603fa8e7c01b033d47363288f89239718ac39648af81861b6242dc7f510b622ba8e4c5890395471e2b88740a38b1abc38051c38d46145426351c188e614628dfc4c109f546f62388508a377010423351b98e3a427e340909ea36f161c3a051b5868a05228d9c6570da146c625f85e0a35f06bc0f4820aa35b179438e8f8123573e8c2b951a98bd618340f488731f7e082a8d3cfa110ea18328d2c85510c9468e2f28723231146862ba8fa1233f21d430548478bda11644238574a33b141c37e87b78f6e225a8cbd1970f31466e0de8024a23344643b751998d6e1c028cbc6db0a19465645c876ea327197423450c5a18a15ca8c8c4bd0a2d1cd6370850c8e631cd43118730a31f16a438e85ef217f15dc8238fa10b1642fa8c6c5c70a11462e2f2871d2313182c7d18576a30f06f40bd51858ce209728bdc6a30dcd44f60858508a25f1ebc43550ad8fbe21442da913d216142462fb906ca11716d40c490dd208a071a83fc0bd020d412e82587408fab1e943ea5071809a1984128506fa0720db2825c5870915406634087489fa716d41b64fc58dc2141a7cfc4bb0a0d3e362e2877084a7094c0744c738ca61192129c2530f892306238811d115d22de3708700909f149c35b84d50a0e216442748b18c0641fa3e0c44f0f8122be301917a914f17c489748a58c02424244fc6012115226e2f8906e912b1804838488b8c92226a441c6011f3d22063868f8c90fb179482542378c9a08da438c601215921be116901890db099c6394837803a3f4a308c2211f89083e302820e86db18043084227844e0db21b7c22706dd0dae113836a855f0894157445b889e116a22ec44f08b9117e227845e846b088411a423b844208ea284c6030a1115de2b285768ae715942b9460f8c02183a105c6050415084630282108a1b180c28645078c06141a285c6030a1508e61108238904f20dc41345cb90fa172a3e8c87d0fa11fb643e87ec909b21f44264253913e094a3d3c8b10f4d20ee458883a90ab225442a47cf912a1f3a428c8a711491eae45b87aa908722dc4284815916e20523d9c8c10f6520864608820902f230440b48299052210a3dec8710f791f5e44587d68c3b22bc30e47a5915e1e9230ec8810c3921ae441861c8b9721bc2e547b390d6172a3d5c86d0b95001e3d980068f531eac00342538f52001a111c22304a518263008608a30719447e8420d8c0a0832305c6010c154606385817706f145fe0dc8218a29716ec8a55079845e41e27f2c0371fc93fb61158feca01b08b480648898456222233ac22d0ce93ece1168fb29f7b197c7de4fc9845e3f228bec6711f553e3e1168f8e84a308a4128424f8452093a232c45108c911ae228846a8e2315b4388417b8ade05ea125c22904950936114824c849308a4124425d8456097215bc22d056d096e115825a84b308ac12c42578456095a263c455098d119e228846688d31144234447f88a611fa15fc22d057d0ae611682b8857b08b415e42bb845a0aea1bdc22f06f50df6117837c86f308bc1bc4375845e0dd21bbc22f06ed33561178cd4a2c716dc8b1475f8e7a1d7a80dc22d20353f0e1168fc2a2f7082c2e38508a2f311cc2a984b4a2ef12f427f51758ca21cb4315868e90470e1c72f47f390461fca8b9c4b9019a13fa8b8c571184d414e3929052a2df0d44381516d8bee41da8b0c72522c145ae45e885790fa215a829c5650bee414a8b4c8671179414e3b7819120a5211e423848aa0bb180482e5167823e048c01250dd8b6a17dc86e514d8b6a01ec343914ca2cb16e43d151638bf2155c30a51618bee44ba306c6010c19457e3a89040a2bb17e42a684f8a2b718140d7820ca2b317c40c49076a2af150c381509b8452426a8aac6830fe1454e2fd8694a2a31d6c3ac863aa29f174c2ef878a9093229c424508fa11e07123f7c8370fdd453689e81caa29706e405081dc9037227c40d5149a0721d1a660c0dd1981451e19f8ee8a0ff1bf428386af20fd45162c38746a10b11cc2a99084a287033426c514181f200922bac5650ae9445e88b8436a27f061c2f88723208d436e30290da8fe3181421a882b105e230445387f1114a083489ec58b0e8d44ee3f3882ca273223438147cd8292212445387cca26f11c4248513590b21f2a87bc5f521ed44ce3829131914a229c44850438be2410a897c191208544b622c848aa25706441005129870a08023d7c00710e21eba3fdc5eb03d218143fd46d9845a1b62893c1af039144960fc84c10bc101d603a81caa24726f406e8b30a24315940be8576a23f0f140ed511d8b3a0772886d10d1151219e43e88668fa720dc3e9511b8fb621664608858903b00ec07f41cd845a20720e2c1cd0afe071288cc5c90b82080288bc1c9222b1f7c41751138aca169c0c887230be215da888c0dd0a52051a887c835086d44363818893912a224a43dc87b10fa20cc21b51078c02441a885c429206542c62d490b0a21306e410b81e303be047c0cd90c2a20f42ec856510583120802881c1af21db107c81bc605206d)) (q (ReplayFast.packedGroup 6 0x1a6c3389088a6af00c463853559f9a11a402082a2a6a720a43df53518b72424a9a7c6e10a62142a9a6c70b06f14bb601d814d25d94d2e73483811e394d2634d86cea3b717f48ed51a58b4a46929a3c5ab0a56182a9a2c1730182009296fc5ab25bd4d0e2d5836ca683017c970533f8af61624305906b041941962f590650c194cf66768e4f05aa3be299dc2b9057e02f418453398082194c25484689e7b3cfc77386f71e792c863418681164138c671893379be21bdc716533585ca011408353338d0223e2998ce67191e098c74d4b298b5a2ca41b6532f912621e2594cb2910f14cb62fe8fdc9c6f12043464c778d062962580c681160131a6634826f04d209cc6334c6998d209c41328c7698d338dc634532b9d8e39c41618ef6a65339c468582cf1ded4c9e6328dc704c636ca992c68315f94c8e73782c91a114c861dd817506f94c0e990930319ce0b2c6695303859a4c0a990cd0d1ce60b24764531f829e057428c531d801200540d0531b84ca09a472753199eaa3b0c1668d04a62f1a044c15315807e4c4e32d824c9313260c2968988a313168c8c45123a246297a988c68314a54c3e3e9887ea61b1a0c57f530b81ba052a984c65f04954c1e7378d09059e3bd2982c0e301b6272a981c2d51c854c060228248879342fc1e452ffa406082a6bdc3851af5467e7ce82029d071f9c8cf4e499c923a0c1638e58a5fb1a9c15c4e3784d638da8a4c5ad0d0645243065261a4c2427278fc2870491396e00d81a69b1b3c7c6c683871cb543be2d390eea5f7196c12552f98086069a905c5f501c60812103c671241507f60fe85c3040d4bde28585bf0c154bd62f3860aa5e7109c8b352f18bce14f430552ef808e4bb605c8100a5d7112c6f252e9817a0402973c679258d4b96333868d25c7188437352e184ba1cfc3388798a14f14841b6506f8b5a150c83790a69653224c3804b2796521ae435b8b2696532d6c35d8b28a5234a4443a52df8bd2182a495c22f045a0fbc495485b88e2044442d41c98b6a072296ec6570e5d4b6e2ce81bf0a32131401252d98d3e131a6e5c3151b954b5e314868ca2cf4b148b384b7a58a087410d81bf096d4b5604a808900494a3e022928ea5a31b5435c8e32a17f4b443ce90bf077a2d1a968d2d525a242fc1de918f0312299a96ac3bd217e2d0a969c5af0c194b461de90bf0786284a967c5db09f14b360fa821aa58f164c2ce84b2a58306bc93b52ad88f6049428c50bfa55a0f0c3cf8a3b258e4b0439185e5031a42fa960c3c3258227b2965c6310e654b266fb8d6b070236aa963d2c114f94b160f881bd04314b0e392887ca34f17948d35237a46e116a8c3c1f1230d4ad60de9096a55b4b043cf83c313ee4b043cf92ad077a2ad40c68723256a35c2936c0d924d94b0695683c3077a111c960879d0e6228f470d52c1830e35aa95fc87520b94af60f885e0a57714442af52b98076040295bc4bb0a154ad63ce8730a567043c1a28146a33706fc8cd4a378b4e16c451b52b18b6e157425a52af8d6e1d443b851a58bda11648d252ad87860ef40d152ab8e3e457a954c5cb11794a9e2f7871d10c321842bb47618ec21e623e2c7ff0f894a9617f8fb306112d7e38f871d16bd4a7e94f92a7254a3ab2953c2c3059e339a952c2c919d94a7e727929f1c854a8e16182d11d914a861658ef8a53f0b14669529d8c561cca94dc0492533197c1284a3b8b5a28ea94bc04b1fb928ee2d385b514754a5633586690b414a4e2f28576a523210c26c5289a512386a947c65b05f60942946c4590ae9270e39189c2a517002c15d52899bee0e0c6d5528785d60732942c35506114a0e2d3871d0bde43f251ec7230e3e28f2940c71d168d49fe0f685f7040549f664f8c4b0286348293dc5490c1d49e62f5925b8b5a4892828d25b09593e8e7d1911283531f9c82841a3835200340d148838a7e03744415277831222928fbd1f70a1949d638e8744a4e719b412e5271a0ae1dba937c187114949b606e80cf08b649ae4148006a4d3011407f526781860092035c88500d6001a932c6b1225d498e0c4918e9fd31a847f452619f3a417292fc70b0e65497605e82baa4b701047ee5259823a082a92bc45709f549562f2860aa4a70d140878148a4a319e4381524f897a1402926c59f043d492e35580c905754926210820ea48f196c922c04504a1490e344868b0c754906435884108b548fe3458461095948f63b183f2a4773f2c22d51ed822247b4285515b83de10848ad4a638d6e298a91cc23b246f20a440252358dca1b8c31d523383d20832918c8b30ed546962b991a509b548be3a887b2a45b21443a351f3a3e6082a915c10f041d209e315872e87af0f5c41388bea45313042805227a42a48967ce860ca44702e407f52218ec61e6290fc4730a2d48763418748a43721d488cc7e720ae446290cc5c509b1485e4288849209548560f48200a42716442cf81dca423177427f520f8cba11aa8d0c5e50b4614dc22c91a0a41b049401251a7a34e15da905c05f04b948268f1878aa40f1d74201878aa40b1abc3825203a0d6182a900c09f03b547fe2c7859d03c146e6424885123711cd62388734a3fb19847ee51fb9c4a37141328db09f6b0ec47da83baa3f3167c0f151f790ba21e28fac1b903c547ce2c48508a3e314947cf51ef8cf245e28f6c5c70415) (ReplayFast.packedGroup 6 0x525e19c8deea92b0124a315493847a0eea990d321076552460ba837aa91f4a54812548d84ae09640318672a9173d2c77786f71e8d3d063768f40a913032415f4f89845208b417f466d85460a643368f88a7af4f5c45d5487884a1132942c23d25092c063418b00a90b05d41c68378a90705d41f94f498b4e437a79fceeb1e921bcc79f54818cb21a7c367547f90a21d22a3ec65b049d51ee35086cea8f318a436754778d420afa430c75110c151d623b8091096551ce31086310e5d51c6a3492dca8df1adc719546d8c4218c439654598cbe0bbc9ce5231a8d25162917c751245e48c2a35c2f70da951163859444a8d3188c31886cea8cf0d146f1522f8c0a48baa27c71f289d519629292f4a8c7196c1285461817a040a906c1212419517e15883f4a8bb3f64258545b8cbe093aa2cc6570e59515e23d851ea35716b42f387232355515638e871f1685514e1228308a8a3187c12e544f8b5a183443b88510fbe475aa26c1270435512e085851ea89311b425854478cb24a5a8f3c47323cd46ae29b84592356182aa22c65f0e5d510e3b18fb707e9510635e8e32a87f016412e44938d0e124a965c621259550f633c84b4a8770a9c1ec54398e3e506ca1bc8b50af950d61a1841b0dc210bc3818893106150ce38e93fca8631c8c9fe542f886240dc41685c920ae4392a16d0ff0ed950ae37094270f6e1c02a14c5410dc2509c3db83d4a84f1b8495b54258be64abca11d0ff08655086004800b025541662db855120b14ea61a793a8a83f43fc21b541d8ee248662e09218a8371c7ca0cc6b70ed9505e2da8746a82b10749ed4f559eaa1c7c38e8b529eab2d5c3918bc49e433d5476483d11e41504e15e862104a15046229856b0b41503e2f38608a18b03c407b80249ee3169c8624f25a04a193c9c64d9d9e4a36741c28f70a81b0a34250804ea8170dc4a0354098b1a16640ee4e499c92502416882c31dad502678982cb1d61501e0db817aa80b16342cc81dea80706ec0334d879de63bf42b88d86a23b163c88e540188ee019a9e7c0a127a64f3a9ffc4b5095e31de3298fdc97d316ec0ee81df014a0f1247fcbe90b411d0e47f89010049021647988f10049020e3408c768003020c00080848afb1d0c2be8748a7fb17b42d3868108b243168628748a45f07bc91752e788ae4b9a71ec5a71c794fee1e09200a7f30eec1d8870b06f94fde486890f0049273630289c5139a274c957875103de12ec95453f58376023c0ee53f38782076a9f8c3c103bd47062a991c0a7df0d2c21748538a4e12ec35b868110a54fb639e837890a716c42f9871d08b2485c42984d4a7d7087410d85930ba618529f4c5f30e3a116483691690ae54f9e2c786149f53155430a858f0b2614642ee82169e7b3ea479e53e58be64aba867c5f5219d01d62da8074a43b16d490e51a38b5a468a423c5a5108d40662d59018a07f107c81f53bf8d424efa6b3c3bd1acd46262f29188a7c706f410b52a185864a828d6c5a3235948562f59214a66b02f499a4f1f807e3c7a51bc5b5146d4f8606182b6846f088411b50978372425a94dc3af25354f7e1b9875ea16f17dc85b53dd8b4e4f529edc7f9041d4f66304854310f24f5e4498704a78f14ac2388506a0ab3efc302875120aa07bc2c287b2a387178406291c2909f12ec2f9884e89b714fc26d93c724a94f568b085c920a54f460fa875d0bfa17828dac1f5042d261e03b91b4924306e40f190692185247e48f89210d76261a49bd3d112621c7449b53d38c5a189434753d18e461c7c4c648618e4a2182953c5a3254d247e35b86b9123d4576228845522b94f1622884550bf2156c27c519988a2114c31686250b6e157425684af01461a3a7bbc55927893dd68b4876c9c7b1c748cc4c899eea3c143768f7698fb0a1c126486d98d232244368e3d04da31f29e7c45108a616ec25953cda58e3e92991d3231d890f9e1f385e0a7974f2475f82d11d554f2616182cb1dd54f1e42a8878a78b11442298e8f814216ec2574e5399d634041638ce4991331a46448e5304c63a3a9e1c5e5233e49529e0c289273d4efe17086d29acf08f41aa82a29ac7359c1c18d62a77b0ce475751e78242131428c51998bde479c2bb43d58a8246621e9c3d50b920f4a44dc5a911351db63b685c10ee5462e2d6918aa777183c835820ea77311ac27c53b78776195c1d8870b0e5911b6023865908d94ed6034814aa76700249d8c00b02690e5e1cb83f2a75f0adc15c800b27454eb6117822d07ed4a1e05e9286a75705641ae5027a04e0dba44fc89f08694ea619b8afca74f003c08353a58caa0932989c04526254e8e310824ca74302f415b539f8caa4e76022824c90f721ec7c0539b8cda09629ccc70706dd4e5632a9394a72f1f0c0745395851e4e4e01f824ca72302049c7c7bd10054e3631486d2a71719b48125389806202c49c3c0e504754e16813823aa70719c412c538187160fca9bfc05f04ad4df602c825aa6f7016412b47c5877a1132072c7c501c94de613f805926ef19c412d537580aa088a9b9c13702614dc602b8134a6df04dc080536d8d8a18ea9b5c0b902594da60618f8ea6cf07a42f581fea6cb16b41b652558b4649529b1c67111114d86061805f0269451e3419146a6bf00cc22d8fcb01cd4d760158c70a6b7019402f8518a6b31a84170900ca113))) (q (q (ReplayFast.packedGroup 6 0x4fec38e85ef0b72389c050911d095e4ac422b86791ee1214e38e91150b4e410c0be8181031e440c0ed8853166210046ff4b31820a2cc498286b919892cc64de941d1661214e2ae855527f6024c0ad846710a5445691886d50802386a429c693222a10044299123163e1ae471551238d7a038c66251158d26385c70a8cbb1c22134c58f4853965e2cc44298b32a2070f3c1e08e270aba38a470d8401020a332498291229c530dfc918838f074a0e846fb8dab1c2e0dac40c87fd0d721842713c3cf0d26389c70d8e2f08022c7c36a94412649389e349837f24620e3c1d283a11bee36ac70b8e1506d6191c58f88190d7a1ff411d461994fa1d2430c93511c4b53744e7461983d21d242dc8b3f170e1adca0e89cf0c32185471385cf0a72149c5c09509171918665c381e9283a273c2aa950d17190dbe1b7861904751f663ec881e8e931d248814a378d020d4c9ea49958dc253ca3a4c99522c628dc4f6874914fa1c744cf81af205229da3a4c1af22c6156c53e85ef0e3a29dc3408f710e9222ac3f1902f090a38924cad1e11329287688a8436932b458c71489951446264450e871d0a8e1a0471249958a9a2652a0ac73729b1473606d82029c5307a48b1855b282a288c50e8a210e3a1a042968e259c5247347125415a126163c2ad84bd284a146281fc353022250524cac1e9207e54344ca54bb869610daa16c6b90ed9440ea16910314f150b6a1686b7035e17cc20f94baaa1f017c095550b8d063852a16c9ed220707a4881942d143d507635b85f701ba150410187eb0fde215445f941caa134704a12c10b083e542a957c5f703d21074a1292af066622cc45e8fbf0fda083c101810b019a059aa16d1e12859389e70995091c4d50b635b8a230e3a107ca16550d883e0474a85c34327b5542620086d4aa0f1adc70455058b5a53b2a81c17d1e9317bc7a455018a5a1c0a5bec0fb09f922d65be8b310d021ae42be88b50ed93ec67d8857ca9ff17bc83654df82ae3c3a58fc6830d022c7a59fd4df167e2d1aa7ec0fb02d5225644a905a916311c445854fb8ea2508c3b753e78bf215349f39190a7ab043c370847129e52cfe59f941e9c6b418ca764b3fa8aa4f54a6f841f16821cc47108797167e38d2a7cc54d0c292cfe2fc9163085a082470683c7078a16e49a88615167e153434081311c5e34cc149831b1be553de2dc8614a9e30d4c0888437105620bc7df885123aa082aa6fd4df283d53b62f4860ca9bf50bca7894ed22c64d44a6f54f5905e21442be54df970a1a04a6f882f10a22e54391857ca9bf537c4e954f38e061edc28654f1a85e10b439883c71c1a1c8c5ca54ef85261a4aa76d42f27aa2e2aa75c3430e0550be20f942ea9d315e41a7910fa21e22b2a73c18d231d53963739220a85f1c7c218882f10a24754a1785c3206d47562bf91d4a45b162c91654e3a1d6080aa70c8931175537e20f9072a9bb07a481f54d78e3a386aa62c1e92863107c10653d5a9ae4f52a0fc42d0f454f569ea8b43283e4f54a1894c5170150c65ca93d58b4e507ca18871d29ba4f549fe8b3ea9bb50c4a0f943314ed50c6a0f943129b62d6429c92812285536e2d3872329b550c6552943114e147860f49102a0eb03748f090ce839341d40e454398312284aa0fd4dd1686537ca6e87310e3e2e4ca0f943906a61bec4e7855d1c51537e5ca94dda9ba1c74398842d1c36105c35b8e3305ea0d0c6f954dda9ba1c8c94054dd968e169c54094db83d2229aa6bc42d2983181c3d15493883210d2a30c6b70b621a04a3048998e0a1f4c44c5461a9ae4abaa25c6830d022c629ffc45916c148be3e98868a28717b422c86810b0143fe1e0949296c3169c2f6857296bf08f415145678ace17823d7c7af16be2d8282ac2e528c1412e25c944a8b0316c42c04bcf82165352435c06903b5215e239855327fd1ebe1bf8b5f0e462f3a36fc72b0e5218ea36ec7130af9181618082ff0d5e450a2c0c57310ca3e8442588a3209515e6341857c8ad3107483690ff0861159e3b1944307ea135635584c6823707bc20e906d11663efc82a84b92982083a08bc5270d6e12ec2f9860503de1d44836922f116622f445c85790b02160c2b3856910b252c442b88510e82142436f86dd09aa136433e8117023621ac01987aea84b1074a1254d98db64882a6bc471097614e445988bd1176216442b884d1126142426c91370e0a042c066806929ab0ccc0b054d38c3e1b9aa68c7311c194a362db84730aa212ba7ffc4531ffd472642190572391211e2f68681251a211c7d08587114642a2a67c3631bdd41462a884730b6e414482c54cd8cb2193c25654cb9f7e456aa64c7c30f75531e4178434a83f507ca0d54c58d0250e2a61cfc1028d53060858f92a05316d403b8681039640a42be54bf8c9e1a32a16d42d086152f638e876ea97710c481b94b9905a172484654b78e7e1e627cac5531f2952d634085390e0552ce293811d284d44c62be91310df952c625d88590f6616047cf54af808a516a413c61f104d0f5e1eb906ca95b175428f54ab84ba11e4338851e8ce719cc12d54798c3e51e2a54c6270c5e1a32a53c6250c5a1a32a52d2950d193fb614c8fed0545528e313862f0d1d43f62d390fca9430b8436a48618b4e21828fec04d23f9527e31086290d1d52761d1949b8092093aa4cc6bb0e09) (ReplayFast.packedGroup 6 0x17ac58c85b10c1a21dc4248851090254243a48b7716e6468429b817d27f62c24343914529e135b62b88d6c975f0f045d74b19a9b21d2458c8b7903d217ac2d6860d10e63efca8480a10b761d245b9951b16120f0404c90c910ae06ac92c8b74aa371d24a8480a10b5a183443c889310e621647df87e90eae1a0c8a4853d0e6e162c2c3820d0416106408587990db647c43818b750666154c0b45499836e066c0ee4bafa2922c2258cc749176a2ebc3f4950929b22ecc7c088750fce546c58c86832931546e9fd951982fa4852a4cc53d17663e0443c889316325264596840d21c554263a48a1b0fd21e6ca845517831215da89fc1af227d54263a48b790e925424a6c551588422d8aa89c6cd01f6103499255118e922de2a84c1af24ee2ddaa83c4190f3153f6051835728154f5614993d4a953150c29e8bae90bf52a442f54f38cb23f72a78cb71225a2ddaa6cc74914e952661a39498a3df0b2c6ea50cd8092069a81bc64704691d263a48681219a07a42d8841f206d43363f491ef219a1d22a65c04b241d43362a190cd2685530e16a8deea45b20cc83d9342a3df1e6c53f445994fa116453c51578a860db2876c58f0a31432e3409156a06f10c481b922d105d2f3e2fe80fb0d9a064a598c04904911d263f4879b0e911fc60cd8b308e931d2486594cb0b7602845e7841f03d243b41a1950d0afe2e3c8f787f0a70b0f049c2515582c205ac2a98134a20f07a420f834321b62c442bf9154979f29fc3a4d0cb2996530c43888731f7e21d43f381e901421d240be9367019a107c8838bcf041d1d260f485bb0e920772a61c41f068610d4419907b2985532e5c190d514ed53160b0816b0216148428454c39f0229f2a59d32f0e05432e3f4879b219551fe349950aa197432c51290cb035e107c1a190db03d229faa30c55902cd51061a792d38d063ec2865d2d3219620cc83d887113d950f61ab8168a8631e5c70e54258d060d3c3815423845e08b41f7540b8ab253f2969c1af219a4b4c2e190eca7ab042c0b448b5835e53123f4c94916f622d43f493510f45437e9568fee916b25245b987a30fd24f5438e88b527fa502a45ac71d0b7217cc2ae80a10d6e437c88e943d1169437e2d3871d21bd22d688e88b5095d502e4a48b70a1bf05f47ba90dea70b08f44e650b78af2228c82b941a978f212c89b47e98fd2252450d4bc5a2d2444a3f4c949216e53045e3938522c62edc3408a9b178a06242f881e9215a1fa29f4c04303414e1685b894929822f1c5de8a9b178a06240f485b5035e42c442387db176e3efc42c86950416173c0858f9329662f0285bd385035e42dc9eac94916ed4e8e32c86d0a70b252453a5325847a0d5c18451dfa64a252c8ef9218a64b17dc35e894b261b43ac3b84fad8a9e3eb2982d4cb10e54abe31486d0973f150c2988b9ea4eb4c342be43b78c4e08a431c83b6a2871ae47b751239fb2140288ac6af1ca60b341698eaa86631b84198500f80c2403a881c8bd20f6182281fc35908993f7e44986fe908f14e44234e2980ae0092713c5a724e92dfe9eb876c876f1cb41db4b3f886644ec1014b33835e289a598c1f728152c7e3418b12946f44ec21849cd813e0d5c0f182a3053206ec9394099813227260ce81da9293507c4a4811783d2045c4e485b90686107c21a90db105620bc2c58fbf10a2083c085810f023a274c5c885550c2a42a42e78f931709272e33c857c939307a408b8343144e06bc20f90da929717d407182029293045c540485b808a02f417293a30575214e3a982268fb303cc0b14749835650c230cd4c3041d15a62f7871d20d90e560b787d886d718940124193897a153c27f4117885a1e8c08b819306d629cc38e85ef0ad10dae08b8a7c823717cc5c34117832617dc3a485b9022e17e49a886150a9a046c38e85690e3a07a44e294f116d1046e2dc85f90c2a15349a881e9139e2dac81f8b8c822f17dc0f48749167e0dac2b285a70e3a410c0be8117072a214ca0e89cd138a046c9f489c8872b4fec1ca86b7255e1db458388b90d0651fa1cac5f70729045e1b5871d03d215942fb8521022e214ca0e86190aa22732429cb671396107483683532845186638e941d2286272208bc5210e3a17dc2ae8555022e0e562b48b66822f1c748a18b651292252c08b8b7e86d707a41b58b87283a273a1b5c5f706d62dac9578b8686d715742aa8b6b170e2e04a308b8c83271d2442985b90326458c2fc93510c2a14842a68a7b14ee28dc4cf41938c32214c3a481c30e3a0f3c59f911506fe29e435b8e171c660eb41ca83ab1ade37ec6da803502de0dac7ef819290a7186438e85a7079e1d242dc8b3f03d2410c0c7818102fa214c8b185f926a21854290854d163e386c599885b085a0f04598836706963792599c3cf058237fc598c37f07820e3c1d286931bee36ac70a836b0c824e1258fc5b90bf218542a6852126a2458c38e8401163e216e0ef81db035601a438e85a710b61ae43b688b311723efc8dc820b139204445bf485b8b4e26f45978b332372216a58fc42d07820e841b393a91be5214e59f87490c3207a442948b588ae3dc2429c71d222a169c821817d0302063c1e78853116a2cc42008e1b1c5237fa45ac71d222a4fec71381db0142024c3498467116a100470b8e131c2a38442668b1e916b1c74a8388b49c4f)) (q (ReplayFast.packedGroup 6 0x16ec0ee824f0c420d64a058857279e55c40d380150036131c388849b114f05a497981348e2316ec0ee81730f3a15bc30385ff0f19093e86483bf014216ec0ee835928164a5c12784750966558494a424fa1920efc12780a106b2502c2dd81dd10ae069c00a801b0e22102c21c92c526cd1c9639288a6a6cf02841ac940b04b616ec0ee929702fa1a3c43684b10a421e1c948c0cd22a91c4686483bf01420d64a0585bb03ba4a5c0d3801b0ade05cc0ba8711002a096c1278857019a02841ac940b0b76077494b817d0d1e21b4258852102a2085c3ce878794a61d662f5936725211c4612780a106b2502c2dd8857279e55c418495330d1e1a8425984c70c761b3c2cd87590e221e1c2f0557181420d64a0585bb0c4e18bc00780212ae23f74ab983bf2aea069c0ee557581421a3c963557381421a3c9e65571845208ac1e18298a71f4e3c11b475b86021e2c7c8875b057d4a4656e8ae5252212ec56f53678bd64d9c3f388750c1d55be7ec824f0caa12ca85bc71f216d4bfe0f485ad0bd64bfaab6c5ad23514eee0f493baaad70ff4a43548fa91e21b2ab4c0a1215d4a4635b92910c1d551e888930fa61e051a9a9d5471b514d1631f848700024d4c22d50398b5a1a0430490390e81457e3ce8b470f3e2d143ce951922bd015e0f181df00ae00f49a2436b84520dac1275567807e559632a824eaac7480404f8fe3053155862b781a6aabf1c2c1bb555d8f2e37c2a4dc0f902d50ebe1d7949aaab7014c014813901015566952804928fa093c1828621267b030c15f4cd3a67a334aaabc42903ea159e3b18566aaab15fc2c48490aaa707d43b19087115e0fd21cbc3a9072d55469709341037e087a354c6a90579553e7c08f9b2121553628b851b08f604aaaa5c3a528b54d5e1379356aa93393473382691c7135d66ba83851cd54cf6aa4933d059e3432aa4c2d505a233b2669ce7319a64cf2aa3cde304de381a3eac6a9057106563ea8194a3db06e47d251359f2e042c1a991eca223179c29f860e8a5312ec29481130a1644d4888554582e6067aaa1c0a520b13ea620d90649017049c7d485cf0ba614642ce82168f4f06e410e40d1889e2024405883b0f4e1ef422d80d101015506006800b07be0b8c15e863106f51f0632284d30f8154fe243845aaa7b378ca9dc4491bfd442609b95270a8e2ed2453c1ed114d248688481f1124154e638e915eaa6f17ac3064d6d90b23efc97b457b8fee35b442e857b0a1954462f4860ea913005c00e812aa90317a4a6c43c987920f1aa13c527284d4a4e2d19292a7eb168ca8853e389c2520296dc5bb27e93fe60f893e28d571aaca444ff787ca3fdc7fc82bea37316948dc51d78b6a475a3e0c0330f8106f60de92daa42f16c490b505fa846417a9d1d3a309f554d625f86aca3db051c06691c48423044429982110c1e106443987991f7e216436d91ec8f9b1f3424842118a66183c1088872a4e349c441653d98d0a4f62a99c30528fa0bfa669c2d319a554c632a952f80920942a2bc56f0ada0de28d5c4bd28ad46362a191aa842321647df81110422083c2c4918caa5b16bca76436d8a92418c1b64b41968240ec5c353d587824f528f3c55323cd41560229054aa5716ec96381e08197130406555298a920db29dac0cd2769549e2a1854913b519be33786e6aa4b140427e84bd0ac1548e2b68732aa43153c25e851aaa3f1b343c5551d8ea217a4a76951b9f361dc2a8cd455172a1c8c5a3483f8fae20faa88c5e50ae553c62b7856d06f953663a894998d721dc29eac0a51f4d4926299811123e721647df85c90b8a47ca8f6d2490a6647b297bc11125ed471625e854b21a613fc36d91c4a5ef47b4924c5890a19261e0878986a18f431c3a052258e3a1d023f4c1ef0fd1434e25e854b243d428e25e86e5214318ec3b290a29adb1fdc7df885d10e64bda3f4c10f24911f6639191131f42228c2be4749aa121fa49a8874916f21f643a48b3d14ea3e8c5bb47d9aa121fa49a8874916f254243ec85b10e9253640f485eb0c1a21d443b87e710a2212486985b109024fec34986810e8e15f42c38b770a8635b42454baf8d024f625b0c5eb244a4d9a3ecd5090fd24d443a48b790fb21fa45b085592a121d242d68a75214207a42f5860d10e621d47df87e72a3216ec0508be9240244740d584b527aa082a3ecc7e92a124d443a48b7929b207a4a848b6101421fa42ac87490b5a17ac306887310ea3efc3f387d902fa4d9c06681630216082c0d5858b175e43223ecc0a10b7652642ac8f7727f64fd40ee911d035612d4257820b2946118c08587d9004946ae2988bb0a14316ec05083c5223e43242ce81b7095e118c0d34099878202625b0c74916e12c662cc81bb21411fa63f4879b2a221d245b98b190c0e2d843a491ab16ed2c663038b190e922cf27d1cfa31f014b9e02584ae96c31d245bc95090e922d840508b7096c31d245b08b72a44f17ac9134b618b5a2c643a485e72a362dc4a78860d10ea1f9c5b0817d26ce03340718b2d06ae05ac29092e6a9e32c643a4853d16c205f4a788a96a5cf2cf48d18b7696c316b42f3853d0c1654243a48be910ee214443a8fa1167a2ddc3918b6125ce15f2a8dd50916320f140ed817d0bce16b43a4922714e953c68d18a6aa3f321d43f3921496331d2458c8b78a28b16448fc4b19a9b2) (ReplayFast.packedGroup 6 0x3142624c02d1891490612c9383296d3e961e080a51f49423e847860ca2df1a0c8b752398272071a8aac017003a04ba569d15515a547e6117822d07f147b60ee829103bd46de2b6837aa3671a4c149829503b546c60dc8216932b044c4ca5169868a273a4dcd3a9165a0d1c1a689b895a72b4c56a40c5818a04ba8aac71f0e462bea895ccb50272316a85ac41f08362b5a7c2c8290f7e01fa7b6c48726bd2b4e38e8ad29c7f0b54323938693870b3471f46a38c3e4aba24ed46d236511fe4e189ce80b7127402d847e8cdf1684351866e963306dc58c49c38e3a270a739ce731f0a3d843748f629ce73d947b486f51ed9390e72192a325423ab2721ce4f1ce60b1c721507d8e3a42448b48f48a04f02948f6500983e6085a78bc1050bfa02fa6c8c0392472116a411c8231b21359e72f83831e2d208e4118f3085370a2484d409b86aa359c14d805925c1023e047809b200300947f7945e9feb17c48954fcf8a6a35b27b9c5fd0d9a481a791c02b26ea4024638480b850a202a73fc2ed1e3d39ee1ef837a9cef39dc73f86451cf539de32686471ee538f62fc94f89b9717dca4c4d9b904234726c7cf9b25e934763a8943a87e31d441f84b4190fe2c3641a907c958346c431d4abfa3861e621ebc75107ad2af60dd808f1f492aa69268798939b41ec438461b81ea03f40124617889e490211dc6170c36409c11d48a78ca611aa266c4cd090a116a430c4a108c91b4e16086d2908311141af481b87020e146dc47ff9c1e0f446ea436f901e1ffc40d836e907f0b041af480b85da0e7412548018d320aba3d8c6551f9d0c6e18d8df11b9634c218dc7b106360cb46de47b19a420c5c68e449b81fe02ec10b40a98026002c05442219b5637941308dc0833306646bb8e77070a39720ccc1991b1e0e0c6cd4199870e0e0479140a78026002c05340d7806e147a06ac7090e1a0ee2069c3870ae20884324844f01aa08ec06980070f5220a43eb8fe501c60662069c0d301ae126c0cc40d58ae2113c3fe880110061e943eb8841033203547f242278e0e089a325c64b070e00d411c47ab805a4e3c04047a1a5de4bb4257478d8b6642d23c3c5bb1ffe009404784ae8ee71adc1a1942a8eb335a483c8df48e4f155440547118376048c10b443988720f1a331c2cb200117b60b785710e0e065c3d887268a3f065c24dc83f08bd093e261851e848f005400d812e809f093c02783fd048e0f0c9e783bf2ae20d6422083ef05620acc2f6849b01ee3fbc91e45ed801200540d392da849f013c1fe824707864f3c1df957101420d64a0585bb049e17b496d81dd036e0de4311862b0c6255d47ec8fdd05fe002c24d45ed81420d64ab88247077e0f0c9e7824f02d6154c0b0804f212e502c2dd817519aa188c315868f252e12cc23b93b1034d093e07b8ff50bd9013e123824f009e0efc263c79f1689013eab8824707864f3c02785ed02fa0d64050940b049e131c5c487a10d2a178c5c38b8b10c22d9a2f6c0a10b764b6c0ee81b72189131e1df879f0f3a2e4c3d785ed098d013e3ce80a106b205ac2ae8161048e0f0c9e783bf049e55c4a0585bb0cc6452c96d911d03ba06dc588804f2ade002c8aa404f809e095c436404f894215dc02792670605198e050835902c2091c1e183bf088e55622c2c17303f515dea3c9024848f0d640508fa5036e55c40dd8577279e43140b091ed03b6502c8aa800b0186069c20382ff060a091ca7995730f3a51e22bbc0a103b63e940db85bb270a16144e644c78b4e15dc43188b9172e41b45b6424f814216ec12790bf1f4a076c0db84c701ee4e140d344c7849e02841ac84c68b0b08fc0d344c7a17e3e940dd81b723da076c2dd938522aa002c0d3424f81420d64a059571279e093c0dd81b7218a16140b58553037206ac3ce84c68b0b17942f385eb1551131e2d6835902d61484305858515ca05ac29085ad0c1621dc428887310b2198c3418adf15c2131c56e46638b5a182c43a9057157e2af438e87728b0b16b41ac8161021655b443b8851150221cc42c835914a629ec53c8a7d0d06131e25d871d236e5312127c0a106b216ec86481dd049e03dc02484c7088e0c22263d0c9088e02842dd81dd049e0024024835901ee002c17f86a1093702848aa9097057d093e24d824f0c4202841ac940b0b76215c0ee817d21920efc0d3801b0ade05cc26383592816181c2c287690bfe17843a592a714f916163ce8a8089370284ab893cf219216ec0ee83bf049e188424d81a70e220d64a0588570036187c00a825b02fa16144368fd90f3a12c429092910eb11616050835928164324127849b0b76215c31083bf03ba069c00d84c72ae24f3c38881730ade05f430386631fb21e7425885ff0a4217843c3874b019a05840858585157a38f22c2c5eb0c0207a4307887310ea3efc10585850b161eac5a084bb1619198e050835928164324127849b0b76215c31083bf03ba069c00d84c72ae24f3c38891f9002a05cc2b786070f3a17fc3988663114e12543c64abd95821adc55e51f98c3e0efc2dd81dd034e005412d81730ade17ac0be86070d5e1b24a79947d291e17fc25885e10a421d2c71e91f90c1d38f65608e3d157d1c460b98359256a459c10b8711087255640a894488e2305cc00d8359256a459c10b84392ab20afc0a8945d0601126e86483bf0142)))) (q (q (q (ReplayFast.packedGroup 6 0x3e169a58d969d3322041bc4e038ec60fe26eec29924e60a8a3e2c35b0f8937662fe90f49ba3085c2ee90849b8b11c44ca4b038a822c0a6ded2a1039536ee3cd8b389b6301dc3408547215222a4455884b0fc651226d7c5dd09f1368e0058250996332c488847b781ba44447ce81fc8a4711c429183430dc252d43db8f9e9b43554c87d4d65a5524f92690c4292599331e34d94d323d5330e2f89104997f48bc9854b0383d2043c58147e583d248543f2820c996715bc95e48a781f2229a658cf9d219d07960f283f898c712fc28047dd87564c220e3c7dd038d316639e8376989700b49484b03868a037430c48419dca0c2c74c48079d3609bc74546bd841621cc2f6c57f0c15147e0be9568899b156427f44459d1a352c18f8eac8877075c0e885a086bb07a48b0432587b60e241bb42a984260304aa6813080a30144154951680a30aa40288e0305522c0c1638de305820b341ae8e05064a32e21aec2c11f8e0a2437a8e06864b057419242a980a22c0c16682c719660b041548dab1c2237941428fc685530aa41ae8cbf1f323f1a1aec39d248a3f6c3308dae855336941548cae864b13a408242a9855211141b142a9829e346c18f8da104fa2102028cb03059a0b1c65982c118b201441548325073a0d7465a95711bd90d761ce828505363f6c66143259b4a36cc22294fe85530aa4a8b414180a600b43228485099a05047c240b7844a02dc02987a4855301441548e06815315c432280a885532c0c16682c719720b049cf82891bc502a60b785ed0d7a147a028cc5916060b341638cb305820144243848301520aa41ce83251fb6092401f8c42864b0a141458c5a855336946578c55088a0aa41ae40a999662c0c054805118b2120c24382cd195e0b041638da5055236ea054c051090e120458182cd058e0b0462e8de319720a1c01f80a8855305640ae8c6280a3316458182cd058e32cc62580511b4a32d4a368fda80a3312c62c8b03100e0b341608325008a3f6c12683a907220e7430f953f05521914227822502b2053c0ae8d23063e36fc12d805118ba38146b48df5005a13340b7926a864b0c9465e843b06bd0c9618e8325064632c46639363193d315e6e2831f1a55201e5818cb318960b3465788071b42315c0ae8db10dd64e0c6db4c5785823164625953e900f32cc3328c571a42315413588069a4332cc58182cd195e05641668caf00760b046d14c5799662c0c1668caf0582009c0168dbc98972c0c1668cb305823594013802d1a42315c6258caf1b7b31540ac8da3a4460c7c68d4c4b9a42315c16682c7050e0c7c6254d21859a0b1c6d28c5b04f2348418f8dbc9acb2c0c1638cb31aca19946ec8d650cca368a6b2cb03058e32cc6b28dd91aca368e6d18cb31ba2316458182cd058232bc68d814f1b75374662c8b03058e32cc18f864505821aec22d88290f7e37446eccda51b7a09dc6f14dd184be315c0298081026e36ee22483629b470a1413a8dbe98af368c62b827518a9368e13f82871b4134861608da5196a348401f95589acb097c62c8b03059a0b1c65982c1063e0c8418e8807189635941438caf1b5a056421d83629acb55746f34c4b8582315462d8c431896011480e48078d764a4441c880726e9316658182c7196636ac6f28c59050a37fa62cc6af196636aca5b804516060b1c6f282c104924e7ca2c837f1c2a386c62c8d6b1bfe0e2c6fb816f1bfe1914160844b1aca3fec41c8819044d359624393ab18bd3166160804504920e8c6ff4b039baa374cab98dd91966368c35782c1073a531458182852ade373a581cde1073a09241258009001a012401f861f0c4619546b28c591bba15c46e88b0304d6096c6dd4ffb806e3feaab9cdd31966368c02682c10cc209441ce8dd49ba30e141bc8dd084470154332826b044555c632a9244aadf0a34ab6c6f71bb955660a6922281530564054435d85220d72aaac01301fd02a605480fe996708c46599516aa7f11241b34cb385a20b2c6e786af23de11141608cb329ff0a4c1af4cb38d5e53fc35782d10596373c8f7844505aa32cc16086f51bb654ce0ae8362a03b02e480e55179b520b2c6e954c585824c2432f92452a2e517c14294c4aa2f51741428cb8a96f52dc65d54ff9bba0b2c71551efa3de385a63ec03f18f953e66ea82c91b55531e1d2828525f5531670482cd1ba552de70b82cd1ba952661628dd4a91f0b0436a546d873a378a397c3ab0e5d222e16081048e0f15c401b8707070a222aa2fd45f05a60b346e7545f9bbe0b146f7545d996a33141638cb2a27744ec868544f905e21243ef9449aaaa1e32a15c83521654ec63e380e8a33f17ac0f680db233e183a039c05f025d01ae039806aa71f466c2d0538786b6027c0b0452f88e214bc286522da45a10d271ace35086530fe37686f7187d4e160c485749f5316d47d453678e3a469a55fd0ab08521d8c2cf8abf043545ae8b58770a61f17dc0c3944ea5eb17c4a8b519590c617248ca445f819e1e9441c845ea5df17e42a684faa5db17c40c481fea5b74c3c30752b58ed21e8a2e5c7510aca1c742e588bd29fd026e11e809a84a70cdc12952af87b2214c1e952a3813e0782915c41f24554a863ef94c68fe71fcc68e52098bfa1b34904529589d24bba1d7c65f075d4a4631f953ea49b07d43b1842907e9357e6af8d5b090e) (ReplayFast.packedGroup 6 0x3cc27d4c015003604aa7cfc6510e653e76a92856287d31ed435f43e787d20f9a7bbc17503413ba60fa923c919f1c749ff445d86860d1446740d3890e1172039c0b902a214440394035806a034a71fc0311c7d2aa6016934492330d1455440398072246274dc5a322093a2e2d493848cc7191c3314e39859e4d5a718c2e71fd10e461c88f9c989301a46244e2d82a24a52715c5a925e90e461c8954092931da44a44841807e21026b6c2ef2781135617d93128193032426a4d61a2ba0212699c8890c524032695c6e32145323e227926c908f169c4234c858c0652c2554c1132851263614b940c89b7179c26d498b83f2510a4b8c5ab22ad25a6381932f24a9259e2f592028fe710843f949518a7e551a42ac5f510aa171c2e2930d219d21562fa80dd09b241d442a85c911761dc249fc1e923990db61a990db086615fc1b649318076488a493c03b017a056c07f49198c9a48dc11b491580920e8c12449018c8e31c247bce6704d638e2474c2d105a632ba134c26918f23a2c1398e9a84d323a41338269191d23a6642826b1dd1201e40388e92a91201e4038e3891d309841328ee891af4f8446b48e78c8e4d72472c5990bc1237e71888df0dda1bc471548df9bde23663748dec91af086c0f982b691ab0e046fa48cd8bf2458c9dc48cb8bd64eea299cfa921b2288c0f685eb0a662b8420e88948a67106c2f5843120ca20b42d587e7170241dc292c17d22950bf62ad93ea83ff14c45c640d98be203640c781fe825b0f049514085810a14944a34085919a2aa4319862d0c4a1094042812d07f60efca4387c5244a4f3c34789190dce38b46e3832b1c3d04b609688d5124e3e8c4ac4085825a2354554808505fa2544438887710a221d482b88730bd616b43b188cb0a660844924873712ca431c38e895891ab1e7c4b048cd8f3e021409682fd155244dc46648d1a04e263a466c6370c4a1cb446688d10c4a18b434788d511a71a0c71748cd8c6623341fd80110046068431b86250e5a42fc1dd823d0da22344474914311ad23468748958919b28ec49b88cd11a2262c4c689310bd63e7a468d105227e24ca466c8e711ca3e8c46c48c1847a3ed2284c6330c4a2452096c12d05fa23ec48386330c6e1894284872d0d9e51ba284c71d120104b609688cd120a254429885088a1b1c742be450985fa233448280850a1208244a8801f0032143447c8559026a0474695450d920e541443988591f7e234c0d788c08a130bf448388cd120a17a40428951002218dc011801f0c4a006439687430e3a04b47bb88f90a564d1c439887510b2415c08e88f908e2143428485c50ed64ccca5386ed1ef2537c6b0412d85fa241c00c801f004600443a1871d0c6e189439680850412254409688c5022234ca466c79f11ee149617e894901090bf63ce89470f3a1e6c04282090c661d2400c801f025a2544316852502220bf2292c08512a2234429288c48f4f1a0c1a387028a4b14c42f5811d083e4eea042c8cd010a1e9c292896d11ea1e6c46f897124c625a2466cd6d119a167c319862d08525392466d0ab1ad91e9e6b6910b1ada06e4292808512da16e4a0887370f3e259c3cd897112d24a0c713817d115a484c41a87a70ba61e5410c47a78b7206e4a0886150f2a1e9c8598155119914966b68525010a24fc21190990c6618b4a72513792b21c744b251058312469a292cd6d0a4a2aa6042893e8a4b1494a60494f8e3a1db2292c4550ad64f444a78763085207d4319862d0a4a1b9c554452592a216b4a32887310b2149408592b70db6414e8438fa78b3e42aa6b6c0110046007c00c93f6922b4f1495e8914931307a4107498580a237ba4c1c79f12f1246e0508fa6922b114422a855b0bf213ea17ec6e705f91af60d781e924b114ce2f581e90a6604442bd8d6d0d7921ae2f59104810b246c04292a912c90216435879f010921ae4a886e11316241448d898f0bee1d4498481ed010a25442b285a70e3a41f48298d65212205f44998985116622f445d83bf1f7e21644268893122a4c5c4c4898310d644da813c71d1315246e3ce8084922b3ddc468853525ee45bc48a902712354c26042879d11ce24144c78e6b13154af607d86d0a55354e44ac4d1f9a3e0c8469852a1884e45fa48cc6810d0624624a6c28d29390bf63708d30810b251c0088023003e006417e92a101090bf64a682fd233225825f1c1b921910bf64a6894712a24aa44658961257a0044319801f0c4a0d4c29a82fd0f36253c5f1896485fb16dc228801108aa114c00f85f90aae13ec25684af09f203fc9e9829505fa3bd25f1c5f70ed207b426480dd0d6e359408086cf17c5436686c89cea57b0044011801f00320212954c9470022008c00f8019010a436446552a1a1e621c24a6c947129a25426b2c7510c0612ec6b2494d929a1a042969434a523106ca1d52858e3a25f2735c18920f936363708e2c9aeb39ac6c683831ae9480e9019232a4e716b49b3526b880e4a12735cd8d1b320e0473552258c5a0064912522f851e559a8f7d1ef1b5548961ad825aa4371dec3674cd199a233941658d008fbb0bb43ee50a980920ea41244ffb814650f2452c5eb2292162c4524f9fa0ba061c90d4f9d85c60e441ef94129f330b6c63e48418516552a186c841063a0c347454c438a92467a2d2c5a50d02489209dc13b1885)) (q (ReplayFast.packedGroup 6 0xfc42fb909122da49fc89483949f8301dca278436930f151c08789871d2b3f048d74c799ece39c416a8d0a8a27099463c41dd8b7206e40ee40c58bf243d2030c0610b2a178428980c494670114ab24199845e08a40cc49f1946648944f84c91859a32426bdcd7b1d29503695684bd27ed4ade2d7908e99a34adc75f8cd1059239a2770c3871dc148061e192009a2b4dfc9bd816099ef34541c28cf6a7ff096c9fbc0090026041a9f5c75d07ed4f5e1628ec6a79f36ac9e5cdd5058637927f5c3711fd54e9e3ae87d4857b02f415e4ec9a5160932729ce5f1d6e0b0c7714d0d9d0e0b0c746401d803a4e9a673ce5319ce3b241628d0c9d933b24673c2d3058e339a9e4c01b001a041a9ddc3151d0d4e860078021034d39369dd8e4c91d30d34a9e440b8892111c3c183ff081610249d088e925ed4e869d080511c114e1604291669c9b4e1472653c5808601146ba45859cb61612666c0511b4633346f74da380a2377a666c2c31b6923a66d193a1199a23a46da82cf198933366d294c31969126e01d89310935270e66689c2a7830adc9f08eaf818e085a723cd7d1d820e147594da385720adc3108da299d3391c6744ccf82f207ea4e1ceaf199e0b544e14ccf999e0b2c67153bba7964eea803c00d02f2401a9ddce41058e39a27c2c2d11f094ee61688d00a76f39346c283811db5496e92d82029cb7002c72d502b817a40aa9d5c2d318393f8e32a8fe2a747197c922538d807e09229c2d3c91d554e0e6c28d97058e35f28e5c61f23954dd62248dee9c03109470784471c011a3e212868f1fae1cfc910506b8a92108483553679b7e381c1328da8a6bb4c9c132826b18a94d5e2fc94f68a531b84294534b8d022c8a9a3c75d268b17f4a8f51238bba174c1779122a667112ca9d506b821e07bc107906b26c90f5e0f683d6a65f1b342fe9524a62f2c445839539161d45e62dd91789bef1a4c2dd80a1219245142ce87990cce1a3c3108df70aa61b9a98ac09f06b6558c14c86550541171e2a086b70b8d1f2e2ee85d301f2153c09384fb0082058a3b5c5710ed517b63e587cf1f7e21e42f6820a839317dc0e44eaf999a395475782c919dd4c4e2fb854101ba1adc2e390cea61b1a042a387029d730c3475c47598eb236a41c18e0ca6130aec92582b903f2178297bd45f28b94bd60b985850806069a95fc59f0b22057c0f152bda16a545456c52b799a20b3416a8e4093170ae44c582baa32f1cdc2c39196a23317dc88c513ba276456250eca1d039512362d988490fbe1232774c4291dd14aa6322803308b54a8e320827118e14a5637089f4a5070b24608527980123f72930c61f271948f62fe84fea3bb01446628ddf059236d28b5c65505121a3a2e3c5c70b9245ac26c50f983da5072874c427289942762fb9261213940d60f685f729c642426fbd0e90d251ffe3ff8df69feb00248ee4f5783da40d43f4474ba86e4242263cff5247a43e47ab84c70e961e7c5c9819120f91d2e3a58ff4a083182456d44c79fea1d2c2634d8f8a7a363c9f2474b8e96515482044c7898e3d5a6cdd4d91b3622ca8b0c5a322c1473e0d4886a946706440c38a329eb3002c8e74f578eae1d8c208923d1fea43e47ab9279167a1e443ab85df22fe1c7c9ee873115e610847ac5279a4f248f47fa90f91eae17dc87393dd117a1fb484e8a32a4f33d5c59e52618fde22fc87350f99eae43e43b18b62a1f343e43b18b3aa1f33fd491e85f70ec61d2c87c879f0e3e1dbc45e886722262eb287cc74b21f148f63b18a7314ce48f47fa9249a55629fa91ec79f1eae29d2912c18d152d43960c687231b313fd63ab8a8124923fd40dc85df24493fd63ab8ff51eae48f45bd4ff58eae2b9487292790eae07a47fa8b94a4933d5c924875716f54926872924924c248f63cf923ca4c31d5c3b185eb257e1f9c84e8b6ea4931d5c513523d8eae2e5a911c5eb24c1475e2108b02a1cb1d5c5a34f578ec63d5c3ab842d08221d8c91e841b167529b638e8a6c872b05bc0178395044d3d5e3ab8763085a10449119249086220b482b871f0eda20bc428878f0f221c7c2be86e91ead1f8e38f90e5117a22e43f1885123ad49c63ab87a2a493106c924526da4e242ca924c7630832107c56b87630eae10b4208924924b310b490152498bbe45fa91ec7911c1d488e3c89223085a1d8c3ab84111c1e107c20d8aeaa46f4e8c36a52258f220862911c7630bbe1d5c21684110f2208640dc9203878e37fa8dbc56f236d469e35b93d727c945761dd877b276d455e1e78fb290c3194c4304c3d894646ea5e9cbf5188215c461e456ba62a2f4a1b7c5d50b9a47f440684a109fd0abe116856d0ad61a8432d863a847708ec1b782ae97a72f4c1ce8bd48d2312043484fd189021a4a1d5c56d0cbe0eac7e8513f8b3216340f15137851a559288ac56f2199441602094f2a1d3194c25750d98d361b9a863c053027e0202851c0432ac1426601e8f769c5300ec2b5856f017238a283ac56f27d13be62c685e09ca73be467682cd1d59391e88a8e53058a3afa674d1151dd5333666682cf05a60b147234ccd999a33641618ce8999b0b1c1688ccc98270b3c1698c12a0cb0b041b142a98a2e0aa428950278172543a7f4c019003e04aa411c82307b635d25e4cbc90a8214f44f34bc993ca15245e445138b2a144c2f04d679ace) (ReplayFast.packedGroup 6 0x4b0a4accb9f17422e7c2968ba892af18c43734955824e54824a9c1271f59244e34287028fc71b849e347a18a7a1c02297c41f146d14a62fb81870fc5052e37081130a5d01ae488819700d6052c3d089cf0a52070c570910b0f3642cc41690570fce20ac4108b95091a2daa3d0c5290f4122d62fd86148f431e6c9a88b8715c2442c5b58343083610bc416905727ca2e522fac683234d14a63a48e248a17048c03343f183da080a156cb4327c9089e3408547039744342be406b80d6052a0c2c5930b3a4aec3d08cc082972e4c129891080d71e6c0354147868a14a203ac1cb215501ae5118b95122217d40c289cf129242cc41687e72626089c03590b3105a1f9c9898b8712ae254c0a58b810aae16dc859882f0fbe214403a8b0f12b225540fa85f91062224c3e7882b10b20d4c0a382ad1719051e370853502261c0428581470d5e45ca035c185139e2dac4ab895300d506160c28343086e20ac7df8859116a2b8439390ab08524b345c685930216424ca138b86830b04dc2fb8b6b03da1d4420d8d9b068643448808b3f29f620ac41688210fce415c1f883d920ee4f940c2453396d614cc5c94911832e2dda156d0d308e60ab242bc701111a223c42c90571f1a142a356d0d308e648fc91a42ada47e34aa113cb87139e2444489916315f2052e2a3814a8397164c84940758d0601d42c59416830b05bc11382ad030a072a2fac1970f45130e26186ac8b0f161c8f24197832e29f22c1c0dd0a7e444443f87d32565108e2dd80a110ad065e2c18423212e2b842118583032e17d257dc67922f11dbe9748300837706ec0f145f58f3e2e4a2c1c76f170e2bec2c184230f3e2eb429e81b90bea109c10e85ad02164bc44398859174e273c06e834525b52e9e0858127284e2e9a57dc79d0f3e1dbc5c38b931d2a2e524e4c093077e2722358c5ad25e1160e3ce876f0b06273c5b58b8721f22bea2c1cb6b0f3e108c5c985830d613a5629e95111f364f926e5c54101ba043c74a92b2990b18bc31a86e688471e7c2114b4391661b846424afba3ae2bea211c42314f9254606e895088471e743b78b430bfe372c21181f5259a08642cc87632386414a89ac6b70a8221526e5cdcb144543562ed85dd07e5372e5ca876f17262e1c82e8879112616bc57087fb035e46a429e86b71b1d2d0e5a1879d1729252e0f6894a96872e4c3b78b8714762d0a6c7c319065e1c025a1cd8f16d52cd60859386932b1bbc77b488591ae0142412c5f729b1207e0f685f71b351f5e2fb8dcb21d647323c6c68108e20d144ca476f8f3e13243b78b928ee354ec226476f80de29f222fc5ad08bd1c6e050940a8e2b1e5c70c41ff8bd649ea037c1ff00de14ca1cac5d10bb613ea037c06f03fe0e5438a81b9084e08743ce85eb079e4f845ca88710ea22cd443a805121191c563ce8b952556457c1df84071bfd0e560ff806f03861e744e688bd104a21c443a87e7172a0e5457046b1939a22f42f58b9529b22cd22c1c9cd117a160c1df85eb06b2101c2268797172a1d446f28e190dda1dc22c1c8712a3221d482b90911729072e9d8881e82ff07b48e640b5867e54f2037c1ff0a6607b42f586070c0228ec511922320ba21cc43a88770fce415c3ef895712a62d0c3ce8b950ea245b493f876f29021dc438d8715030a05fc0668b350d5e1ac49358b0f0f1a162c2c1873b03961ecc442806f016a001a299c53316ed07fe53e81ff16d51cd608e873483ff07fc3eb90d4a1d303f4a2950d5a2162b82817c405268d1f5e3eb902ea13321c443f8835297540be86a8b76912b107c44a47d78fae07fa6fbc3451be51f5e0cb909715c1065e438887f0fa621dc42888750fce1e742d68763084a254c4ab85eb038640bc1bf83fb1bee273c1a2810f0a9246a40a492db036606d401480cf0f521f5c0cb92149bef0efc3e28b0f1bee542a817d057172a5464398942d223215e459a817d161e0ff41aa920122d23bf27b9c35716bd2d0643a953684a72d0443841ff970e094c7b981ff29813ed607991408d7b0a8414e839d270107fe5b58a230b5e2e54a768879112621dc3ef885110ea20544398fbf0bd229f41fd84250ec607fc35e8ae103ea493477495510f8a0a947da89cf166a0d1481746bd8b5e06bc3fd91a90d7a0c6419790cb170107fe587914d17021af457081f522921a0c19f87370b16421c03a86db139e1c0c87481fe8d7b16bc0d791a90d7a042c7cb8b8ca11f1ad49325073a39a17246e5506389d20c22817c6b901b60b5a7dad0bf06aa08f404d8fb521320a627b9ca7d1446094c5ca930f1685094e5c3879d04a629f451185af0bfa4174439887710fe21e442c8851106a1f4c4498b7716d61d74a5d8b351ee61c4c90e874520322c3c5c09513139e152489a9073171a106408991969f83166487d425394fa1e74511905d10fe20d443a87e70bd616bc4ab8b7712a62d0c0c3926f086e423c0fe8201035a06c4014814303d6094a3c6d149161d19fe1fd8dfe872b10841ca448d88360e5222fd52920c641ca035d0b3105e1f7c428882d20ae1f9c2fb875124da1c5483b927f0ee206140bf80cf0d62117c38d94170b161cec035902e88bf19f433d912f00d606c4817414ba16620c43e7882f0fbe0d4c03b8fc10f1a07140a5848d0cfe06b40d8818508bd45e60509178a25310446f2439583da))) (q (q (ReplayFast.packedGroup 6 0xcdc6f1452380d617c405689d10a4620b43f3817f16d914ce21780ad07e20cdc160842d13a2036c7c68363249a307c676924b020a4f443d1442f87e2123c8858337085a0b041b1840f1bc90fc612983f10b0202b45b68b37083614cc2178b97081a383c3cb8e1906861b846f28b8f06ae049c5888f9528fd10be20d842f086114ce0568b6d03da10b45a290ef0a650fc62c0848f037202b41a18b6d166e27440f690b3105a10bc3f38fa1172e433c3ab8b890b9610345c993450b4e17c438983f120ee1ad42b980cd02fa2c4422b93d5265d172e05689d1216620b47d0842d168a444c2994581a216123a291c9bb086d0b5e07186bb05ad123e12980ad144912360d590aa885f20ac41688210fce415c2b4848c841b02b4a0f407d80fa123a056c79b015904b650c81178be21602056c117025a02b457285cb041a04b403585f10b4e2c3421685230d2a2f8c8a5855d0142174c0be917f0e2210643a281ed068610bc41687e71f4208142ba80cd08ae05ac2588293078a528c301474592de2d2c301c19b2259148e39385cb26a216e4106812d161a2e8c291860322d22f2c5e68b230a4e40aa301c6810686106c217883111262d045c8448f8b4e1a048e3848e8b970834096806b16de44ec513420d822e0832056c0ad025a274a106c20d025a442c572420d8b9607a4096806b083e2ccc10687f50fbe289c2d38189224d172e09680ad00d6274c5138ae50e4e10a403a8b9121564b345c581ab021642c488d9426825b252403580ad0ee62c342e5860326a21fe49a885b9161a1c9c0dc871d085a1d1483e874b02fa1a0c340914b1c4204b4585474596d22d9c59d86e10a4e1adc8b491310d062c1a301c5cb135e16e438e8b0d037227145c689bf288241f44db817d27e1172e931899113fe1c9c931871d0be2169c2b28a19144207b42b4841b1b36180c45e8a0d0b96219c6b284b90ae61d1450f477380d602b49318b0d0ee6442c3c693510ff31c7456e8ac7283222f445c886710a23d242bc817d27f62ae23c6d2630ee6442c4d74773932227fc21481f50e4e01d410d810b14421dcc50f47458bf2156c07d9256815b0d0405681e9083e1fe4915431b8a8e46e2113c6b915c224fa0e2d4f5086d02b603580ad044e2b941a081c50be22dbc0f681b90b7204dc21690d1083620b459f87e701ba41dc0be81dd03be0c6c1e091ed22510c6e1b2937b17f6379c3cb87910f2a2e2c18d85a10bf2084c030422795ca0d0c11346ad8a6a1e322c0c1890e89089e88581c5944e258c0e240ad80d602b41a98227117e1c742f88ad7216a53ea056c06b044e22fc1a9871d0d6a2ae42f885c715ba24344878b0d158e215c2fc85b9026e17c42a684bd0b024464aa186ad1f261a24345856d0c621cf4a1090a1015a3fba2c0c71d0d02151c2c0845709f21abc5bf4857826e04c456f85350dc2044c42b86b9158a100469248bf8682442c2dc85f10b8e22fc5b385f922c638f430a852116ca2da43408dc4844f089c4a748bf917e15a24a7d26313fd1ad68878578844f089c93185f10e3a0d045608a18844f498c1a085f1044e171c50f42278992498c46d871d0be2169c0fe843724da1cdc39d8739105a17243a790870fce3e8482b80d90db615cc4a782270d6a185a3a2d0470b1643f20fed10f0e8907160c485f10b4e445c21b858b035a06c4416882f21fa1f9c7d087df215a1c840fe8b5b038a121c6474b0d80d6444c5868868a0571a0ca1a4f2384c63c8a069c63f01a53a2e0ab92ba87270e4c84643f98ec60fe271cc2e920552eae01592a29263134c954414d829a24c25d2c39928892d7617894c696b717c47454b598c8238e254bc197152d026e1de809a811f508c04740d180520342466c55b11991cbe32f872e927f17dc49f452396b62d642918b5c97472eac5d28523174504fe341934a827749f4895813f027547360888618a3871f9c8e6448f8d0216c42475119a9ba2b6a294d235210d072638f8529030e172488c81c9114647521f4c3e910092afe0fa8abea33b0dc48c34f839f6a059278cd20d0a3939861858dc09c4306e47c143d78bee0f5a6fccf371cc20e0c78c4dad9c4236b41c18df8a11b0f6c83c4cb1939e32c40374b418dc254022e2c6fd233a223c2e2908c8fcb48543f287e70afe2d0245fd42b117d2b0620d94fa8ecb1d945605197868225422e3c0dd0b8e50723b9c5270ee5465628c80848f431adc3d051739faa1b428b6c593042d2c3e5878614a25b06e48348727010a44b28b4c3c1013e47d2896d0c3004a06740ee5121a2420eca29bc5372259453616a8cbaa29317342ea8500a10717f48415121a2420ec2715c54d2321226e2f8889b232a38aa5bec55b16f94506365936ca2231ca49ef510da782375239ac52d0e6934ae36d8d2aa20317e42a69176a1f3049c9c250458be242c48228e8aa1d7150c916509382a64b327d6c7830f453e6e6b58e110ae2386a7c6c4030f4534ae69590869d5f199c9718fd69d2b49c43cc4e2588024932695c4290b3e43ea1fcc42903ea0fe25d6c1bf28012ea67c793691d5d2e9e9ae8dc0973f137c27685e094670c045198304972b0c04a57830492af18ac4ab4b8d883627125c0d23502612dae443866293770d4c1a789ba9687176410b4b0f8ba6085a57cc15f09f92b86875876c946f4c5c5924a238322) (ReplayFast.packedGroup 6 0x17bca5e45b58b6a28760d78a1c9c8b0c9c7224f6d805609c424493911755325e29e89dc8b5f06bc2d791a897272e4c64b4d398d420b9c32d8ec898db351c1648d38988f31b462340d3805a034a4bfc97f12053d6e0bb8374992f3d8464b84871eb531b664182c918d93d9e18583131d853d8e1628d0892ff01f44bf4e9788a611548ca4e6f8d4239bc4374e879822307c1678be09cdf1d749844e5f85f602e48ec4e2597f24a0c5f04e219ce2342c1648ec68f6353e465d467384f61ec202cc05903a60764339470f8e1e317a6f3c0092aa9371616082ba9b7702f417292689b5f01dc62f470f997604e469244458e1e11126d0c03f28b5366e16080fe9b1f501c8614d658ba636ba6a8d3970f752cd602a8b34996f092c1248621251522762e8889c995f17448f14c9593e2285260ec5d324212f362b091ab0ac52f2e9c790109793151c5e44bb79d2e32341318e5e974712f49ad4a21801228825c9cba31eba122464a432386462e4a5d1c483090a32625c4cb891ecd02ae0ac80aa86470c8c6a1831d1a8d0c8e19483231d0d2e4e6a88ea1063e3b0a5bfcb7f1ec52e3e72f8f2b04e232325c6cf691d8e0c9c6ab4b8b84b2095c30f800904992e2673882cb1d8d2e0e7b18e6f05aa34225bfcec5059639ba5b3c6a723d118f605881390c792d063538fab23ce0afa4ccc34106762662485c90b15351c3e3878d470616350a387c30f277503be1f6870f06f903ae98b8a5c800703ac00180ee967f158427c4b3580520202599c71d032d2c8e61d8c310ae22fca58ec2d11ecd11a62408468961b04dc0954b0b85262c1e999836495c31a9c560c2df24b9039e01480b12ab653240734a63805603945d54a3989423f324f2c54913c9288630f825a943f001404049e98cb60bc463e413d816204f20a2c033028a133c91d80ee827b04f44f449e58a7a27924f4c483099e18fc9af463d8c7a134c7b649e58a8627924ddc343152d26162888faa92df0d0c19f8b1c92c70b041b3496194ea106c539495f868a0d0c4d1495d8a7227a24adc95b021e04744ef495b9366044c578494f821e04744d4493d8d02291a49cc6a10d56042415f490b8e3a2a5a45fc71d286d21a64348dbb0d762ab2434c6b914c5215e3558fe690a73f0c27c84ff008e11ac310901e8c63188c31886d08fdf1d2457345f18e922bda2e4c5f11e9221a443187ef117208142e494bc908f16e40dc81de8ff301f44d980dd15dd1fd633382a08fd70b047c8878b0d52390a3edc19f2a8a520a3e7c0511c2d1ee61678daa8f4b33e472f82c91d6d1e3670b914d1b551dce15d80508e8b0b4c65c4717a71a092402481da8d93153c25e90df21e91ace35c86bb1471180e6578cc923ba0e0c1ef8cb68b9705d497c45818d721aec5de452f80fa036c07189dc8a5339d468782c91d951236223953c87e3033459a438d863a3ab216bc7eb04a71f3c929420d8b8e2e6a0d8cbc10d5a2eda0d6c749138d04b66d8858b2051045e0978ff8815b2c7c3ec407d80fa478408b887110fe20d4056812d07e210da08bc581015b094c08b80ad041a01f40d88337086e20b43f381ad16d908360d88429025a02b419b8437105a20541068b9708064934152924b05ae2e249e885990b2e3682106c07d03d7498c03541b1825a02b459b411784a601f4056806b022e1c8c5a2412d80fa04b420d8431105a1f9c0d6d15900d506163898e9b00d504b6106852f0eae1034160807d038606142f5887110ea21dc43f8fa1106a0d0c21a8419071a24e449e806b24ee04b40c487170e4242b45ad81ad03621c4c95b88a50cf219ec340934500d200b45838b6703d608f45c687ab06ae35cc14e931d25c10e361a1807d10e2172c43a8fa110ee17ac160806b24ee062408b87170e4242b45ad81ab035a06c495b88a50e2619ec340844f005a40bc855890b15ba2ae411e81eb135e1eac1ab8da483d714f41a1807d10e221fc41a843510f2224c2da8883232e07ac6c786b3225d0616106852f081a01f4056896112ba2db41a185cb15c610a47128ee905620dc40358189022e1c4c8178b89108e2e0c1c685cf030a42145c7848d0a4e1b84056807d0312211c5c185cb15c60d0c4ae8961216241143ed87e108ae216444994270e0650940858679162243ec96a92c6830b02b45c4842913a234847c390530a8206121c6d02f1c4a0acc2068ee92222481c36482e1217a14a460e838d17e1172e8f0807c8a5314a4aab452f841a094c03e81c3015a2db42029258891f1c740354433897a153c9568f82885f12042b143d98e3a37ca1e9c3d907a61eb442943f1866e2b1203ec253085e0fc424787450c06172c1e0825f015a107c0f4895b12be2e4c2f883430a5e436c21993db040206ac2c4858b036606d4417811502fa063c428884912361e945c187b900f91d160568b450d6b536c0354603815a27422e5c0ad220d16060568ae287e302b41f88ae28a673f3c29a9138885f02b41f894dd15c50fc61f89099085d02a601b80a8885f0fc4247842f03720b0488593c100a202b429985810782507c6ff87831c1116060dc910b05824f0421693a906be379480a89848a670b049e08051085a103c8868e171bfe0f142918de504fa0a146e094f919760c7c0a78d248a470b0416182c51b56491c65d442f87e2123c21785330a460f0421682c106c6)) (q (ReplayFast.packedGroup 6 0x27c05093510e920b7403e836722162584858807d0e3a211ca208a5486cf291c526943314910b763a4935101420d9c88589110bde1c7416e839d2182233a1b3cabf15dd08360fe820d08020d9c858807d00d21c742fa86b90eda22e44288579133e294c052831b14ed17d603e8a5e86cf1e7c106910b080207f45438911020a2cb435c80690e3a1db445e88b90fda276c53a87690daa2cb429785f5014a26e41b34a87841a10043cf81fd122229d40348b2d0d721c743b688b913b622f43f6910b22c617d24edd1b90a8e271a2fac9db127e2bb2106c1fd041a01f45798b150bea2a1c54586b728661c743b68a8511720294428857914a917d64238b57014a266403e8b87139e17d452d4b5780fa2e1c4e78aa106a64052423c07d0e3a15a445e88b910ce21447a4857902fa211c1e08a52962b01f42dc81fd00d217e48b186150a4242c4539807d0ad222e48dc8a7695e7083403e8a43129208363cf820d14e90b765b1907d02fa0b74423420d8f3e2bcc035871d138e083481a89c701ba2dca579c06b0b7217e430a852122c6123c3cf81fd00d22bcc8dc8b7095e722e48488b62841b01f42fb820c91f701f447d4a4d95e601f452649d593aa01f44d04997936601f44cb4a4795da01f452349a593b601f44d24abf95da50cc5794a359f6a13f2504d0b7157526763a48a02917f1ab45ba48b383d22b9a44dc681103722fc7c145c7903637f41c38da68ae7188496b441398b637b41388da4875b317465c81391a4507f60fe83ac84771d244d185b922c638f42b941fd8f3e08ec0fe879b0826171c44d8b57146a061c1e388b2913707f411d879f0f36104c44d85c788224d4488585f10e922b2c577941b117a219c889806a882708ec3cf84130b8e0f1a44dcf5500d6226c9ee8a148b8f1e7c3cd81fd16f608ec3cf81fd0b8e26744e045c7847607f43cf879b0822442c2e3899da7ba01aa2e3c5f70b722b2c2e38b4f0bf2458c71e8615169a2d4429088ed8d0204447aa806b0afa228445191f320ae3e0a209c23b0f3e1e6c0fe841291673d5439881a31b31104e7aa94d0874343bc0354389915e4b3211dc79b04761e7c0fe8b7a84771e7c0fe823b07120eb41d0806b05ba01ac38e87690e92104c5b1840125a22cb2209c71d26a22d8c2008075165a280c35c8f7521b90b7673582dc87130e241d6c1fd0f3e29d21c4c06b04761e7c0fe874907120eb45b1807515b10eb61c4876916c6100459686d511650e765cd943317310e2638e8769079e39ac83e874b082605f433c868303b63dcc50442dd94360f044ce423b8f3e07f41d68a7500d6498c47683a100d61c742d3839d07120dfc1b182c108020bcc16e8a1b1f1a0f044ce89d515ce07a48218db91bfa33246f0818f0302033c11d48ed874201ac4768b2d0802286c1e08abf133a275255fc71d07420f044ce8b1506a237ca4cec71d0e9623be3418b0891db01ac38e89c7069a37ca1d6c79f03fa0eb453a457395221ab454a43ad83fa1e7c2b981eb00d623b41b18401075a28a2476c71d0e960eb433c8681132628b48b19059145e246451845738f3e07ac2b948b38d7238222b9c1fd0ae601ac200871d075a28a43a586790d062d7c50443ad8e3a076c1d68e0c8ae701ac59686b90bee1da42d3871d0eda22f445c886710a23d242b9857d02fa115c33c868103b6264c51684b10d720d3406d8eeb19d613bc36a46458ab6526a1b3c36719dd0bd63408fde83fb10b40fe82f50e9212ee03e8a4285eb07f409b8fe70ed210b403e84bb26a2156c03a91630826104407d837f02d60bd4176835705ba0f2c04186931e8a399c75e8cff016638fa25dcfe703fa12ec0fe8727010a3f9c3b4842d0822105c263842903ea42ac96291f90b3206fc55f90c50c2605ac16e8e9907f112ee3b4807d09761004214905320224b3225dc343085a1da4209872700fa29e45398a7b0976149c8d3901527ca19e43418a771166294c2ae92b110b23fec237913c83fb3f9c822899b03fa01f44ce84c900fa0d4c21b882b105a20bc82b88510c8a1d3438f876d0afa19e434086e90e9e4164476474f80fa29da3a6c07d14cd191621b882f10a220b482b8fa100fa17bc2d3871d1e923e0c71385730eda15f43a7874d0e7600dc32288ef0d02185a476ca4d1f9e2aba0fec07d133e3f9c3b4842d208a266c208910b0992062e858807d13da1c742d385ef06a601f4859918f03fa20b40c6818b0b161cec39c8fa120ae23b481485731f061db43228c80a16301f453e499b9fce42c4200899b00fa10dc416905721a21c7453e50d18eda1ae452f50b19fce01f4858899ea16b01f44f650b180fa42cc416905714e601f42b48a7ca08b3f9c8229098a14301f453c499d932e50bc4ce4a6da16629b4416509980fa267c03e8353086e20b453c8a6da0ae01f4a0d8a6d283142361c483f8a08b41147f3504780fa252452450458ed201f4822840110d21b544cd842d299d4116822807d2166267a822c07d14e620b482b807d27ca29e22fac5410be9407e35c834b27de436c2e194b8933701f41a583531335266603e8998a02b1a0429c91a6a02321a436a88af07f20e247044fe78f363f3603e8a809f271a0403b8547289132063a78616919f2a4c4678a90988b32046224f8d8b7207741cf91f4992301f44fc894913d532066488c809f07) (q (ReplayFast.packedGroup 6 0xb5c02b840916e112ee3ab8fc327820adc063878511c9126e5288189140912465bc807d14fd1236a848aee880f0b04442440195ea01f452743fb8ba643c21ecc5c30b824a421dbc33f07390ea635c83a90eda413c03743a98d72038c29e91de873f150c2988a2d214a28c21cec5310dc225a21b3c33500dd0d7635c93bc866b07b443542d7a2960e7c5f141e7a1e6541202bc05701b7020c3d14057880e015c06d8b38827f05f483e819681b7101c1fd858705ba2caa02bc0571502015c1fd8b6f06ba036c16b8057027e07b44e485ad0bd60efc20383fb0892079c900809f02fa0ea47f6938702d203342908e830409079e21e8ae50372087446b8127010a4bcc19a891c827f0d7406d82d700ae0ab4ab493fb027e1a4c22483391bd9036e16b805706ba0fec1b3839d2542079c0cb83b713b2036c2a493c2876f015c1db82d686cf0d9c1dbcc4313a50e764da8c4315d50d9e0f485eb13b20bd606d925a85af015c0418b96855b05f490a81a9032d089e2fb82d680af015c1ae83fb0106089c54686b9055a26840cb85e90e3a1db445e907b10ce18247a4851f15090ab635c83fb01062a342d685e90a920ab430542278ea20e7402b808314fd015e113835d077e0fec041805713920bd41b383d9084e06e410e8be3024e065c042895922ce0edc8c543d987f6089c17a8ad686cf2ba44b6896b25e50bd61ae805713920efc3a882f506ce109c0dc821d024e065c04292a722ce0ede0be822f076d0d9e17a875106ba015c11385f7032e4a9ca5e817d068f22f4ab4907b20810bd61ec8057844e0d741df83fb068e015c17a92a103ce27142fb84012a090bd647489b080af0efc1fd808315d2275c4b6896b084e4a840dc821d0d720d342ef8057091e16442dd876d0f322e8445d86db05e90d1e1b383468803470c43a4347844e0d741df840707f6065c83e817d03b6020c57189d103724f0424d834d01b60a9c2248ce2866b0a9c19a8eaa844f17dc1ae83fb0106089c200848d10e221d43f3921502fa55a49fd93170d720d1c5d78b64891b0fec0418b6c87b30d74224840707f6020c0cb86b90e3a41f40be956927f62c8498b8693068e3c2c24e8f0e844f089c438887520ae1ae4247876c86cf21c443a90571049089e1fd808306ce275c247822686cf020c4e8875103d21f5a1aec35d06ce101c52f436786ba0d9c1ec8a51084e0fec547840709210f661ae84bb0ea20d9c1ae839d0106293c04189051206101c1fd83d913564bcc00582b709190f6635c8407069a4dd42248197093a0f621b3c35d07f6020c1b389f713f227bc0f7950510e620842d4439d8bd20e722d4c4211a390d9e1ae836707f62a3c9828083156e3e040cb436786ba0d9c25dc3fb14e50d9e0f787f322b50d762038367167212ec203808314220fec1ae4587880e020c59b44bb880e0d9c59c9263032d124646b848d854e0ce422484471d5510de09389530b3a08721cec6b907391006210881e873b546ca824367867212321aeca0f05bb54e40cb42d783fe21d43f3905720e50ab643a905716661db2129c61f2539083603e8189192907f638e872314e107160f78a8283632acc03e8bc0831701dc2d98547216636c43408587105d046e2f7811a82233b9479a86f71e65020e0e2807d0f362a040e2818b0f3601f40d881110f3e07f41068411098e12ec393842903ea4b3404283c7258a47e408f916725aa025c34980830e6242c438e8f46841b07140c5879b00fa07f4106840104a61c9c03a842920a64b3466388690686424c457908d1dd5094e0e2807d0362290a106c1c5031601f40fe8a7321621d4403e820d1036028c988420d80fa1d4440d81eb8d0229da0c5c1c500fa267c0f581c50f363f340888a6d031507ae4cd81c58f3607143cf8b7a838b1e7c0e28a74838f149c2fb875103da0ab20e2c11103d61e7c50d41b183fa01a40d881c5068616d20e2c1110f3606c41048c9083631e7c53a81e90f3e04440fe8069143606bc03585a9198606240e341118f3606c403e820d0f3e07f40348411221604440e28aad14a21d244d683530a8210dc1298830838b0444106879f0822442c0d8807d03fa07145208a490e3e506c85b88b9147e2144052893d0af907163cf874921310446106879f0822442c0d8807d0b7207f40349351038a26b45288353022107169a8820d0f3e104488581b100fa07f416b899714820d4c38f82dd127a071216ec07d014a53a451f42d7929206c211dc71f1ddd06c63cd81b103fa08343cf841126a2027c88585f10e922b2c5048aee83631e6c106879f03fa01a4208910b036208ec54d89e315ee2ef40f4854105ae433a11dc069047629ac4d18a930e3e506c85b8541117a22e452b884d10a2029454885b1213d08ee885806b047627744e08bc5283508ee2d3823b15961fe40c885c8847744d41ae8b4e83631e7c0d8820d0f3e104488582dd0476291216ec20d0f3e10440fe85f9221616e40348e3d22c6185429082dd1366277c4d284710b621a04248884510b21cd216ec5f90b7201a48858e3d22c61854290806b0b4e0b745658af115da444c3408bc710c90b7603585a706ba2d444768b4c841b1e6c16e820d1f9904462fc8e3d22c618545598aa50a42044423885b10d021f3216ec20d0f3e1e6c5bd41b193c616e471e9163036108363cf81fd041a) (ReplayFast.packedGroup 6 0x8040d48cb08ee300947ff850a8e4b18242a186852965101e0938dd086d75304056c0ad030a425c1b58407032e06448d185491389101e0568185212e2cec0c28427077e015c3b8436b830a06e4213821d024e02b484b893b16d2211c2988b3b032e06448d140ad830a0dac1df915f07861e742d681970e4a02b21b5c40722be087c0cb426997c61a4c134836b100d211e0dc821d139243e21b5c03f06d509a65f181db0d2609a412b8845801200540d3466d9bba3fb4151866d0532095410b87b7a97e453a3a5c6e91e111b0e9bf8b4329191816490858f037241a40ed850b2129132e1178627045218e439683b28663109c226421f832217ac0d49076830b061410f807d0662488c93781ab21562d8a198c21f10a506160c2821f00fa2cf210fc4cb0c0a1e7410f8331215518160c284cb0f3a2d1c82e88751f4243740cb44cb899606143ce86048d7b440c8734605832e068c39883c9032228f46cc44cb830a284a19ac84716e50cc60d5926e856717f44a9859521e9087e911930f16dd061610f8331066a21943a58185205e132c3a5821f066a21940fa80570eba10a40c2902f249a0acc1588ee906e25544888833100fa2dcc035807d128e015c9d68189108a46841ab92d516e2490c35e44cb80fa271c5bb8b7303121eda19ac33100fa2d8c10f833103da21943a584cb0eae015c03e89c700d6417443a87e71d36062438990f7268a0cd2265c21f0e960cc40f6886500d61d5c82e88751f42210c3f380570bd601f474d818916b64bb438980cd268a2dcc26784cb108a08f41ab88670c0a1b0c03e818923422dc482e887310b20afc8f38b750dc249dc2c491f090cf015c99248658662214e03e8a1a908f46845b8421f843e015c2148388866b01f45b9421f8662087c82e88750fce0cd42c3c07d16c5087e3a5807d06622cb4514821f0b0d211603e88a516111d2e19894c08a7f14fc9854367873e34ac1b3433186621d2c02b834525d51d2e19883452666015c771440780ae37fa198c3310e961e7482e88751f42101c4e9474ba0ba109c3e288751f42101c82e88770f3a2c7c856806a880f4374035433580fa0cd44884331884e2114203874b1432264402b8ee9084e0cc41ac903f07160884503474b884e1d2c422c7c513211d2e503879d144e1a0c599874a880f015c203842707122862203c4270f3a015c1e792c511ae28343ff840706fa18c470b4389a0a60e249264193868a064a02cc3c300b1039e09c80e6905f015c99040a9870a02a2415c05727f120960418e16903f020c6ff41bd9d2e06f23fcc13717911fce0a88e5e8fdf015c87f47ed81063eb23ebd40d1bcd1f1602b87c48873015c21c47cd832e29323e5c0571cf5035602b80d48f4f015c8c143b980ae0ee21dac05707690eee02b83ba8767015c1d943b180ae0ec220ac0570829105e02b8416881f015c207441180ae10423b3c05721451d6602b8e7e8beb015c7ed45f186fe1d622e1c01b200d0aa6154851a8b83015c46045a980ae44820f2c76703c915ae2b592fa8a3f015c8ae44bb81063792246cd0d1c751036178912288130f0c98a4403889637b21ecd51b0c110e7e085903d1fd90d9e38187010cf21abc15193b506110cc69bf8257037e43ea0bfc0830921015e041817f00ae29fa16bc4bd0a9e4ab487a81f303e21f2c01240578106015c204817f00fa2de20bfc05702fe01f4206840305ae2984545834b10f50b5e16b817f20b605fc03e8057081a20ac419882120f63e0453285ad07b2183216bc41b02fd064e089833082ff015c2048a7502fe17ac02b8409081a2cb4201819305ae2b9c4ea82f583d20bd216bc0570812064c2068b2d1886271a0c9c19302fe015c20484030fdd064e02b8409081a2cb40c9806b1f0221d43f3894b16e5064e02b84c900de3e044398fbf032607b40bf840308120b5c95e820f021604747cb8b7485af015c20484c900de3e044398fbf03da17ac43a87e70402064c43b884902fe100c95e8b710a861a042d185eb06cd064e0f685eb00ae0b5c264806f1f0221d43f38203019a17f40bf8409073e2bc43c18192873f14c40f685eb00ae13240378f8110ea1f9c100817d10f2224c0bf8409081a2cb420182a706721b841ce851f0f4e19e42dd80a10ab22aec25a859d27a90d9e919933f0b16122c2b8903885af05fc02b8409081a2cb416b848d12961f9c43a905d13390b5e02b84c902fe10244ce905d10ea1f9c1b3417f80ae100c2048b6305ae07b402b85eb081210345968cb11f0221d43f3817f00ae10244e342d785ae0e7c02b840908062d8a1cfc057081210345968403073e0d8c15383390976373a1cfc0570812100c206821f20ba21d43f38b2d12960d9a10fc1ed0bd62cb4153833910e221cc43a887910b21f9c449894b040628bc06685fd043e28b42d48baf14621abc0c9421f873e2cb419c88e111c615648e28a310dc22ca435784ff183a13f425c8fc30982118c9a78ed32336042c3cb821e8b0f310c4c9451f965a0ce457686810a862ebc1ce86af0d762bc4577854f097a17f4429917709f2229c76742d780ae01ac2f58409081a2cb40dc82d70a3e049c10b85dd16e20ce43048baf10f21aec44990cb0db6146c2a78b728a3f015c204840d165a0b5c8c6925510f2224c28f85870b530ce437090ca8b0f015c2048b748a3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c2f5860d10ea210c06e86b72432168c2f5860d10ea415c06e86b709b61dac441419d8a9217ac06e86b70f42254426c86db2095061604d81970b4601b42f5860d10e63efc0c2819d16961fa456a419d843e06740c28929032e168c2f5809b0c1a21fc3e9887710a2043c0ff91a8843f065c2d185eb013618344398fbf0fd206760c281970b4617ac306887520ae01b40ce8ad3212106160c281970b4617ac04d820f8c1a02b41df887f0fa615249298069055a076a0ffc58b036a06cc2a4871d235a16943a092b30cfa323a0c4c0ad032e026c2d185eb0c1a21d443f87d31f42152492980692a0642ba0c2c1a900da0b7456b40ad832e168c04d80ad1f0206140c481ff142e21d43f3893f14160ff439894d683ff065c2d1809b1f0221dc42881850cfe0ef41af81968313065c2d1809b015a3e040c288731f7e06243f48a2a8313065c04d8f810b460614a9c8a18830b21dc3ef88750fce21cc7df81e9031206bc8d7923925d902b6056806d032e06144fe8ad31d3506160cb85eb0b46026c30688751f4206a402b887710a206140ff83bd21ba0d7a0ffd48706aa0a9a0c2cfa121ba01b411389fa815b065c2d185eb0c1a21d482b80ad1f423d240d440ad80da126c0c485691401026e3ce80ad0136065c23f904d013626fc056c1971f461e740cb809b030a02b40be92010136065c7c0887710a24a0493a40ad8f3a065c04d80ad030b4a0443e40ad832e50e404dc0ad084a02b40c2819703fe3e043ce876310f2224c43b8851041e0efc2d188c71192274c38e927306c605f40c78181137a087c4db85c10135087e34183470e8107fe0c281fe841f3e0443a8fa10f3a264486e89d283ff01b44d74185815a065c2d1821f1f0221cc7df8335030a07a41074185877e015c2f581970b46087c7c088751f4206143f889c9084a1d8c3ce8e0124821134199832b1626259458f839d172248340ff8b850d261c941978d2c86570d6419981970bd61c74939836302fa2bf4ab491b30d062cbc6e3832b0e490d7e3ce8a07144e1a0c2864335815a0cd41af436383d20ea21afc21f0f3a065c9608425032e3e0443c889310ee21442d188db11ba281c51386830e3a49cc3a0818f03020d1e39b858b0e761ce491091a90db60cfc08c8115211e1bfa10fc347077e015c10f835b290d087e1a387f113920efc02b819700da17ac486890f1572087c21286db0dc211349108adf0b364afc78c4347832e0a9c19ac4250f890a9e03689ff15720624452420fa4021f140be841916c20fc4107425580ae3faa10fc90f121a1a0c19f839d0e4a2b7c56d920d03ff3e5c21141a980da2b920c2c22f045216a209fcf77077502b63ce8197015a04fc0c281e90352458459d41a99f462d2a0cec06d1592288c575413f8f3a02b409f89c5032e2dbc7c08877077e49cc0be956903b601a45b28543237106160368ad6827f04fc05681e9032e473c50c413f832e02b40368a01031249cc3ce8aea815b1e740cb80ad043e4a04aa78b46815b1e7409f8197015a0614a9c89d2830b065c02b82ad240255a43498e152a722c7a09fc79d015a065c036813f2a7226d209fc06d15ca065c3a8806d0bd604fc1a38f82815b1e740cb80ad2a72289a056c1ed239d01b60c2910b00da02b42c3410d80f2124a080c05721d101b603680ad00fa01ac10f8b3c80db06740f6806d02fa06a2036c18506d601ac0ce810100ae07b405681b900fa4f544e388ef03fe21d43f380d910f2224c43b88510a9216b4056807d0e8e15f439d87390e261c843ab8941128a2c24432916f06a209545b9870500da220c4a88697030204348974149868a044c0a4425590e221fc3e9807d06a214fc5b942058a92325a0cec185020216ec02b80ad00fa452c5f1916902fa06740cd83a700d641f410281b9080e021405090690b76095433c8683122e3ffc01284b509661c442ac94f3229d09560dc8407010a028483485bb0d861dc448b83b712f5081603e8b7a820304040be820503da06a2102c185066a0f0404f836b00ae06e41028357047a19b2102c36b0eae061419a809f0782097c0dc9069026e0404035819b033a05f402b85ad03da0f3c05681c30bd601f459682b7108e182c43a88790fce3e84449920b040a4a4c2ba80cd0e2609545548c8c84ab45a42c783c1013e217c0dc906900ae0d7c4bc80250c0a0a9c38882550f6e3b1a1afc5fd12a61e2c04286af004a1c1409194d4866b01f42f580ad00ae04040be806b28961a4ca60835f066a1c4c9498fa110ea18245b8433580ae1d5c9a2833486bf01f4596835f06723bda080c18506d601ac2b287570dba0f0412f85eb0b5a01f405688532a4e182c43b885110ea3e84421887303da0f3c303860106c61c4c94993f5031e1fbc8cf8b2d047a0ec441594f1003600340f881010f6612e43be85e08203113c03e87530eaa15f433d86810cfa25cc30e86170ffa132406e92191202158c0808cd68fdf01f44e34363830a01ac36e83c100fa02b442980570fde0eec4068b2d06c60ce46c346dd8bd616b403e80ad10a6549c3058879112621dc42880570c0e1a4ca2587a30eae1b7443285631ec121962fe93450f1626e4902485380ae02b40c2807d27f6512c87148478a424634093821d042e1e5c28dc5dd0a3510de3cb84368edf08bc11483b284031dbc18441a98bd6) (ReplayFast.packedGroup 6 0x1f4312808520a223e40038d6106ba03fc03e80110046007c00c80eb27fa1d0a1aec8fb01fd040e2268103123e189431986d7104a001a07fc007089a03fc3cf89808207001c22686330c4a1b446b040ff81fe2ccc94280ff800e020c31b8625089a1cb431980ff0a12358420186d107e20bdc77e40ff81fe260c00340ff8c4a113426486330d9e001c31b872d010a114408180ff0d6e4664946905108ba4f4c14a8f1282071e7c00340ff92fa50cc4bb4007889a001c3d140eb889a0044011801f0032241c38e8742800f001c482804f0136124c35c80eb009e18cc312844d0da2004400f82bb01fe10941ad8449084503fe319804f003e03ac22686250da20aec04d86370e5a0214008845508a64c7c07f8e4904a2015c7b740ff81d611542298085263e18cc027801f089a189436882bb0926026c008862d003224dc02b833906ba390c12e824d1d221f1419087971e2103ae02786330c4a11343688493000e026c008801f020603fc2f4808508a213f42a588c501d623e2081c04f003e004408186330c4a11343688427009e18cc312844d0da2007c00881030136112415d94b68927001c2268906800f013c04d844d000e263c46881970c6e189439680110046124c02b81a712660944889819110c635e42e488b905aa1db2249c04f01361134003898f11a218dc312872d0c661b448a1444d889a23ca23fc343219508ee042863708a61894715823b1f5d11363ce807d128d108e1268422887b134c5c3442785761096027809b0022189420989c300ae0942211c633003e0aec183441399ce0c16182809a88070214228845525dd0ff67258e59070a35ca1f8c45d07af013c19c809a877b0bac83f43b780a2385c6ea85231bc90c1e183930301350ea63bf92c88137026c52f807d165a1e7c59b409b94be01f404d8b2c844f0ccc1138268873b1aec1b4cbbb00fa2aaa1b3c07d154d0d6607984c124790ba6174925c866b0ab47828f0b0dd63c32156c2ad0dea1bbc78842ad8e963c1a134cc890de61be47be42278de21bec7bd41c9870636a20c2c2331b5505267bf82ba81d71ae41a68bae816b0e748d1404f8f3a013c19a8083016a2e5a027c04f066a015c04180b5039229fa05ac33507fa020c04d82ad066a015c1b4404f816a0cd402b83590292013c900809f07520be44228ddc809f0cd421e80b5066a015c263808306b20524920804f037240c496281850439013e19a8057098e490405a804f0d260ff40418359029203ac40382e304d2089c75c4269866a015c1fe809b06ce0da20c2c12304d206121d4c0b5009e015c26383590292027c9c39145087a1e649a087f51f710e7e19f8912873b150c53b436b867e4f621b4c09b14cd0d9e5408a7314ee17a435e43638ff227944ae89e686bf043c0898a4a86ab267c03689d0868f27b40368a24816b1e7405a423ba9123fa45c040b58f3e08ec05a809b172d02d611d8149016a0d54a3389ac8663215c15f42dd8dea3bda067d0d5019e0fba11dc79f047506ee04681ba847708ec1a38057016a0d540a48330847708ec16e809b016a0d1c11e8149044e17dc1af817d15c627447ab8b6c86bf0ec41dd83690e260f5c5b641c9968a072451243478476026c0cb93dd16890cae1dd8175076508ee53f85e9133e02d4195842706aa05242a483450b5a182c43a887f10f2415c3e98893047629cc8738a67047a0e7c7c5882b02fa49cc0cb423b868a0d540a483fd1dd20d9c11e8ba50476299a195c2dd1486267c53f832b2a090b7605a835505b9089e1138b6c866b05246ff40b58f3e06140a480b481d728dc04d80ea865721cc7df87e914e50b760a4956a84c31bec70a422788422b8a0a4c79f0f3a089c0a482dd013609841de8b1084c3098485f809b160a2c5c84e8b2485bb089c85f8a52855b29cc9248a8084c30984156809b14490ab604d82a787862c42130c9ed0786294a113c447067e4baa10fc5dd0ba613ec17d84f8841f3ff47cf41898826062462a82731b6505263ce814883ff139c83141498f3e05220fec62306f106d638694848353007c009800b003603620c4c41304de09b46324149a17e06241df8185032e052433c81a914fe2e5c9318a248353065c04d8f8110ee21442be871d1501062685f8185084a1d8c85f9241031106762988549135106262258731029219e4347865503121ebc6f98db904c237320c4c19701363e0443b885103fa15f20c2cb110136294a0a4c683067e100a06cd4232001033e27c928709f502b61698ef481371e74003408fa9661832003c1971f4605245a3808f0136065c2d185eb0c1a21d43f381e901b221fc3e9887710a205242a481ff021e494c95991a9019e162c0da81b3124a4a0449191ad000e1d044148c4a811f065c2d185eb013606140a4860d10f2224c43a8843015a04dc0368909044e0d1456183fd084a1d8c3988ad3235a087c22b8acd0b760624239819d159e3e5c2a58fa9011e12ba0c4c06d026e2b4409881131ab105260cb85a3013605242f5820e829306a40c481970136061405684250fe20efc02b82270b4617ac3068879112621fc3e9887510861d8c036890f158a49cc8d6834502fa115c0a48adf043e2b6c2dd8473011e0674257854b15b9087e43c889310ee21442d29415219505261a285490d5a05241ce8adb00d219e4a9541ff8a92)) (q (ReplayFast.packedGroup 6 0x174e16092fa8ba30b049f045c985824a6a2e0c2c10ce916a61608fc68b4b20dc04d45a38d8a026a17dc2fb01350bc6178809a847f08fc04d4245848a026a128c2c104a10bb6176809a85f30be404d4405880a026a172c2e501350bbe177809a85e70bcc04d42f785ee026a175c2eb013503f607e809a85cf0b9c04d42e385c6026a16dc2db01350b86170809a85bf0b7c04d42b5856a026a07ac0f5013508f611e809a84970b04125424d85820932124c2c104910d861608360856f0b0415b41078582041a184c30901350c0e181809a8aeb1b2c04d42ff85fe026a2b4c2c10da110561608414882f0b0420b440f8582103a1abc357013503c6078809a81ef03dc04d42b18562026a2b3d34501351596366809a81f703ec04d4563a0120092161cbf9183e0b0c608453f82b22072291c5fb0f15143607c8232820b04147204509a58a0dd211cd39104710b4670b8dab05a2379225bc6a700b1001e003861a81b3001c06c42d7800e0b5a246c007179511d600386c88897001c9c74433800e10ca224c0070ec9110e003914087db001c7da43c3800e4b521dfc0070dbd0e5e003919a8647001c58c42bb800e1e1a15cc00723b50a9e0038fee8467001c8b341f9800e12da0eac00724850616003923481d7001c8a84093800e42f2042c0070d490166003863a804b001c012401f803e0f0c0c6401f8f3a007c5898059003e06341df8a53009e026c57f871f285a273445e40598f3e0634153801f810a03ac12f804f003e27241df805927364e945db40598d06007c1df80eb1e55007e02c844b003e0214075825f009e1c5c0498b8e803f016407580850896007c027825f2602095c5db409384be1a4ca4f8ffd00b2013c14d808501d6026c225844303b6432466a859901264c0c806924b05720aec0b191c103f243842ac85668127013c3ce9080810b01642258059010a024c050825f0d25024e4f4825f26f64d9a042c79f009e026c075805902b21e34003825f00b2013c63e861f26fa3f1c78f8621010a110c049822902a6021c0758323275e3fbc3ce85ff0ec6262c1cb940481d7112402c408582b22be202cc18d088e097c02780590d26028404284751e4a15640b54085809e02140c683bf04be016484d809b19a602f4a4f82ba80b302140c683bf04be013c65b8007010a06341df819904be013c04d8185017a03ac0c480a1218615bc02c81d5160208cc98d8e3a83ab39c458e8ef6830b02140c683bf04be013c04d9329030a21b46998160830b097c0508185160103ae0038085031a0efc0cc804f203602f407580870126430c7f7856f03aa0fb42e140eb84be013c4368d3302d213bc93093fe810b097c027809b010a013c04d825f031a0efc075929f0602123423ad0251e4a1a4c23a84f509de3a3a246c25f031a0efc02780eb0136123498d932a89b7001c51a4085a6f602120eac00703aa363a26cc42b257a36b224dc6d9060d124e5bd86b716e51156577807d149111068c68bb50a5a2efa212cd6911aa36a2204cd691b520e1c70643ffaa4e44244f04363a58a0de41fc418d87ae54f20a4cc2122e22fc2082cec107063aca00cc4490812013c02b844120e2020c04d8455031a3dfc7f1814907fe1acc1e1801900a204141b180a527990d8e1b185631dce0b4c67e43ff8812013c04d80570882063472d804907fe504c0284149809e102404d8051031a11040e180571eb2013c0a4440b8e8a378a0c6c3f1032e115485f84490812102c0278441084a020c04d818d0d66076c052920108a30d8c2b18e04831b06349c1933508a111762288df5070a383222ac04f00ae1104124800b0496188420487730135114e6cb8f1d070a3d2a204c425088e3822082c04f201a4e1a00cc441009e42a402b810527ee418400c840888a332a41698d8488831104205c425088e013c04d805708162c9c7044441888e11240088425009e026c7268da907be1102226c3871b2d0fc602783f08883110471c844d1dd60b54675444d859e4ee2220cf85276d109e6078c1317b5004602780110135109602786d507e3102c04d403d807a4b9a0ccc19907e2250a211c07d11d5100e86b952887e301f447843d1845a08a47c4929f01350c061808e43013506660cc8449009e026c1168229199a18d40cc8627009e026c20586d08333013c04d879d045a08bc21186350452189c0cc83f108060f4472e82cb0da23c821f8c22d045e0fbc49d4199845a08a4027809b1c861e741f8863925ba0662211c79d07e2013c04d8639045a08a411784431c86110496e8d6687a3100c1e8844b1e4d100e116844b1d6d06669d0819887e31e741f8892b009e026c31a822d0c4e08bc49a86d10d723c821f8c04f013608b411484430882394a1aed02f01350d6e30f92e28533020c214905e847717449674103800e08b493340ff88f60494a0140eba5f609240228412810b095c68a8b8b00be4fdc72184ef02d1006600c8256803f021c42281da8033013c1e1835b2402027c4228019003e3772011cb5500fa29ba00fd4512a5d00661509531053100462058414800f004408180ff00fa10b400380830c6e1894226872d010a18cc22986cf0a12100c715823b05d60bdc3cb924d01d6257c77f841b11e9004608180070106021422880111ac20064a5393d323324a3414782950401006607f80071ac2) (ReplayFast.packedGroup 6 0x1b453a43178c7613fa0f2c3e303c90c3674483171db10c1673e848718e90bf67588f1506423a4a17ac04f08210516241863f02890ba61fe82e91b060e0c6c542e987023b82072c0e518e10ace2e38d631ae1072602787ec81db38340e48df480df00cc0278fe50ae220a43e480ed00fa01bc5e1424180ae0f840bc8374840b087410283fe843b14f42a089e0840b087410d90d3040908765dd90d30435080e29e853106ce080a10dc21b177e14d44f0421b8a9214c44ef4219888201f419a42038a7a14c45dc41ef97ee2fbc1c08bfc8367015c33f862105d1063e75e8f45059a33fa0c0c17d0be10386070818103de10741b683cf00fa10b42078411133e2254a8685e714f61b6453c4181804610b40418181080a12442d6818f0b16107c19b889e831f0044041842d092201f481d8a7c830301f4008942f150104664cf81158b5a100a070c42d02fd008e03e8a728023015c0418011011e008a008c08f01061e8c02b821d011e038410c81151382004410d84050bd60bd2070c21d011e015c0704115822a01b410c808f0e910456120808f888e0632008c011011e0aca070c06d14d5023e02b821d14d62d240f7892d125e10843f2887110e63efc410806b131206040c78119022a023c3d4832707a5023e10e80571692108453585eb0822103c0f785ad125a24bc087811d023204544e08b510db22d3c29e92f12a12259c439887510f206cc41087e71126080c07087a90f5a4abc18794b5011e2bec5a642b3843201b4120c21d00ae29aa10ec0570e99086e02b83f114d5086602b8ac683cf29a403e8b4882472e7403e8a8c810b02143cb81e70432086c091924d05fa01b410e850d251e258412082850fa50876042879703ce086410d924d05fa01b4159821c8483493412042b383720f1c120c9611e4d086e0428363082d086630086050c7643ec1fc85991dd24f4420b41e78f2e021417e860700ae079c30086450bfa1e8a0f3c0570f2e08a409182410465048e042879703ce0bf4114883f0432048c2098f8b0eca10cc1ad42198b524934036865b0c521dec12682b300923e6c52d8aaf152e2a2c298902a83cf08a401f823281370e5c2858024810b0214122809a810b02141ab82f101f63f6420684fd02ae1e5c10d411186862a52042c085047e026e11487d4810b1e5c04d82b312ae079c2b285fd01f60bf40368eaf010a015c7ec85010bba08640dc83cd12c20442042c2b312ae079c2b287570bfa03ec11483050a1a02120f3c75708520d7420284da81371f1417e806d14ea0bf4036841101f6026c18285ad03ce1aac1868a8f069e106c21a883320f625c43068aa50bc61332186c2fd00da026c0f382fd0bd201b420880fb060a16b49b486db069e1c94a30830d1509026e17e806d0db61abc19d809b06d6297452a8a590bd21d441ec436b8dfe2a6c2f4836a8dff2a042f4834f0e4a29da19dc2fd00da079c35782fd0db61bfc19d436b86d62a4219dc06d13de2a0c547833b2a5a17a443c872511262a143808531214a2a2237fc06d0b5a547454d834f083610d441888930d061bfa0f3ca5714ba079c52a430d883638d217ec2fd01060c343d143f9a1f63e2c2ce837912a6255a186c2b30bfa0bf4041805704521e5c3c1836301f60bb417183f90a0217542ee917b046645fc338830c87f31e5c114804d04650c3611f83c712de0c3475543638f2e0acc4ab85fd00ae131c20781f506c63e2c87d83790b320fe40f2c1e50db90d8e300836285fb0bf43d0c79b0921191635386051f821b52042cf8f0d56004c00581f30bc21664042450da6d2048a26dcee90732417a17ec79705fa047c32285ff0c52048e09182290a1a08cc962804d0826055c26d464584521f54026803f0f461e8417886448fab1e5c11947c580ea1e8a17ec79705fa1e8a159c4bd0a9e4ab42fe8757056607cc3e246298cb61eba19ac335156214b455143358a8614c454f4269872e085a113c335044e1bdc13442b98c5212fc15c47d39de234141628ec28f8b32cc114802507da013427d453fa0924fd2160c2c10a7d0af616082bc89370b0424d47b785824e9a3d9c2c12a651ebe1608ff08e370b04980409b8e36026a3d0cb7d0135087e10f809a8f3f4a9404d4007800e026a080c10101350806100809a83ff07fc04d41a98352026a06cc0d90135013e027809a8f0f219c04d438985820e22351c2c10d451dce160881c8ee30b04737476b85824e4a3b2c2c1273918c616086308eb70b04598475585824742221c44301351d4e1609172839b0b040e6474b85823b223a2ca3301351d065ca809a8e770b049c6473985824f2200ec2c100391cb616087d68e430b049fb471785823c5a388c2c11fc51c3616093a28dbf0b04934440d881a026a36ec2c126110536160814c8db32f3c04d46d7a65e026a2e1c2c10b851b56160898a8da30b04840456b858215aa366c2c1246d1b2e16089148d930b0449346c5858242a2361c2c121351af616090208d670b0480e46a9858247aa352c2c120e11a3e904809a85370b0414d449d8582127233fc2c1248919f616086a88ceb0b043ea466d8eb6026a31dc2c1249518e616092988c6f53f404d46338582518a316c2c129291896160886e8c370b04792461785824e52304c2c1273d181616092fc8c030b0445745ff85821b622fbc2c11e3d))) (q (q (ReplayFast.packedGroup 6 0x3a144148eb704ea1efc02b80110d8a092c6be861f1112351409c80530c7a061c03f40e399ba09d467c80570496288412440d1816e034c068822281af04dc13c40d399d2334406982cd1d760c7475b40d399d2334467d8ce5063a180a068c80910761aec62540b799d2334475f8d01044a3cb40088759063a311479c84870c7e02dc7a587dd0b92097c13a8d971d3a0154111880901a220ec0c180d2816f3cb418e8f390c7e004402b8713016e1b140fe8452816f3cb4008844f044a09d474e86650e461c64069883905561872055c6a70d360c02054c95b00fa253a038c289107d00de01b8bfe80df1c34177403780de0a142fa82ef008a13543598c3700de0bbc1428045049a18842fa871b071601c415e8bf90d9651646b68019101a2c8c61d8c2917e630d45f5816f186202a401b81c301562f5201bc44f006e034c05b883880e317642eb8ac107ed01be142807101ae01bc00882ed0fba1d6c0ca80e3032f00442b6856f06f20c3a0cac56d0ade0de415740e380de0a1403882ed0492002c4058621059a37145fc406f80e215bc07190cd00dd038e2b6860880df0a14038806f01af174c1784071850a0064406837f00ae0e8c1c583a500de0bc469c8bf900e201f461d8c3116462f846148bf30ad619240cb8b1b01c605bc5d9807b01ad01c632d824d004e0064406822518622c8c5f08c2917e615ac2278aa114b602cc0b7807100f60652037c5cd003220342ea850100dd0c7602b86a505d9006600c8c0100ae3f6418e827717fd0c761b5856f1802015c00c804d0d4a0cec0d3856d080a0dec17c81c905c62fe41b780110cc21ccc15786f7187e1e5c60c831d1b390dae2b78c0100ae006402686a50676069c2b6840506f60bb40088bf118360e143bf8c268677006460080570d4a013c06d4279a66641920d2cbf9081a11b43b7418d80fa2ab200cc72f003101be61b806f16462e1a037cbe109a630c200cc1a504f2006401f806f0c660cec1b5406f834a06341718bf903920eac041911500dd182632f8732831b006401f818d28fa0a2c616418d803248bc61a8279183e1bdc60440198032013c31640198b1a165425784b3222a09e40d2818d00321822316d115034a18b404181c905c62fe4037858d0b2a12cc32a95228c5b4454a04858d0b2a12cc616828d079918262c68595096619542579115034a0944361898d185917de20287a28033195412886c3131a0dac00c87ec861f2f5c5f2838517b90abe5fa8c41070a30aa13cc5950b1a09e4259829b05da300213cc2870bee16542c6922f095a057c027836480df2f646048c0309a601ba0d2c5950b1a06946b682ef0bee12ca0d2c18d0b2a16340d2804f0e3619fc32a84b30146222a0d2c0450b2a16340d284b30caa44dc33f82f91bfd06960c682290b2a16349178e29095a056c82a8bf9034a0a2c13c85950b2e16642c688ff063e30520d2c5950b1a48bc256815b031a222c17c905517f208a47148c1f251e0be4a5785d70b9a1e2c0d2830f17d906964cc8f54831b08a42b785950b1a1cec2ac8765055e0634022928f0e1a1c6c33f8655096651d42fb80a5004a069405e8bf90c12065c0f7460997a60b1c0a4418d855e1d9439d8557045217542b685950b9a163428086330c5a174c01f84b3131a0754360818d0f450abe3b2873b0ab217542ca85cd0b1a015c3048501055e12cc4f4876f17f238c43ce8752855f015c157828906c10abe32d876f17f20abc35086890e95182602b87650e76156427787890c120a246dd840c8f131cec277804500ae1d942ac82290ade16542c684b30f52103405e878900491ea614383608f1351d442d476f97c20b1460f406f97b2300c6068bef016601ba3b2c73b0aae17542e687650a02159402787a28ecb0be46004753845200fc3a987651b760bbc7148bf917f60c3c5f347658baa173428081c918011d4e2ea85cd03de140460080570c651cee2ea85950b9a163427c84fb095e12b430b82fa8dff1d3450a41ef83de1bfc947872f80ae30020f7cbf7180200443b3840f082e07bc5f783df070e0144606878918111bfe6dd8051181119d66bf82c91aed19b629e8549134d19167628f631de90ed60bc8173076918c6027879d291d18363068fd50ea61b4c3bb90048c1b1e0427b948e8c073cb41668cf88be3301460386ef181506762f8819d0a6a2ac22f8c19d13550ff62cc85950ade0ff22f4cc6d1949178e4458d9b09ee02ec05f85c78eee1d4a2e1c65b00920932084c63b07ce18ec33a8109056d14de3a68a6a8a47065c5a941fd8492092c00681fc871b0e3477840c981924b64180450d8b5614da15cc62105710a663b18298821b151c086450ba6760c0200fc01f0e910d3e116834e81ff020c2914087810e03fa26dc0450fe5132e4e18302896f371402742ffa53e0bfa220c76f033110ce117870b00b110b63018010883b1fac33644118ade170a184ccd3061110365fc8c1f058e30da205c1a107710f4e07e83d287ff0dc41e343fd80ce00921fcc4cb03310f8e5fc8c37059630421ecca450f9a1f6456543d3847e0c221c4cde50f7232ea1c0c56509f90dd615383f686c70d8c1ba436d984a17821b1c44700ae1c341b1836c86eb1dfc20b436d881638221b5cbdf275630ba1b1c7890c621cba1a7c667096d0cee145873a866f10a41c4433596f2) (ReplayFast.packedGroup 6 0xb5411887830efe10b203fc07f0f061dfc00880571c6636d41c383831ade37ec0b485cb23b905a61f883df081d01fe3c1807f1c120a14a4b407f80ae07f41f887830efe004402b86c50e3601fc12586210492002c6e282c5107e0d5208cc07d0231050603e80e11485045620c8083022a072408a80b514e904561558a7500220aac885840f0f2e10643f6802902fe29f4391834328823ec45298357044e148434082ab002229f453b8525234503b602b81a30022020c1a390e514f903a607481ed116503a60e28a4481a7011432a825080870c34188830b1d5100f681682be8053034c01e808f0086015c04187a3098e00a420280ed01d20c9421c8f5b072618ac5f4868c81db034c04780830f4600a4202803d0086199c3468057078e41e47ad8be88053023c04187a30f0a015c3f680d3007a00a4021840f07be0f841ed80ed022a066491081410e7a1cfc9f684cb08921ce208ac0d3011e103c1f080570106131c3d18785008600a401e87ed01da17841ef82f50cce3f5c8bd8293052e1454287816881db103c1ef83db0106165c74a8fd705263332069c08f0086015c04180ed03a21fb43d184c70f0a034c20782f5069e0f74910859703c9034e04781d1022a023c04187a3080a023c008802901a613620e8c03d011e015c1e3808f01061fb401e80290086015c15781d703a20b8c14982c10d1a15cca5286670cd21d9c74a8e5b09960f7415f42c1807a023c15782e303a219e417482c105e70aac53a42e982fa020c03e80e11486442c203840f0c6e0ba41018ab10a4e0da2174c07d0022020c1748123286a2ac2174d1a304450b8e02b83c4855f015c047803d078a023c069803d0052004433c829305d20b8c157834314e90b8e03589ba8583015c3a483d881db1d7c069c08f0106404a01ec0ed007a1c2c3d3403d811e020c3d180ed00ae0b041718cd520f20f7c31581750f0600a402180570d1a00f42e584ca807b015c0698ffd07560a0401e42e380520412160c0ed00ae00a4160907902090b0604780290f0603b420283df20ca393210dc17325f103b610d877f005203b210dc08f01b5067e049879881a716ec0d14087880214f422a403da3ce11cc2a98199007a067c04380248053034c01482c1011e015cab2800d1ffa100c1bd41c981c2100483387cc81a70b0417182ed04f60a3406940e998b21e62014c2c100ae00a4024956504f6010c4a682ed05c6034e6f18dd3061636fa014c08f00ae00a414683c4805300a416080e9011e19cc069807d00220b8c3bf8e4712c2072474f8f3706421e5c7a641c980221c8c1114029811e29d416080e901a61dfc014801103da0e82074c2c1011e100a014c2ed05f207241718057245e004410d84531c8e02cc34c8801101e20444098503107a1f1c3da82f318a636646c280290286190c0748d930992134451c8d9485e700441718e4705f2086c05981c908a61f0400882f9043600bc0e4845305c6391c05982ed00ae48bc1798c931dde3cec0a180e90992134451c8f4285e70bb402b8011070a3b6c78d8fd904f60c2c6bd42c1811e010c0088057061e0a6c20b871104a219fc1b18783001633a41c8845d08a5086e1b58ca8816b0cec18e40438086194432a862300ae19e410d8447078a1a2c05a822301061e8c008805702fe0abc53a8f8110fe20d4160837706860ba2160d4bb080902d6041817d04460abc53f80b500210abe3ec8010844701ac53e421b8ca219543118057055e1954328810588120042021c6530c9e1954311862100ae020c999821b020a1e8c0a082230d1646cc3c2933300ae335472d82c106ae103c6e28e0320664bd40218cd08583015c72d8083058254943aa82f28583020c228422380ae0504328821b2666020c3d186550c461a4c11182af99aa03b60768010822b0aac08a8a748447004402b8d7506ee0de420281771236258a082c21b020a088c999840f00ae05041558a7505820d5c08ac2af02290b063498be306c9088e999842a820b015c0828141a6660a4c1e2410580ae188c32a86510816396c00883dd07b6041410d81c30ca6193c20a84050446334416582c10eaa4f14359815d1a6e398c63581411cc9105699980da8817004402b882306ee35d2201c0830bed086e10d93330ca21954311862100ae066400881d5079a068c204421b8ca2195400894ef081203b404193330c9e1954311805702ea524480187cb23ba17da0cec19d00fa086a1d5c75f07b622021b7cb510a6a27021b5cd03070a33ca1aacf131b120e1476f430f851a1b0a162c011058a0b4c187433b8d6a004218ec01101062bd45228fa30f990c3e76b831d1b021b141878ebe863b0dfc1c28ebf1d6a07f4187c28527790bd68328417081e1d7497b8ccd03de1c5c36f411581062ad454b8115139d0b361b1870d08250af60638fb6855f020c2d38a7f08060d52155c083044b01f419a42238022015c734877f1e9611341c18f1d07be05d497c8cd083cb0f741ef81e4832b08bc00780210815063e76682c91a21061e00287aa830708a4116830081ab0ee406a837c82df3b341908ea681c717bc7b840df8a6a151c5d840d3882a0bd205bc52f016d03463ae867c816f268c06f8a9280ff33dc656402d99a2063c67480b7005a31143ac8cf9059a3ada016c0b701a633a4668802d090e034407182cd1262)) (q (ReplayFast.packedGroup 6 0xe3c9f581f5060e03ec027879b07de10643898301066603f4149879500c625fc09580a90a96429c0bbc87710fe214441a9019086a25d2031c00127d617643ae837500c60efa054c131015200a2031c47d0b42018c33b408d80021d7400b8565060e03f42fe8199011a00542b781f706ea43d40bb82c51bfe0004183830101f6013c1e28be923da16e40f642c580021d7404681990aca0c1c07e801506ea0d740278fbb02ff00046ff41298a6e1d344e08acb16a20dbc0f491cc811b0d7400b934d06ba013c1d4808c805f00047944017800215940278017060e1e6c07d802f009e0cd208bc129030a46aa00bc00105c600042b28307022e03f400b81a68267000420c83ef257902363a68b3c802f00042b2830701fa045c0d08017000e03ec3cd85fd074e1cac394839b157a532c16281bb011a163c1658133053e19c40758059097e05fc59f42cb80021594027830701f60b2c5e690271c16374c00083211b810b2e0008d6523224fac16542d180020f146ff401780021594183879b022e0b44290804f12fe005c0be80fd01ea0ba4389918905b90ba600082e38eae159a16ec06b0e850b462b2879b0257000400b804f060e03ec07a812b045725fc1158543033a15247cb89a4845708ac62b8dda8153256c0548422858b00040278565060e03ec1b28300822f00040b9817527d615bc00a8565060e03d407d87571bb2045c9b582c485974af421582191c390b1602782c5009e1d5c21592e0858b4af42158d271bae0c7c6e14117802a045a160c5370e9a01b45aa41cf82e2068419181cf10bd0abe2548692806f00dc32d877102810896112896085570004222427b80023d9a130c001071a3a32128c2bf0126421a039c0010ce201cc4c283068497030c10983e70661092624094ca848b19442194241824e4b920f7c07d153902de0008e1680c3000405b81ef00c236ec3e741ef816e222c0f7876309ee02fc12040b7816e000412290650165091600082451c6241941c442458002419404140b78ec602dc0f7871704831b7c030d06500c2065a05bc00100fa090405b8cba848317f40008c01000241940598771010507f603e899e83db00042b0819d1c250796000930683af023c3d141d180022fac61c832d182d07260008e1481a700040698e14838b000462f41b380021f3a0cbc001279d0646000878c830700041684181a66620fa021c04305f905fe37184c282d34cc40b4851318d505a613888f681cb0e5c8da40318062039201ec0c7007901c603882f082933bd44ca8efa8287189c31a86cf03050506350856882330df41bc82b1048a009208ac6971da504161b8802481db099474840e981d21be416e40e99ec21bdc77a40e19a164f5c77b40db8772066205ac0450cb6178a047d33307ae023c05a80db250e37bc05e804f266a1b7c25b86a71be2237c37585730ab237aa06dd333011e02d402780618002018205ac08f2666013c00087cf0c6213bc6f293cb1b56375426a80011c263984000827b04c1023e999804f0002023c059ccbb29323792047c001009e4ccc6008083071238c402787810ee1020e70b8de505a632ea03fd1fd22c62032030d28705a1015e05e91be8003023c0004051857e3e3c3b0403f9812301c3748c0a805334b469886e91a5d00463c880608003036c0008083005100061f8803f01c200a4000805106ae01f4176840507e21dfc008805700fe25841e285091bf100a60a083f1016a02ca000c3f101d229d40a080e900020fc405980110f061dfc0148057078e522c39190b08003014400084050f0600a40dc8ba911bd03a61f882ab07e202d603e80b481070fc41794001810600040668051080a0fc4059817f00da17ac074925a81070004041805105f210141f8877f0022015c1e381810209020e000805100ae0664041807f028203dc119408387e200fe041802f82321242000c0010f060144181802f007e03861f8807d0282015c1e3877f01d900fe0a0805107e2015c0cc8119022a08cc01f8049047e447a017c3f102fd000600083f1016605fc03685ad244e2b62000c001005d02ce1f88a74805f088c1f887830efe00a400880570e460f1ca45400180021e0c028830307e20044111819114ea0384008822303220fc40288405148625840dc83f102fa020c3bf87830f0a00a402b8be9101a00bc3cb807f1f3a089a017c01122fe09040be8d9d0dee3bfc1c28edc80031dfc0be80b30f06014418183f100ae020c00081b91c66050c7118571216200ba0a1cbe9101900be54b806d178500063bf80b30f060144181840507e21de43c280290022020c6628e331bde00bc1c28dfb1c120004711857121621f3454b8bc301d21d2465840b38f06014418183f100ae377c6f78e09079a09dc1858dc880ff0fc408a400180ae3f6413b828b04be10148db81c3101a47f4120848100023b542f084dd0df63b42000c4c9016600041858c7e8003050c6a8800080a30fc4207805102d201fc3c187850efe06cc0a4803717ed05262ea8057084e1a942809115032e0b4c0a4843d184106ce0e287790f0a0792028c3f1081e1e143bc807f02d201440d98bf703c906ce03f81b300a10716028807e82d301fc16583f10f06103c0e2807f05961e0c6d1816907e2103c3bc87850efe08c400882b30ece07920e2c3df1b4505a61f8840f00fe) (q (ReplayFast.packedGroup 6 0x63e000818e81570004055445d800238821e9c00107a5114e0008c1687c700041f1440d80021032228c0011821032600080c8889f0004623444d80022e22225c00116fd0dd60008374858700041614447800233e2222c0010d1d11060008566887f000424d443d80022e0a21cc0010e2910de0008dae87a300041e840cf8002033a21ac0010f3d0806000820083ff00040ff41a9800206a206cc00101b10cde0008336885b0004712442780022e32211c0010e1d107600087da882f000459144158002453a209c00121a910460008744881f00043a0440b800231e2203c0010da9101600084128807000477443fd80021ffa1fbc00129f10fd6000924c8443000411043f3800239ca1f8c00108390fbe0008f908613000418443ed8002508a1f4c00126510f86000932287bf000498c43dd8002142a1edc00125910bfe00082fe87b3000494443d78002417a1e3c00121c10f160008cde8777000468543b7800230d21d8c0011a210eae0008f528753000468243a180023a821cdc0011a0d0e4e0008d52872300047a7438d80023bca1c4c0011c210e160008f5c86f700047514379800230c21bbc0010f150dc60008d5486df00047af436b80023d921b2c0011df50d8e0008c9a86bb00047b443558002343a1a3c0011e5d0cee0008e188657000473a4325800239b2183c001060d0c760008daa860300041804311800232aa187c0011ad50c360008cf486170004619430380023d4217ec0011a2d0be60008e0e85eb000460042f380022f52176c00107e90b8e00083f285bb00047b042d780023262169c0011ded0b2e0008f6a858b000479542c180023bf215cc0011e610aa60008e1a8507000474642478002393a11ac0011de908be0008ea48457000465d42198002350a102c0011b8107de0008c7a83db00046f241e7800233b20edc001190d073e0008d4e834300046ac419d8002355a0cbc0011949065600083f682ef00041f7413180023b2a095c0011a8d04a60008dd482470004766411780023ab208ac001190502b60008c4e81530004692409b80023b8a046c0011a95019e16980b6809f02dc00080ad1a1100a635c80b68043023c003c0a90d8e005c00381150ef61ddc010804f09de13d407c80f30052019c25880a10116065401240678002001c00b80a90d8e1dec3bb804f00521e6c08a84ef00ce384c04683ed0e5a0862014c56f00521832046c97f0e92150c523406789de044c10c843712a90086000808d01521dec08a8017000e019ca5f90250526110401087a480cf001c0468067107d00862ac90170d8e03e40798159029e00841fe860c80cf19ac317862b0152023480b87770ef6045436080170bfa0a4c0ea829506560eec02783ed0012053c0e7806680431dec07c80210eee00a41f6872d09ea1b0408b93e90a3e0ee41e5808b1ffe07541419111013610ac440402982e600a208bc2bb033600a620883b880430084a51802908820f040d041158002001c83293ce8227000470940e780020bfc2778300815300048f78006802f1e7400b408d832e001a00bc017000e00041db4017809e000400b8007107e023404f91ef002e02343ab80a901f2076c89f81a702e64012054c001000e005c41f827d0526023404f879b0eae06642fe87b101e603e40ae814f09ca13d470983fd0962401410c8475263e0b5c2c2911c811b0004901404f809e001a031c0010bd2311c073832d19bd013e00087b0802f4194003c0010aca0c1c00b8063000e1e6c3ab8567011a1cac02780fb022a15bc01080a901ea17f408983b1199e2e7c87a82b901261e6495e819d28610456027882b022700041c787ff01b7161c53940a980024b14415838f0ffe048c0368a72811b00043ab85670f36001c0318017009e0234962812b0581023600087570ace1e6c03180170aca0c1c07d804f011a1d344e081e716aa41ac5654029845e036a008c69707d1001e0008063002e159418380fb0602013c2fe84c90ed202a41bf81290f361d5c3cb836504be001c1d8882b29e207c46ec85e1173e091c271819d002234646ae8d491a7e2dac30840119cee00447228e80802308d440287b500223b441938f7a8023198c08a86be800f000405487570ace1ca43958713009e159418380fb060204a43cb879b0832005c19985fd071e461c00884bd21a60aa42908029022e001a014c97f02ee4d92008c0010f36159418380fb009e02a4180812906ca0f0400b87570ace0e3c8c3827d05222c2c3cb95350f2a03f407a85fd002204c45d6800712fe01b401488fd0226230a098c12f22aa11dc33b83be80231e5c3ca8561241e16f46b285f1026200448aa844a8263085c11583968253013c031842a8153000403180170aca0c0418380a901f603343cd800108320ccc02787970eae159c38981292abe4b22094c5370e9a04a45658b55040a434c2d689670bd62d342c590388153018c00b80a882573f241d440a98002013c3cd87570582159c046d55f0751018e000808d06ba159418380fb060205fc1c783ef00c60f0421f406380021594180808d06ba05fc1c783ef0f361e5c9f581f5060e07dc031858f0b2616f48698001009e0fbc3cb80fb087e0a4413e82930262019c054800680c700041ae808d0f3628ec0bf838f0aca0c1c07d83ef060210fc00085650eba54d4046835d02fe) (ReplayFast.packedGroup 6 0x18c27384a129e6511c8fe8027063a523c0c693bf089e1174240864104e2045c18882ab026e055c263877b00a6063c1c38238822f1174227948f0902063424d82c9022e1dec0914117859209c432588030f7a556c095815704f1018e0c6828300c60604236865909e2045c2708ef90542045c11686a11b8a18940ea912480c7063413c824d0bb2196414184f1022e018c36086dd0041018e236818d0cb20a0c278824d058e3e5c264848102821ebc1f084c70986141437781b108ba0bec12f8281093a05bc247806285f706040c642c7a6b2008434a81d6849b19641418463049a0634142817e855709e40c641178bae045a150c513085a3f820eac5950ada075425a428388da19640c686a9291e1b4c9df91fd0d3e0f8490f879b04c109b625984dc84c3080c1b48527048715ec03e8ab0834b03ac0a8418d867207b20a8c5fd06ed04a60c68580822f177c2e340d385e60de424383b681a317f40688376808b034c022827905dd034e02280d30a4a0b9417d80b704da045c3cb8260822f0114069852505f60c9c05b40d38a4a034c0fe834d09b602dc13687970c020982069cdbb055501160ae815102520a7415081170506034c1d18243074a01142ad84ed09de075c05dc75706ed01161a58045266a041c05d82c7016e18340d2841712210b1e163956c81a7011431980d30dee02da141c15d03d9045e17282fb016e0c9c1418117063e0232193c6f7039109b6321933684cf07140e484870711098e0ed866505a500b6183828500590426084840684430674243839282c30c2432b86108277058409d81fc8253134413181ed02521354324938b044104a613181ed016e099c0e2815b0df2044a054c0a9064e04a2133c26303da1344136827304ce0c740e486730409098e0ac81c509a219d405b815d02261bd40e48d6d063a098c9cd82048ceb135418e827104c607249c582048ce30fb43e64665890e0e32161c2c30eee02fa331c77b03ad192618e826f0391191611a82d309060e32321c6ed11b1132e25884cb09b9158e7fc85628c7b137414a86378d02072231acd27027232f2318c5d706611846184947b05fd174682c84dc8123024426e45cba1763f4a2e4c47309b90ad62e88051056a4cf20fec1fd0b9116f62db84dc843b08742e585490b79161e2c3807d1495070e0e186108ae327cc03e8570844b0c040ac8306811f023c1124061811e0182099c08f02650b4604782d0810f023c0434071811e01c206fc08f01bd18be04786fe87ff023c1ff4537811e14da22ac08f08a9100604784008223023c088462d811e242a042c08f01090876047821c8407023c1014627811e1eca249c08f09251876047897e86d3023c1b4439d811e0e72248c08f092106c604781b08c23023ca84420d811e0832304c08f12c116060478580835b023c0d64603811e3a522fbc08f13e117d604792bc8be3023c8b245ef811e447a2f4c08f1285178e0478bb88ba7023c5a745cd811e2dca2e5c08f1775172604789c68b7b023c4ee45a7811e2a522c9c08f16a1163e0478a308b0f023c5784585811e2dd22bdc08f177d15c60478a2e8ad7023c54c43cd811e0f322b3c08f167914be0478a448a57023c56c4529811e280a1e5c08f07951496436851f853a134228ac17327d10dce1b981768a273f84187c01910190aa6154831d070e0c3a287c0a109b9142e25884dc891b029426e42bba2c61372062c1e90bd615ec105857f0b1247dc30540b988e63e5c2db85f90dca1b8c3c9878f00b202e40609177018a53342b6818480b3123415d856d08c201620f5d16303d511fe25e921f09b90fb6047874883d7023c03681eb14e901b6047806d03d62dec011c06b00461d4444d84dc8683023c45f4335811e286a0f5c023066a1d4403e81eb103629f219ac07d00da2a0203ac23d054501b6047879b066a023c3cd849100ea106403684dc80eb13743ab85430d0241bc4b8873710f21e6444986db29d501b61a190ea804701d43cd806d00fa008c53f407580da01f403a8a808047008c2a184dc8047008c03684dd268621e444983410db611fa1a0c42924421cdc8374023804601b218dc08f066901b603a806d0533023c53a406d811e01b43d08119811e2dea03ac08f00ea04645b14241811e2d8a08cc02300eb01d408c807d133e01d408c910b00fa10a426e824124421cdc6d889ec848301d408c834109ba01f488586db04824c3444b884d1f2627b2120c3410fc2224c9864119811e442c50d808f09ba3e9c84386db138e01dc2a38681068a1c0c448831b122101d606d876903ae023c885842907da100c1fa81f50ec61c9c03a833721564b348298233258a554407b81bf04823eac4ab811928f20a64184878702a613441e5816881b7023c06d4509880a0bfc32d86ce80e74224039439f8dc214ac1cf8725111a16fc42c87e28a070cfc26844f78d6e02da26ec74f011e2dc226cc08f25690f8e05f80bd00320f8a269c343116d121611a81db090a0e32268c08f14a601f458441ef811e52a429e854303dd001e0478229045a001a215c08f085505260668308800300040a444cb80022e4a074c00101d102ce00080b28107000404141438002050a263c0010bd1130e000852881c3000407044b780022e9a24dc0010ce911f60008e8682df00040b74475800219120d2c0010349))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfc2c5857f0b5e0cd405d80b50152159a05dc07d016616143a386790d0245e426e40b38a621b8405940b5aa6e21e444981fd021e15241a2916f2352432c26881ab1f4a1372059c11d0189029e07480b6814b1be43758eec810b05940fe40839c0e38243748e0a803b47f400e404f8bf653da00ed105003a013c05091ba809f46ec00c8041040200740528b06803b4ce4020806908ae00648fe9105009e3f742338c3d0c3e1884311865d0346020c04281fd0402029c199801d081214dc317874d0a46174c5ad8541197d02160d1822523ce0ac42d282b30a6e1d345a085230ba6164c10685270dc2367a041c08322a6028c2688085014613441128153057e4df41f785cf029e47ea041c1fd25720c1c05982a90a6e1d340a88082816710542fd80ff07de18c2042c3cd26a5020e66085d2809f46ec88291fd00820064041932d0e56013c00e83ca810701048828fdd0e5602ea027c13f0765007605182910401006609c80190106013c05e8027003a1dca027c01902721034013801d009e1d5c05f87728033034c09c80b3250e009c00e81fd0272013c0428007004213bc27a84e5016a185c2ca80191c52146426e80c70692037c18540c78bb2175c6108c2309060db2042c01d111500ee1cd8325059e0e3200ec01d03660074063803b027204ca01dc01d018e04e4079803b03060214068809f874a05fa042c01d036500ee063813901f20074079808500760342042c0c7003a04e40278301059a1a941bb823b02b6009a01dc63903050076063803b01e6073401d80c70d8e03cc013801d004213549478085078615bc3bd83b50c1900ee06380270076041c1de81910cb6135405181390c2e02149aa809f0e421ce40a6801d009e1ddc3bd80bf0b324fa42b184170ce1064609c804f05850076003801c818f04e40418139009e031c059409f813e1daa0c7c63518c1063627394f282bb13a47ee4139804e060413c80a30c7904c61b385e280cf0b4c03383ba809f17f402785fb026204e42fe804f0bf6173c130908500a504e63c085fd027247f402785210bf607f4445815d09ba020c1b08287051212c20aec5450a760da20a8c1fd043a150403e866d06d1053e8e08260827304e43c0818282731e0402785fb0bfa173c13c852104c204c490f91c123ce053c21f413189ba07bc29c8368809f04c406687810322013c09c802702be1ea209cc131019a04e2027c78102620334027843d004e0a1c0c04133a66a060a098c5fd0262222c09981398f02020a099c279026308ac098815d022504c61158781030617f499a81b282332a0403e81188257481488041298aa21372091c60703ad045e03485b481cb328418a8cca815316b430588751f42444c48840878b761372042c28b09a901c6521807d0a55018e03e89ea80a70fb4043403786e20dac196822e804f009c0c6803700c635b40294063831a00dc0428ae100e206cc3278062810b063413c8085031a00dc943833b016e05743758112810b0cec0c68279006e06340a780a880e3009c01b818d00a7189c2654037831a0604155803700a6009c03884cb010a523c069c781018f0bd43b84071806e014c0c682ab039a18943508071004e1b4435e82810f021edc8418b6703a24492042c6a1004e13ac2ac84dd01a60422038c053031a4d6401bc22b006e0fda031c6a900421eba029c191006f0214013818d006e0e6c155805309960a2414d85c30622111c5ae838b0762186c03181d7061a13243b4870680a714840c6833304620214357803705b220544478053078a055c0cb832d0e0100de0c681c500a6021401b8071004e063426580c70556055c11040c78cb6137413c81570ab208649df86a91a3d00de0e280850cb6014c013813903fa00dc06384cb01ca13742ac86a9040a0cb418f813081cb009c13340c7810a01c40c64037810a06347188781006d02160e28053004e00b40c680b70996099c042837b070a09e40ab86e907260ca41b787970721021613c813702ae021449888290f7e031c0ce821904d62cd2063c93110521efcaad825f030102160cb83bb078a1ba419483550f2e0ea2031c2890d2645ac2ae85b7201500b6016818c80a7063413a8180805b0a240c040278556009c0c6802d008e0574029807f00c6194c63b84e31199014e0c6802d02ba009c0298d6d07e62b840d9405380a6075a031c0b707e62b8422586f50899014e0c6802d029e0574023802708ae1d5c02987130efa018c1ac8021056e08b407283ed044614fc2004063808e009c08383e32325014e023815106ee041c9968c7708ce187c31083f323ce1b9a016c027016e1aec0168063010a031c183875702a20ddc1ce85cf022e102c37480530c0a0fb419b8454822f31dc4308c73001610f424b843f0a2e080a063c04d0cc24cb405d40858f36018e0eb8027016e1ae435d81290bf2156c27f863b00fe0c1a016c0270322009c05b86b90d76018c094818d0d4a16a41448399005a021408b83f2810b17fc0638605010a045e2ad81d6810b22743cb82e2805b16a40c68289004e00b2031c65d004e063403186a50b5201341448399265a483c7ee8559099a0fcc3cb863b010a04cc1ef4063804e0642029c35505aa0caa013c46d0cb2009c406846b08ca002c27384f109c2073426e83e10042113c24486cd0ae61172013c46d0cb2) (ReplayFast.packedGroup 6 0x117c1a386e1048505e600d856b152e169c2f291a3042217dc29781b903c1011600d801f01f2008429085fd029a0664202853702f209dc89b828b008905e600d809b06a615ac54b91a30bee0c8c167403d838a047402c870b0bfa053400c81790b1a164406387331f7a005c2d2803d0a021774198835b07ca488201ec05902f23ef400b858d0eea00f45cf417980b21dd4192817928ae2e7a192c059230205342fe83250a0212fc2ea83270612005c02c81c5023a03e4196859b0d5617742ea83e50cde4882196c1990b42024c0fe865104da0a440bf432b8bfa05342ea830f0a010c9e7de8058838b01640e2817982f24d320e2c75703890c9602c865d24bd09161f283d6838b006c29b80590f36053400c92cb04a63ef43408245076e37645cf8149061207540e2431f84863f4c03e431d88e23f1218dc01b0db61c0c458811080eb0f0424680748623097c0fe430d803207947188474861712f48bb857509f6010409f42f58b7a172409142ef8146099a174c6150b9e049c28c859d161d0b8e88580da85b3134416ac1fd04a10b4e2e785db06ed0b3e24681e0859b187c93c42c98cb6050417342c7868a07b2161c0a302d50ade00d856a85571a44335866723210a867e88e37029e075214dc1d509a10a0e32c812a84f313cc11c81d684eb006c29b426b829a075a133c4d104a307b412f850283bf0bac65a41b7817a4dba0cdc19b036e077a0bbc3fd02ee036a126c01b0c110906095801d026508e62de801f0c2908ce25e820a8463006407d81c2844b080411241dd8082012c0ee422f8b9203cc28e422581f605aa110c20126ad087600c80fb0355086632e813e841b10e417c4123826631dc091420b8b92146209bc137085d052609b8148840b04dc2af412f826e04ba0fec137160d05ae0b581fc82c7058c0fe416782ce07f207cc0f903f903ce07981fc812f025c0fe40a3814607f2045c08b03f9080e28781fc81f703ec0fe42018ab607f20f7c54f03f907a62aa81fc82af055c0fe415582aa07f20afc15f03f905660ac81fc82b7056c0fe4095812a07f20eac35703f9022604481fc824b04940fe4127824e07f208fc11f03f903c607881fc81ef03dc0fe4121824207f20a9c15303f905462f991c880a7014c0a841d1845a09420e6c33f073d071e00c81d6838b0dfc16841a5829a0692047c08f0be90576023815c807b0fac01e4141803205020e1c019070106ce00c86288363006422241ad80321eba0d5c14d247906a600c86d0833b00642b441918032523a0b2c0190881053e00c86a2829b00642b24149890215820a3c48108c904fe240846a827312042334133896a1372095c4ad09b9048e25784dc823b152c26e410f89421372083c4a309b903fe23184dc81f3156426e40f38aa6137204bc09709b903a624c84dc81bf125426e40a38146137204ec09d09b9037634484dc81a7118426e40d189561372067c4a909b9031e24f84dc818b129c26e408b8116137205fc47709b902ee85085cc817342d419a406380c614a203ec58f00fa27d205ac58500fa29ea059c3c7019d02a6a0d94e107a9028626e869503f901b62ca94ac80d713742ae81fc80d350cc030c79b0231016600c82e880470b7c17780208037006c3cd802300fa124418d85eb00e202cc2c2847300b21734358853d10ea21e442188930b0607f40e18553066a16ec0509179095e19e422b91fd00c2042c7ca91c10db612e438186fd09ae0ccc357814880c301f418d8071092201642e6858303fa070c19a86b110ee214429e92ff0afe162c05d405980fa124418d807101661614011801b00321b647cb90d303fa042c36d85490151008e00d801900fa1374036807103d21d5c01181fd021e0d142a38987066a016424885eb12a24b6c46580a90bda173406684190db6494c36b84410c0601a4a65921280b31e6c00d402380361e6c036807103d2137400d801900fa124405985ab12e2070c2c2887310ee21e419a86d91f7e214444985cd0176162c919820b06320cbca5a401b8232006c011807d00360c6c02c87270b0a04642f491630b9a071c12087270852100c1fa90ab20a608cc440859d06b60d3c04b92b080b307f403e80590b9a150424988550231016600d807d03d60c6a00fc55709b9006e05a806100e201f400d83350ff6124400f83ed00e1007e038807d03fa2c0c05f401b823202d4030807100fa17a4091849100d606b400f80c5160616142e6855100b2434c005801b017102d626e80c700e201f405a40c780c201c40f4811900fa07f408783450246151c58189890c3212442e687f7019a2174449806b0e6a04ac2c2406180e207a408c807d083217d43b181d700d6034426e83ed03fa018435683450a8e06a42c280d30b9a124c06e80c681a707f42a38345021e16c42fc854d097a553436d930d111a225c7df884d0fa2082c9598589019a495c24540d183ae458c03e807101a217346e583ed03f9034608c81d700fa01c403585f50ec610642f48335035a007c1a28061035203142c280590b9a124c06e8541018f2264959405988e615442db8f9721a61e4ca108fa90dc61b9402c40c5868a1b84299406b80e201f433c86810d061374268806b0b0a06b40a380bfa2c61732035c07100fa550c82c833500d206bc845806a816b04dc0d640a980fa17ac307887710a2)) (q (ReplayFast.packedGroup 6 0x19647d9936100be18443ae825d0c564a5c12282b280ef027409c809d00ee052a04ec68100ee14840658457023e07fc0ca8713242e21dc0eb802f2686043426881d5013204b404e410d8d0216c429085791152212c086848b03de11c4121411f8082011c004868100ee032c09b811f061207542688fd1028e187c12d93268297075c10c80588263032c0ff813080ef1e6c03b413186120c0402381b6823b052c2c241158ec6036a03cd17d11bd01de08c80cb023a01dc0ff85cd0d6e02dc32c8469008e184203bc131023a04640ab854d0b9a1adc05b86590d9e4d24a3c82e108d2010403c8681009601040058009022a01dc19a81dd161a093c213829323fd045608a836305ae0c8414081f680f31344348868500f1055e098811d068104c608e811908ae08040f485cd0b0a11c4370884e823b046408e820103d2051c06586590ca602dc35b813102ae0754268835b0d0a36320abc3090602237c0ad917d0a49047608e8c3d0232047421b811f016e1adc2b8904703ba04e208fc659028d047606581ff03fa032c0ff881f052618da028c5cd12321612000c05100021bec379835c820b144410240cb80fe032c0eb802f23f9038e21480da819701348fe409f8232244408e80e280f301e416b404d80fe04140c982db009a10ac0cc404d83260b6c0b580fb009a08a404f839703e6047c065409f82d6064c07d82f103ae027c20a8165042e055c44e416b82d60b1a0ccc177071605fa0cac05903ad04160828193847a099a082c10502d708f40fe410582d601343308105027e03e2082c0fb020a058a0bcc21d03ad05ae11e84d102d6055c128416b820a03ec0bc8c1d05e205aa0bcc10501f61d8c0bc830f1fc20bb40ca838b1c12044c375843882f30b6c0b54105847a1344082815304a104161878763047a03ec0bc81931fc20abc0268661045206640828f990562089c012879704a904161ba80cb020906660268661027e022a0c9c0fb183a0bc40b3417982be099a0b9c5490a6a090a0b8c20103ad006e00d9388828b006c22c4031803600c209ec01b0289044600d8110823b006c316410b80360d7a075c01b14c5037600d813c81a3006c94a40b380363fca001c01b0005029600d8aae813b006c4fb406f80360a6202dc6590339014600082dd0de20daa024c13f0b7900f60148118805f053401e802f014e00bc01e85fd029a008c0d59177097e0b4c12986e707e500be00d80170a6e00f42fe814d03320124028802305120a4c0e181ab183a008432985d5097e130416982bf005e037407f8433089210943848171094900be2a3802e80a30124028828d28ce005a028c14d002e0d1401e830900a2151c11a40518036006407a85fd029a0fc432895230e260084152804907a619e400b8537007a066406e80eb25961ccc1ee84330e120144252817106460f24212405189f202cc25e84190105012600b85fd029a00640fe8411009203d442d820f07e1012601e814d03863f6418440238032008a022cf3f014a3d047734017803600f4118814d043a0b4c32e84bf003203ec0228017061221049178f3c808b00f400c80fb02d6006c01e8231029a0874169865d097e006400bc33303aa3f6414c801704a613443898579115a20d435584332926104a01ec2d1009201643898045054a14842fe814d00321dd402d82df03aa00f43cd8051023a034405b810b02e61b6c04e84190afa228440b806f08be064c121409d823a01142fe87990b22167c2cb82bd013a078c7fa812f0759027602285fd029a041c04e848d0a02107435541738666072a085c6790dd20d1c1ad917d0d4e1e5ca91829f057a0274246841d057d034602c803d0032011402d82df03aa1c4c02483330f36014408e825f0a42053426482930522034408582531f55042e05b86e9067503462be88a911261c1438186971b6600643b4864705ae1afc44388e680b7016c01ec01b009214dc01e83da80b717f402c8049029a0c2400c83d309be1dd402d40838afa228440b806f06a63ec2037c01b0326169a02dd56104361782028c5fd029a0524124924e80930164389805b01f21a042be804500b60064172832b0bfa01643ba82bd0402148438982db01f207bc03780830cbe00f40cc813b01a2012420186ab04960142024c19900b2011400c82e50cbe016c07c806f0a421c4c16d820103de020c068813b021622ac83d88a110b20cac2fe8775057a08fc0a68135201e012428084b9044646f492a824281a317f40a692130126092463140838d0216c42fe814d0afa228445488ab10b2212c83d831f08e2122c22b850109720c72037c05b01f2016491788412171016e022801905b60b1a024c13f010d011602c8045004201241d78da109a21a142f78fd1079a0b12024c79b0042011432f8019047e04fc024806f007a05340bb817f226e016a024c0490bfa053428084bd0291016e3cb88de8093053400c80fb03aa1012022c059008a034407c803d029a006402481fd081d0126010814d02ee1e5c46f82850105011608e8021029a011402480590cbe0ebc3ab873304a6548c38481710b42016c0d181a702e62e7c202828503c505c60b881a6808b016407c8021029a006402280fd047e07f4202404583324b2c010865f003e03e404987330eea0474290945b008a0a14143895700361e6420c853702f2) (ReplayFast.packedGroup 6 0x2c00680fb01f20c24007800b0402005c0eb400f847a3f42006c679001607bc07c82010a42006408c83390d721c14446889710b241ec96f824308e21b8428385bf0b89002e005803b001e0034016c64f05410036037800f029a0464006803b0666002c01685430a5a090c11081eb00fa161c2d9841f035e407c0ea84d100f636f2016c00f001a00ec005802d03aa053c01390d902a609fc01b402d89a21a1416e400f801600ec006800f005a01bc268868506660b742a1852d048608840f5807d0b0e16cc03d8a1c805b075400c803c801f00ec00781d5052a009a007cfd10015003601d800b0182003400782950556193c32984fc801f003401d800b018200b427e8653001d00b6006803b0016193c007c2ab004e0752006c02d007617e406084bd09f6440432c805703d6088401f816300fe18549f3935902421b943c780490f2e06b477c800f001a110c0ea81fb06e613449bb83cd02d1015e02080490c2900ee01d81eb0182027c0eb403b8182002c02b803b00b60214049807701b5024e1e880130aea168c04987632442031c062821f05ce0bb2063c3d1002615d42d180932442032c062c2ff018a14948be8ba3230903163338e3680ef0f4400985750b46024c1e782b5086a032c24284cb068609ec339852b08420e8202dc0c107a200ec00985750b46015c005805b05fe032c10f839505da067c06d8077018a14ac210864507520eac181813d0721031606583430c89016e060809f0076075c0b385f900160304061830b26e100ee060800b004e00ec27e830923a6198409f403b80760bfc30b868101c100ee35082c90352016c01d40578182027c3cb8056813f00640a6801280af1e4400586810182075c2fc80c500ae12f48c884fb0b2a11e432c809f1c6e0bfc07080ca818b101418b801280af075c110800b0182015c19c830d0a5a16142c3807d022e009a02bc1d70bf2030402b82ff019613ec26080c680af15d40eb85f90182031402b80c7844a4dc40b340c58016030409f80412766021204fc3e71271002e060800b04a20b0c268400b8016030406381530466031404f806f190a4de404b815303aa13443cb81f9019e011c6e140cf8d0634b41948e1e818b031c15d800b03aa035406780d301d203140eb821d002e001c0a682d30baa12fc04983bf291a19da06ac0c101a9031e15d800b018e030406a80d304d6075c0ea806f0182032c18384d10666087416984c1097e1c4c0e8804725a503560e181d6818f0aec06340c98cce4362063c00b03aa1344060802d013e142c065816326c612da04fc35b12ae199c1a790d9013e13f2016c4bd02f1002e00581810146009a005c0c1005a0004060802d0016053c86c81b30d3608cc17f81211b89002e06084fd0612101411385a90c02002a016c01902321ae405b864f028200b417f40c181f6031c06082ef004d030607d801902321ae406080b70c9e053c71b40c7818e03ea060c0fb0182031e0ac8026818303ec19c801902321ae406080c709ea1a0478540c781f60ce432280c181f60304051801904f2142a060c2fb01f5004e00984fc813f032c18340778cce0a3c348403b83ca00ec24183e880eb0ac406d403f88f6049428c401381960c22005c0a30109002603b8013003e00243cd8119016e1adc05d400980261e6c32c800900ee004c00f93e30d9e1a7400586130bc1005682980da801701dc009801f28d201d417082f700d604a4083842326e6005410981f506fa05da004c077002601ac09485990bb200fc0c68009001604bc10b810b17cd00fe00980770252043c08380cb007e0d6c0ae830708a20edc8be86410cf6114c79182f2813b1b842c2407580ee004c035801f019604c403a865908da184203ac79b002501c608c8683013e01b64a48070809710640479033008f107c038401380de011c17c841f0836036c0388013009604c403b8f87258a06fc966859f210e1e3c74580ff01b1011e0098077021e10640e480b70dd20832009c4e7288e1964065801304ea0aa490d877b28e5004e331801300ee041c02584e7288e0b1c170818d001a011c06f80c701960ee41fa80d5049a53c42d0806d0c060854211406d820a1e5c0c7404780ee0274273865900ea012c06f8107018e032c268818d288e0024005800f001a2c34060921b055209d404993f3038216842b6818500d9004e04e84e7009601dc08781070196011c17b801281831a6c1274015818200540f88b0c80271494716936f00261314a55409d89ce08140254075809601dc08781070196097c03a804b0622032c03b8107021e097c02580c706a252346128c0f04e22f4203ac1fd10d9012e03a8077020e043c065804b096e134203ac04b00ee03e412b82cd04b1012e03b80f901960754025865d1fba011c3318308809701dc08380cb021e075414e809d00960ee403a8009001a011c17f80ef1fee4b8203ac0cb013a012c1dc8077020e043c0ea82a300ea0a7407980c9027611b408f40c99c5a017c17f83090206030c1ff94768097032c0ea804b019238b40c68308819301dc08380cb021e075404e8075053a03cc07c813b01e203240eb87570a2a41d402585e1265a4c74a28409d80ee041c065810f03aa0a8c14e80f301f2037c13a809d021a0aa208fc0790601043613a83d9008e558480181b50875027617f83090276))) (q (q (ReplayFast.packedGroup 6 0x5400e80f322fa02b43208bab0056200c3de801901020154651401d8cf231446ad8d5f194e061c07540158106006c001826f05920b8433c80c30066134414e91570d02017c07980150269000600e808305d60b8404286790042000201cc3832731000e001801d8d02028c281801a8007006c378808305920b8433c801d0d0e000c0048305006600e42438d3d0f2e0c6473c4039989a1e5c18c8c6e8067422428f400380361bc404182eb05920b8400186790065007600d86f101060bac16482e1000619e400e8033810a0084740401d80361bc404182eb05920b8433c800901e60074019917d18d200e4626831518cd00e662480391a6a0c4c3cb8d3a8073431c3dd87c301660392019c6f11cfa31d46a08cdb006609cc86394c90165007604182c905c214940398db68037020c170801b0592369200dc08305c2077c04182e1000608d400d86410592020c1708679001206240ed8263071a061c018401b8c82020c170801d0162006c018837f04be1a1c10183cd0135007604182e1000602340aa823480271dec06240038df6000c00f808305c21a84009801d1bd1004e00f808305d60b2417086fb0dde148433c8013010a00846788e57191603ac0028f6c80430b2404182e1040e149200fc6f5016d000e37d86f50a42007c0018021055a18046a680dd0b8233ba010c0130cf2115c29084830a16000c05181808007007c33c84570a42120c285863f0dde1bd4001802105be0b6c6898cd926f2338413280390a820a6a010c013003e1bd437d863f0906000c67782e51caa1484156867908ae142c04580a309a24ddc076401f81060bac37d82e10c7e120c0f380038026133c019845b1f96000a00ec01d0cb2008200cca1f0061004600c806101761adc3b482d906a602dc0088275005e02a438f82c10572013413e816e8023005c16c823d00220f043b480bb0d6e02dc01f801912920264014801f00760b8a00fc7cd123201a42c3848d0252031a008d0b500ce0464008827529ce42cc41690572836007a008c119002242cc416905727ca02ea008c11900a21a0c26880190d0216f433c8017017601b4111918f02fa0454071805d123202d409485c9002204cc020809100ad019e3cd801880a300641a9805109a212ec40f82930391014612f82d8808f10649b28879112621dc42885ad0e061d1c36d87370c05006600c8491008e117a00cc4910a920144033845e802f006400b811880a3044c06780770a220052003c00700a1033e00382048197001c12040c9800e048a00ec0070039031e00382f48177001c05d40c5800e0582060c0070c21027e003850880a7001c029409d800e0982049c0070289023e00381428107001c0c8407f800e046a02cc0070aed013600394a0808b001ca3c403f800e51a2017c00728e100a60039230804f001ca354023800e4d22010c0070d9d007e0038b86802f001c0c880288027001c2a080ba801f01948c2400b837a002c10b800d8bba00fa005c1bd0ac5001e00580070a8e0032003c0070576075a006c00d0225001e0a6800d0bfa001c011917700161e6c00740118b7a04aa003c013005e003400c814d0202004400386690cce005c3ba8021054a1c4c005866b232219e4a838082802f08f4aa5804480270064006814d002603d42fe802f07e20ddc026823a800f004400c800d029a004c07a85fd000e005c1f886550349005e006800b002e00440138e3708fe003c2fe8238802f0044003802f0032016481183bf047a02aa008c14d0bfa001c0178019001a089c0088059077e12fc055804d09f100463cd814d001a089c372800d0016003e0b98112801b003426882d500150036005807f0a9a007c006834500224c34007888c802302740c580d0801b003413a807f003e004408c86810e3e15f403f800b003e1534450800f90b2003c08e400d8782005c03f85b90022003407e80f5033606ec1fc802480ff00440eb407d817e09b2008c011068a002a008c79b002e003401784ef01ea08f4276802307e2009c394837f000e1da412f807d0016132403f8149030a0044123864d046e20143da80b70d7e1a5c1b240119e02394478190370c8e004203fc02f001a08f400b802306fe005c277800d00fa13246d28def1bd2191c6c8407d801a002203bcd2101b5019e1e7808e80bb467406d405b84aa036a02bc0d901b5012620980da80770f3c4174037854e036a016c3cf1f1d009e395802e802f005c0eb800b05b20034004814d229232bc1fd8dd9002e002c0a485fd0a0248a4017825f047a0c1c35580272156348402e812e804f0034004800b09924dcc0858d1b007234a200bc01f001615341a0800f80161e6c08c89490d5a07ac2c3400d8016035c013800f0c2e00340e3400f81ce1b24184847d09d61a84084400d80320464005801f069a1ae4340800f09de3c2a005c00d001608040f780f90a4200b400c8017000e05342fe80fb001214040d884bf0e260efc39f868100760ccc0ea84d1006e15e445088a9115a216444988350636524c301403b861208f41d2914709a100de2c281cd056d00b60b8800a801f03841648066801b002c0f7800d0d5e19e4100852101f2053408c80c9005a003c01b92df10f2224c37e86e1022100de1a182b6801f0464382889720f64b7c12186e106c90036006800f03aa002c7e880f8801f) (ReplayFast.packedGroup 5 0x6c2f386870e4a503c36d88770a3a2124237850d0f99001600d80050801003600084d10232006c00a80050802018c2fd80a11fa2007a002c01701ee03c40028ff90c3a00940068268803f02ec29c868700f6327200dc0bb000e000400d85bd116a046200ec0530225006e089820900a500661a1806e802b02ec009c53d0225003e05d853d0bce1364307811910f2032c4499250800f14e40894005824e00142ee81e921da0ba2002c1e9024e45b4174400380c200063b4817f0026000408c871d04450006001800f09a20004327828d05260302000c0051c5e0004008800f09a2046400a8291000e1a042e881d6802b00040028df68003003c2688003010600140ea80150002027c17f869b04ee010a00ac0050595003e12f8059000a234a001c1d7017600544478045000614e400d800f0031006e06686af0a724694488801103d2134c0524019800a1a047bc4003803216f404182eb004e0114002800321b2008c2e481290505000e021943f04ba0194001807c8033005445189ca802b415c357876d0231003e3278e36800b1c4c0028679023215f44519057001e005414680c5019a006c00c86af0ed9006e05d85410d6e054200cc00f000a005414681830ca200648e58e3680331cc40078005002a0a3406280f7060202f414b808f0e2619e408c857d1146415c1d3838f03ae1c4c03585bd00fe0324836859d017e009401b817a802b45d4002400f800a0a4c8ba40058012001400a8029003200241d28005002e0754180800f02b614940eb81e900f1003e0eb83a5000a002408c8019002e075411380ab011e03dc078838f0e26003c340857d239601fc451905720da1b9c08a801b011200943cb805a8037089c29291850f2e01249ad400f814616f4292800f02650066004800500320e9406281d50106102c0eb801f0d0201ac08940198012001400ac02f104e51cc01e81d5014e075c46f81e90dcd004e08c84f701750026008806e800b00242688005096e0e9439840098796134434183b70be25232002c71300261344002800907950016268833d0009004e0ec83ca8013210410181d3001203140af815303ae2c3c04980708013056412840058232134405d86830afa1adc2a091328007002409940018106000c320801b04de000400282eb0455001605880308003006c3788001002a0554698801501060b84000801b000609bc268809501120554004864105d60b24116801900ea00940b6819707262d6401880130ffa00140d08819006a0bf40ba8039039d006600a80010036000c137864102aa020c1758c9f006202bc01640158d02020c175801b0de2000c13780010012)) (q (ReplayFast.packedGroup 2 0x2ea002c43100dd000603780110176001c00580010416173c0508167002a0012000c0010017049c001801c800302ec0018013017600040b1801b080218740058007012d000600080bb002e0754268833302320564006804f000a179c0078725003e1b6c28d91b0801f0ccc2e4822f010e1b6c007401f8176) (q (ReplayFast.packedGroup 1 0x134419980050d06000424880470019000629080010139001605c80030922001c005860f10fe20d4002804b00dd00362e5806e8017179c05d40078a7a) (ReplayFast.packedGroup 0 0xc0048001003207b2000c01703aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29166 : (runProg 6 (evenMask 217) (s29166,get4 s29166 0) p29166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h106 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4926,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1550,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z164,Z3765,Z164,Z164⟩,⟨Z1022,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1022,Z1022⟩,⟨Z1837,(R Z6808 u28 28),Z1837,Z1837⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7476,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4168 u78 78) u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1143,Z5343,Z1143,Z1143⟩,⟨Z1994,(R Z6997 u28 28),Z1994,Z1994⟩,⟨(R (R u56 Z2864 56) u64 64),Z7669,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z466,Z4584,Z466,Z466⟩,⟨Z1315,(R (R (R Z5674 u27 27) u91 91) u106 106),Z1315,Z1315⟩,⟨(R u43 Z2216 43),Z7223,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4995 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1586 23),Z6466,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2507 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3858,Z185,Z185⟩,⟨Z1040,(R (R Z5159 u78 78) u106 106),Z1040,Z1040⟩,⟨Z1875,Z6886,Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R Z7531 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z4364,Z330,Z330⟩,⟨(R u23 Z1161 23),Z5385,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2049,(R (R Z7056 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u60 Z2960 60),(R Z7701 u30 30),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4757 u78 78),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1346,Z5720,Z1346,Z1346⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7293 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,(R Z5060 u78 78),Z923,Z923⟩,⟨(R u128 Z1658 128),Z6694,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2526 49),(R Z7413 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R (R Z6926 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R Z7595 u28 28),Z2768,Z2768⟩⟩,⟨⟨Z360,(R (R Z4473 u27 27) u91 91),Z360,Z360⟩,⟨(R u23 Z1209 23),(R (R Z5590 u27 27) u91 91),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2065 56),Z7079,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7756 u28 28),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4828,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1453,Z5772,Z1453,Z1453⟩,⟨(R u45 Z2300 45),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z5091 u78 78),Z990,Z990⟩,⟨Z1769,(R (R Z6771 u16 16) u80 80),Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R Z7445 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z265,Z4082,Z265,Z265⟩,⟨Z1125,(R (R (R Z5252 u27 27) u91 91) u106 106),Z1125,Z1125⟩,⟨Z1975,Z6955,Z1975,Z1975⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7641,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4496 u27 27) u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5645,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R Z2100 u120 120),Z7165,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7782 u30 30),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z615,Z4863,Z615,Z615⟩,⟨Z1498,(R Z6066 u30 30),Z1498,Z1498⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7330 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4942,Z724,Z724⟩,⟨Z1558,(R (R Z6278 u16 16) u80 80),Z1558,Z1558⟩,⟨(R Z2456 u64 64),(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z173,Z3817,Z173,Z173⟩,⟨Z1028,(R Z5141 u78 78),Z1028,Z1028⟩,⟨Z1856,Z6824,Z1856,Z1856⟩,⟨Z2664,Z7499,Z2664,Z2664⟩⟩,⟨⟨(R Z299 u78 78),Z4204,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1147,(R (R Z5353 u27 27) u91 91),Z1147,Z1147⟩,⟨Z2018,(R Z7003 u30 30),Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z7675,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨Z1334,(R (R Z5682 u27 27) u91 91),Z1334,Z1334⟩,⟨(R u43 Z2223 43),Z7234,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5002,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1614 127),(R Z6498 u30 30),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2511 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z190,Z3862,Z190,Z190⟩,⟨(R u23 Z1045 23),(R (R Z5166 u78 78) u106 106),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1879,(R Z6907 u28 28),Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z7564,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z4425,Z344,Z344⟩,⟨(R u23 Z1165 23),Z5441,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2053,(R (R Z7061 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2979,(R (R Z7735 u28 28) u30 30),Z2979,Z2979⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4761 u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1350,Z5733,Z1350,Z1350⟩,⟨(R u43 Z2246 43),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R Z5065 u78 78),Z930,Z930⟩,⟨(R u128 Z1666 128),Z6724,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2530 49),Z7421,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4003 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z5236,Z1101,Z1101⟩,⟨Z1943,(R (R Z6930 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2778,(R Z7601 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4477 u27 27) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,Z5598,Z1215,Z1215⟩,⟨(R u56 Z2069 56),Z7101,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7763 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4840 u27 27) u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5791,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2311 45),(R (R Z7316 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z996,(R Z5116 u78 78),Z996,Z996⟩,⟨Z1780,Z6781,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7449 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z270,Z4116,Z270,Z270⟩,⟨Z1129,Z5263,Z1129,Z1129⟩,⟨Z1982,Z6967,Z1982,Z1982⟩,⟨(R u56 Z2841 56),(R Z7647 u28 28),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4532 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,(R (R Z5656 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3158,(R Z7788 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z622 45),Z4878,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1507,(R Z6130 u28 28),Z1507,Z1507⟩,⟨(R u45 Z2332 45),(R (R Z7336 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),Z4961,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1568 u78 78),(R Z6314 u30 30),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7363 u16 16) u30 30) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3828,Z177,Z177⟩,⟨Z1032,(R Z5148 u78 78),Z1032,Z1032⟩,⟨Z1862,(R Z6844 u28 28),Z1862,Z1862⟩,⟨(R Z2677 u120 120),Z7508,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z309,(R Z4229 u106 106),Z309,Z309⟩,⟨(R u23 Z1152 23),(R (R Z5358 u27 27) u91 91),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2032,(R Z7007 u30 30),Z2032,Z2032⟩,⟨Z2942,Z7682,Z2942,Z2942⟩⟩,⟨⟨Z478,(R (R Z4739 u27 27) u91 91),Z478,Z478⟩,⟨Z1338,(R (R Z5691 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u107 Z2229 107),(R (R Z7248 u28 28) u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5014,Z883,Z883⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6574 u30 30),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R Z5173 u78 78),Z1076,Z1076⟩,⟨Z1886,(R (R Z6918 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u56 Z2736 56),Z7576,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4448 u106 106),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1172 23),(R (R Z5446 u27 27) u91 91),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u56 Z2057 56),(R (R Z7065 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7739 u28 28) u30 30),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u43 Z521 43),Z4773,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1354,Z5754,Z1354,Z1354⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7301 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3326⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨Z934,(R Z5071 u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6745,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),Z7427,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z251,Z4032,Z251,Z251⟩,⟨Z1108,Z5240,Z1108,Z1108⟩,⟨Z1959,(R Z6936 u28 28),Z1959,Z1959⟩,⟨(R Z2782 u120 120),Z7619,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z383,(R (R Z4488 u27 27) u91 91),Z383,Z383⟩,⟨(R u56 Z1220 56),Z5610,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2080,(R Z7137 u30 30),Z2080,Z2080⟩,⟨(R u45 Z3115 45),(R Z7770 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z594,(R (R Z4844 u27 27) u91 91),Z594,Z594⟩,⟨Z1477,Z5982,Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R (R Z7321 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3397⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,⟨Z1005,(R Z5125 u78 78),Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z6786,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z7456 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,(R (R (R Z4142 u27 27) u78 78) u91 91),Z276,Z276⟩,⟨Z1134,Z5270,Z1134,Z1134⟩,⟨Z1986,Z6979,Z1986,Z1986⟩,⟨(R u56 Z2847 56),(R Z7652 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4548,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,(R (R Z5663 u27 27) u91 91),Z1286,Z1286⟩,⟨Z2175,(R (R Z7186 u16 16) u80 80),Z2175,Z2175⟩,⟨(R (R Z3182 u30 30) u64 64),Z7810,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4911 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1514,Z6186,Z1514,Z1514⟩,⟨(R u45 Z2336 45),(R (R Z7340 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4991 u27 27) u91 91),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1572,Z6382,Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z181,Z3832,Z181,Z181⟩,⟨Z1036,(R Z5152 u78 78),Z1036,Z1036⟩,⟨Z1867,(R Z6851 u30 30),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z7523 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z317 23),Z4280,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1156 23),Z5373,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2044 u111 111),Z7047,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u60 Z2950 60),(R Z7689 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z484,(R Z4752 u78 78),Z484,Z484⟩,⟨Z1342,Z5708,Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R Z7255 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5034,Z907,Z907⟩,⟨Z1652,(R Z6590 u30 30),Z1652,Z1652⟩,⟨(R u113 Z2519 113),(R Z7401 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),(R (R Z5196 u27 27) u91 91),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1890,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1890,Z1890⟩,⟨(R u56 Z2749 56),(R Z7589 u28 28),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z354,(R (R Z4469 u27 27) u91 91),Z354,Z354⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5452 u27 27) u91 91),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2061 56),(R Z7073 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7750 u28 28),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4789,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1358,Z5761,Z1358,Z1358⟩,⟨(R u107 Z2275 107),(R (R Z7305 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z5079 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1742,(R (R Z6766 u16 16) u80 80),Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z7432,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,Z4072,Z258,Z258⟩,⟨(R Z1121 u30 30),(R (R Z5248 u27 27) u91 91),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1967,Z6942,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z7630,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z391,(R (R (R Z4492 u27 27) u91 91) u106 106),Z391,Z391⟩,⟨Z1241,Z5623,Z1241,Z1241⟩,⟨Z2088,(R Z7143 u30 30),Z2088,Z2088⟩,⟨(R u109 Z3137 109),(R Z7774 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z611,Z4857,Z611,Z611⟩,⟨(R Z1490 u30 30),(R (R Z6038 u16 16) u80 80),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2324 109),(R (R Z7325 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3418⟩⟩,⟨⟨⟨Z160,Z3761,Z160,Z160⟩,⟨Z1018,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R Z6796 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z7461,Z2628,Z2628⟩⟩,⟨⟨Z286,(R Z4156 u78 78),Z286,Z286⟩,⟨Z1138,(R Z5279 u106 106),Z1138,Z1138⟩,⟨Z1990,(R (R Z6992 u28 28) u30 30),Z1990,Z1990⟩,⟨(R u56 Z2856 56),(R Z7656 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1304 u91 91),(R (R Z5667 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2210 43),Z7200,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z3188 128),Z7835,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4919 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R (R Z6242 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u109 Z2357 109),(R (R Z7345 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4927,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1552,(R (R Z6266 u16 16) u80 80),Z1552,Z1552⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z166,Z3773,Z166,Z166⟩,⟨Z1024,(R Z5138 u78 78),Z1024,Z1024⟩,⟨Z1849,(R Z6809 u30 30),Z1849,Z1849⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7484,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z296,(R Z4170 u78 78),Z296,Z296⟩,⟨Z1144,(R Z5346 u106 106),Z1144,Z1144⟩,⟨Z1995,(R Z6999 u28 28),Z1995,Z1995⟩,⟨(R (R u56 Z2865 56) u64 64),Z7670,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z469,Z4604,Z469,Z469⟩,⟨Z1316,(R (R Z5675 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u43 Z2217 43),Z7227,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4996 u27 27) u91 91) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,Z6470,Z1601,Z1601⟩,⟨(R u113 Z2508 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1041,(R Z5160 u78 78),Z1041,Z1041⟩,⟨Z1876,Z6887,Z1876,Z1876⟩,⟨(R u113 Z2718 113),(R Z7532 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,(R (R Z4421 u27 27) u91 91),Z331,Z331⟩,⟨(R u23 Z1162 23),Z5388,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2050,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2050,Z2050⟩,⟨(R u60 Z2962 60),(R Z7703 u30 30),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4758 u78 78),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1347,Z5723,Z1347,Z1347⟩,⟨(R u43 Z2243 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R (R (R Z5061 u27 27) u78 78) u91 91),Z924,Z924⟩,⟨(R u128 Z1660 128),(R (R Z6715 u16 16) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2527 49),(R Z7414 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3978 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z5209,Z1096,Z1096⟩,⟨(R u109 Z1930 109),(R (R Z6927 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2769,(R Z7597 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z365,(R (R Z4474 u27 27) u91 91),Z365,Z365⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R (R Z5592 u27 27) u91 91) u106 106),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2066 56),(R Z7086 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7757 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z565,Z4836,Z565,Z565⟩,⟨Z1456,(R Z5774 u106 106),Z1456,Z1456⟩,⟨(R u45 Z2301 45),(R (R Z7312 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,(R Z5094 u78 78),Z992,Z992⟩,⟨Z1770,(R (R Z6773 u16 16) u80 80),Z1770,Z1770⟩,⟨Z2574,(R Z7446 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z267,Z4084,Z267,Z267⟩,⟨Z1126,(R (R Z5253 u27 27) u91 91),Z1126,Z1126⟩,⟨Z1976,Z6959,Z1976,Z1976⟩,⟨(R u127 Z2827 127),(R (R Z7643 u28 28) u30 30),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4505 u27 27) u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5653 u27 27) u91 91),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2101 u120 120),(R (R Z7173 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7783 u30 30),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4866,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,Z6085,Z1500,Z1500⟩,⟨Z2329,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2329,Z2329⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4953,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1560,(R (R Z6282 u16 16) u80 80),Z1560,Z1560⟩,⟨(R Z2457 u16 16),(R (R (R Z7359 u16 16) u28 28) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z174,Z3823,Z174,Z174⟩,⟨Z1029,(R (R Z5142 u78 78) u106 106),Z1029,Z1029⟩,⟨Z1858,Z6826,Z1858,Z1858⟩,⟨Z2670,(R Z7502 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z300,(R (R Z4205 u27 27) u91 91),Z300,Z300⟩,⟨(R u23 Z1149 23),(R (R Z5354 u27 27) u91 91),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2020,(R Z7004 u30 30),Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7678,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z474,(R Z4676 u106 106),Z474,Z474⟩,⟨Z1335,(R (R Z5685 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u43 Z2224 43),Z7236,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5010,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1619 u87 87) u91 91),Z6518,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u113 Z2512 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3863,Z192,Z192⟩,⟨(R u23 Z1046 23),(R Z5167 u78 78),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1880,(R Z6908 u30 30),Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R Z7568 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4426,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1166 23),(R (R Z5443 u27 27) u91 91),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2054,(R (R Z7062 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2990,(R (R Z7736 u28 28) u30 30),Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4763 u78 78),Z512,Z512⟩,⟨Z1351,Z5736,Z1351,Z1351⟩,⟨(R u43 Z2247 43),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,(R Z5066 u78 78),Z931,Z931⟩,⟨(R u128 Z1669 128),(R (R Z6732 u16 16) u80 80),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2531 49),Z7423,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,(R (R Z4004 u27 27) u91 91),Z244,Z244⟩,⟨Z1102,Z5237,Z1102,Z1102⟩,⟨Z1950,Z6932,Z1950,Z1950⟩,⟨Z2779,(R Z7602 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4479 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1216 56),Z5606,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2076,(R Z7109 u30 30),Z2076,Z2076⟩,⟨Z3105,(R Z7764 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4841 u27 27) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5794,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z7317 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3392⟩⟩,⟨⟨⟨Z146,Z3733,Z146,Z146⟩,⟨Z999,(R Z5117 u78 78),Z999,Z999⟩,⟨(R Z1781 u106 106),(R Z6783 u28 28),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2604 113),(R Z7451 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z271,(R Z4122 u78 78),Z271,Z271⟩,⟨Z1131,Z5266,Z1131,Z1131⟩,⟨Z1983,(R Z6972 u28 28),Z1983,Z1983⟩,⟨(R u56 Z2843 56),(R Z7648 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4534,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1275 u27 27),(R (R (R Z5657 u27 27) u91 91) u106 106),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7789 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4904 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1509,(R Z6134 u30 30),Z1509,Z1509⟩,⟨(R u45 Z2333 45),(R (R Z7337 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z764,(R (R Z4979 u27 27) u91 91),Z764,Z764⟩,⟨(R Z1569 u78 78),Z6334,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u128 Z2475 128),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z178,Z3829,Z178,Z178⟩,⟨Z1033,(R Z5149 u78 78),Z1033,Z1033⟩,⟨Z1863,(R Z6846 u28 28),Z1863,Z1863⟩,⟨(R (R Z2679 u120 120) u124 124),Z7510,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4231 u106 106),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1153 23),(R (R Z5361 u27 27) u91 91),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2035,Z7031,Z2035,Z2035⟩,⟨Z2946,Z7683,Z2946,Z2946⟩⟩,⟨⟨Z480,Z4741,Z480,Z480⟩,⟨Z1339,(R (R (R Z5693 u27 27) u91 91) u106 106),Z1339,Z1339⟩,⟨(R u107 Z2230 107),(R Z7250 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,(R Z5015 u106 106),Z894,Z894⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6578 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R Z5176 u78 78),Z1077,Z1077⟩,⟨Z1887,(R (R Z6919 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u56 Z2737 56),(R Z7578 u28 28),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z351 u87 87),Z4452,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1201,(R (R Z5447 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2058,(R (R Z7066 u16 16) u80 80),Z2058,Z2058⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7743 u28 28),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4774,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1355,(R Z5755 u106 106),Z1355,Z1355⟩,⟨(R u43 Z2251 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u27 27),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6754 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),Z7429,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,(R Z4052 u78 78),Z255,Z255⟩,⟨Z1111,(R Z5241 u106 106),Z1111,Z1111⟩,⟨Z1962,(R Z6937 u30 30),Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z7620,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z385,(R (R (R Z4489 u27 27) u91 91) u106 106),Z385,Z385⟩,⟨(R u56 Z1221 56),(R Z5611 u106 106),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2082,(R Z7138 u30 30),Z2082,Z2082⟩,⟨(R u45 Z3124 45),(R Z7771 u30 30),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z599,(R (R Z4847 u27 27) u91 91),Z599,Z599⟩,⟨(R Z1487 u30 30),(R Z5990 u28 28),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2317 109),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3399⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,⟨Z1008,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z6788,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R Z7457 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,(R (R (R Z4144 u27 27) u78 78) u91 91),Z277,Z277⟩,⟨Z1135,(R Z5271 u106 106),Z1135,Z1135⟩,⟨Z1987,(R Z6982 u28 28),Z1987,Z1987⟩,⟨(R u56 Z2850 56),(R Z7653 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4553,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5664 u27 27) u91 91),Z1287,Z1287⟩,⟨Z2176,Z7190,Z2176,Z2176⟩,⟨(R (R Z3184 u30 30) u64 64),Z7819,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4913 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1515,(R Z6198 u30 30),Z1515,Z1515⟩,⟨(R u45 Z2337 45),(R (R Z7341 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4992 u27 27) u91 91),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u23 Z1574 23),Z6450,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2499 49),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z182,Z3847,Z182,Z182⟩,⟨Z1037,(R Z5155 u78 78),Z1037,Z1037⟩,⟨Z1869,(R Z6853 u30 30),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R Z7526 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z318,Z4296,Z318,Z318⟩,⟨(R u23 Z1158 23),(R Z5376 u106 106),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2046 u111 111),(R (R Z7053 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 Z2957 60),(R Z7690 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z488,(R Z4753 u78 78),Z488,Z488⟩,⟨Z1343,Z5709,Z1343,Z1343⟩,⟨(R u107 Z2238 107),(R Z7263 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R Z5042 u106 106),Z908,Z908⟩,⟨Z1653,(R Z6594 u30 30),Z1653,Z1653⟩,⟨(R u113 Z2521 113),(R Z7402 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),Z5198,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1892 45),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2750 56),(R Z7590 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z356,(R (R Z4470 u27 27) u91 91),Z356,Z356⟩,⟨(R u23 Z1206 23),(R (R Z5587 u27 27) u91 91),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2062,Z7074,Z2062,Z2062⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7752 u28 28),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4794,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1359,Z5763,Z1359,Z1359⟩,⟨(R u107 Z2277 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),(R (R Z5082 u78 78) u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,(R (R Z6767 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z7434 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,(R (R Z4073 u27 27) u91 91),Z261,Z261⟩,⟨Z1122,(R (R Z5249 u27 27) u91 91),Z1122,Z1122⟩,⟨Z1969,Z6943,Z1969,Z1969⟩,⟨Z2787,(R Z7633 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z392,(R (R Z4493 u27 27) u91 91),Z392,Z392⟩,⟨Z1244,Z5630,Z1244,Z1244⟩,⟨Z2090,Z7155,Z2090,Z2090⟩,⟨(R u109 Z3139 109),(R Z7776 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z612 u80 80),Z4859,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1493,Z6042,Z1493,Z1493⟩,⟨(R u109 Z2325 109),(R (R Z7326 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨Z1019,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R Z6797 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7468,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z289,(R Z4160 u78 78),Z289,Z289⟩,⟨Z1140,(R Z5301 u106 106),Z1140,Z1140⟩,⟨Z1991,(R Z6994 u28 28),Z1991,Z1991⟩,⟨(R u56 Z2859 56),(R Z7657 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z455,Z4562,Z455,Z455⟩,⟨Z1305,(R (R Z5670 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u43 Z2212 43),(R Z7205 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z3195 128),Z7837,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4922,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1546,(R (R Z6246 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u109 Z2358 109),(R (R Z7349 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z696 u30 30),Z4935,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1554,(R (R Z6270 u16 16) u80 80),Z1554,Z1554⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z167,Z3774,Z167,Z167⟩,⟨Z1026,(R Z5139 u78 78),Z1026,Z1026⟩,⟨Z1850,(R Z6819 u28 28),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R Z7491 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4172 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1145,Z5347,Z1145,Z1145⟩,⟨Z2006,(R Z7001 u30 30),Z2006,Z2006⟩,⟨(R (R u56 Z2866 56) u64 64),Z7673,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z470,Z4632,Z470,Z470⟩,⟨Z1317,(R (R Z5678 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u43 Z2218 43),(R Z7228 u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4997 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1602 127),Z6474,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2509 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1042,(R Z5163 u78 78),Z1042,Z1042⟩,⟨Z1877,(R Z6892 u30 30),Z1877,Z1877⟩,⟨(R u113 Z2719 113),(R Z7533 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,(R (R Z4423 u27 27) u91 91),Z333,Z333⟩,⟨(R u23 Z1163 23),Z5410,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2051,(R (R (R Z7059 u16 16) u30 30) u80 80),Z2051,Z2051⟩,⟨Z2965,Z7707,Z2965,Z2965⟩⟩,⟨⟨(R Z509 u106 106),(R Z4759 u78 78),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1348,Z5730,Z1348,Z1348⟩,⟨(R u43 Z2244 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z5063 u78 78),Z926,Z926⟩,⟨Z1662,(R Z6721 u28 28),Z1662,Z1662⟩,⟨(R u49 Z2528 49),Z7417,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3980 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,(R (R Z5210 u27 27) u91 91),Z1098,Z1098⟩,⟨(R u109 Z1931 109),(R (R Z6928 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,(R Z7599 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z369,(R (R Z4475 u27 27) u91 91),Z369,Z369⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z5593 u27 27) u91 91),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2067,(R Z7097 u28 28),Z2067,Z2067⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7759 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4838 u27 27) u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5777 u106 106),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2309 45),(R (R Z7314 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,(R (R Z5096 u78 78) u106 106),Z993,Z993⟩,⟨(R Z1778 u106 106),(R (R Z6774 u16 16) u80 80),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2579 49),(R Z7447 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z268,(R Z4100 u106 106),Z268,Z268⟩,⟨Z1127,(R (R Z5256 u27 27) u91 91),Z1127,Z1127⟩,⟨Z1979,(R Z6961 u28 28),Z1979,Z1979⟩,⟨(R u127 Z2830 127),(R Z7644 u28 28),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z402,(R (R Z4508 u27 27) u91 91),Z402,Z402⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5654 u27 27) u91 91),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7175 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3150 109),(R Z7784 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z617 u80 80),Z4868,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1503,Z6094,Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z4954 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1563,(R (R Z6286 u16 16) u80 80),Z1563,Z1563⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7360 u16 16) u28 28) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3826,Z175,Z175⟩,⟨Z1030,(R Z5143 u78 78),Z1030,Z1030⟩,⟨Z1859,(R (R Z6839 u28 28) u30 30),Z1859,Z1859⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7503 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4206 u27 27) u91 91),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1150 23),(R (R Z5356 u27 27) u91 91),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2021,(R Z7005 u30 30),Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7679,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,(R Z4688 u106 106),Z475,Z475⟩,⟨Z1336,(R (R (R Z5687 u27 27) u91 91) u106 106),Z1336,Z1336⟩,⟨(R u107 Z2226 107),(R Z7238 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5012,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R (R Z6534 u28 28) u30 30),Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3864,Z193,Z193⟩,⟨(R u23 Z1056 23),(R Z5170 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1884,Z6913,Z1884,Z1884⟩,⟨Z2731,(R Z7569 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z348,Z4429,Z348,Z348⟩,⟨(R u23 Z1167 23),(R (R Z5444 u27 27) u91 91),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2055 56),(R (R Z7063 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7737 u28 28) u30 30),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4766 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1352,(R Z5738 u106 106),Z1352,Z1352⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7299 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R (R Z5067 u78 78) u106 106),Z932,Z932⟩,⟨(R Z1672 u80 80),Z6733,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7424 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,⟨Z1105,Z5238,Z1105,Z1105⟩,⟨Z1955,Z6933,Z1955,Z1955⟩,⟨Z2780,(R Z7603 u30 30),Z2780,Z2780⟩⟩,⟨⟨Z380,(R (R Z4480 u27 27) u91 91),Z380,Z380⟩,⟨(R u56 Z1217 56),Z5608,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2077,Z7114,Z2077,Z2077⟩,⟨(R u45 Z3111 45),(R Z7766 u28 28),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4842 u27 27) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1465 u124 124),Z5800,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z7318 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3394⟩⟩,⟨⟨⟨Z147,Z3735,Z147,Z147⟩,⟨Z1001,(R (R Z5121 u78 78) u106 106),Z1001,Z1001⟩,⟨(R Z1782 u106 106),(R Z6784 u30 30),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2605 113),(R Z7454 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z272,(R Z4137 u78 78),Z272,Z272⟩,⟨Z1132,Z5268,Z1132,Z1132⟩,⟨Z1984,(R Z6973 u30 30),Z1984,Z1984⟩,⟨(R u56 Z2844 56),(R Z7649 u28 28),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨(R Z1278 u27 27),(R (R Z5658 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7183 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7791 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1510,Z6162,Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R (R Z7338 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z4981,Z767,Z767⟩,⟨(R Z1570 u78 78),(R Z6362 u28 28),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7365 u16 16) u30 30) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1034,(R Z5150 u78 78),Z1034,Z1034⟩,⟨Z1864,(R Z6849 u30 30),Z1864,Z1864⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7512 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z314 23),Z4236,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1154 23),Z5363,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2038,Z7032,Z2038,Z2038⟩,⟨(R u60 Z2947 60),Z7685,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z481,Z4744,Z481,Z481⟩,⟨Z1340,(R (R (R Z5696 u27 27) u91 91) u106 106),Z1340,Z1340⟩,⟨(R u107 Z2232 107),(R Z7251 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z5019,Z905,Z905⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6582 u30 30),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1078,(R (R Z5178 u78 78) u106 106),Z1078,Z1078⟩,⟨Z1888,(R (R Z6920 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u56 Z2745 56),Z7584,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4462,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1202 23),(R (R (R Z5448 u27 27) u91 91) u106 106),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u56 Z2059 56),Z7068,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7744 u28 28),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4782,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1356,Z5756,Z1356,Z1356⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7303 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z972,(R Z5077 u78 78),Z972,Z972⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6764 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),Z7430,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z4060,Z256,Z256⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨Z1964,Z6939,Z1964,Z1964⟩,⟨(R Z2784 u120 120),Z7623,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z386,(R (R (R Z4490 u27 27) u91 91) u106 106),Z386,Z386⟩,⟨Z1238,Z5612,Z1238,Z1238⟩,⟨Z2084,(R Z7139 u30 30),Z2084,Z2084⟩,⟨(R u45 Z3125 45),(R Z7772 u30 30),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z605,Z4849,Z605,Z605⟩,⟨(R Z1488 u30 30),(R Z5994 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2322 109),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3412⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z1016,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1016,Z1016⟩,⟨(R u107 Z1818 107),Z6790,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z7458 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,(R Z4148 u78 78),Z283,Z283⟩,⟨Z1136,Z5272,Z1136,Z1136⟩,⟨Z1988,(R Z6983 u30 30),Z1988,Z1988⟩,⟨(R u56 Z2852 56),(R Z7654 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4554,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1301 u91 91),(R (R Z5665 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2177,(R Z7192 u28 28),Z2177,Z2177⟩,⟨(R u128 Z3185 128),Z7833,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4914 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1516,Z6218,Z1516,Z1516⟩,⟨(R u45 Z2338 45),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z4993 u27 27) u91 91),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1575,(R Z6454 u28 28),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(R (R Z7371 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z183,Z3848,Z183,Z183⟩,⟨Z1038,(R Z5157 u78 78),Z1038,Z1038⟩,⟨Z1870,Z6869,Z1870,Z1870⟩,⟨(R u113 Z2712 113),(R Z7527 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4306,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1159 23),Z5377,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2047 u111 111),(R (R Z7054 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 Z2958 60),(R Z7693 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z499,(R Z4755 u78 78),Z499,Z499⟩,⟨Z1344,Z5712,Z1344,Z1344⟩,⟨(R u107 Z2239 107),Z7267,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,(R Z5045 u106 106),Z920,Z920⟩,⟨(R u128 Z1655 128),Z6638,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2523 49),Z7406,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,Z5200,Z1093,Z1093⟩,⟨(R u109 Z1918 109),(R (R Z6924 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,(R Z7592 u28 28),Z2754,Z2754⟩⟩,⟨⟨Z357,(R (R Z4471 u27 27) u91 91),Z357,Z357⟩,⟨(R u23 Z1207 23),(R (R Z5588 u27 27) u91 91),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u56 Z2063 56),Z7075,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7754 u28 28),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4801 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1450,Z5766,Z1450,Z1450⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7308 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z5086 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1755,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7435 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,(R (R Z4075 u27 27) u91 91),Z262,Z262⟩,⟨Z1123,(R (R Z5250 u27 27) u91 91),Z1123,Z1123⟩,⟨Z1970,(R Z6949 u28 28),Z1970,Z1970⟩,⟨(R u56 Z2790 56),Z7635,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z395,(R (R Z4494 u27 27) u91 91),Z395,Z395⟩,⟨(R Z1248 u87 87),Z5636,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2093,Z7159,Z2093,Z2093⟩,⟨(R u109 Z3141 109),(R Z7777 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z613 u80 80),Z4860,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,Z6058,Z1494,Z1494⟩,⟨(R u109 Z2326 109),(R (R Z7327 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨Z1020,(R (R (R (R Z5132 u27 27) u78 78) u91 91) u106 106),Z1020,Z1020⟩,⟨(R u107 Z1830 107),Z6801,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7471,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z292,(R Z4162 u78 78),Z292,Z292⟩,⟨Z1141,(R (R Z5315 u27 27) u91 91),Z1141,Z1141⟩,⟨Z1992,(R Z6995 u28 28),Z1992,Z1992⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7658 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4568 u106 106),Z459,Z459⟩,⟨(R Z1306 u91 91),(R (R Z5672 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2213 43),(R Z7217 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z3196 128),Z7843,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4924,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1547,(R (R Z6250 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u109 Z2363 109),(R (R Z7351 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4940 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1556,(R (R Z6274 u16 16) u80 80),Z1556,Z1556⟩,⟨Z2435,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z172,Z3813,Z172,Z172⟩,⟨Z1027,(R Z5140 u78 78),Z1027,Z1027⟩,⟨Z1853,(R Z6820 u30 30),Z1853,Z1853⟩,⟨(R u60 Z2648 60),(R Z7492 u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4184 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1146,(R (R Z5352 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2017,(R Z7002 u30 30),Z2017,Z2017⟩,⟨(R u49 Z2902 49),Z7674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,Z4644,Z471,Z471⟩,⟨Z1327,(R (R (R Z5681 u27 27) u91 91) u106 106),Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R Z7229 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3201⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5000 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1608 127),Z6486,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2510 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨(R u23 Z1044 23),(R Z5165 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1878,Z6898,Z1878,Z1878⟩,⟨(R u113 Z2720 113),(R Z7537 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R (R Z4424 u27 27) u91 91),Z335,Z335⟩,⟨(R u23 Z1164 23),Z5435,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u56 Z2052 56),(R (R Z7060 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2971,(R (R Z7733 u28 28) u30 30),Z2971,Z2971⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4760 u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1349,(R Z5732 u106 106),Z1349,Z1349⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7296 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,(R Z5064 u78 78),Z927,Z927⟩,⟨(R u128 Z1664 128),(R Z6722 u30 30),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2529 49),Z7419,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4001 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R (R Z5235 u27 27) u91 91),Z1099,Z1099⟩,⟨Z1939,(R (R Z6929 u16 16) u80 80),Z1939,Z1939⟩,⟨Z2777,(R Z7600 u30 30),Z2777,Z2777⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4476 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1214 56),(R (R Z5596 u27 27) u91 91),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2068 56),(R Z7098 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7761 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4839 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5781,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2310 45),(R (R Z7315 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨Z995,(R (R (R Z5115 u27 27) u78 78) u91 91),Z995,Z995⟩,⟨(R Z1779 u106 106),Z6779,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2602 113),(R Z7448 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z269,Z4104,Z269,Z269⟩,⟨Z1128,Z5258,Z1128,Z1128⟩,⟨Z1981,(R Z6962 u30 30),Z1981,Z1981⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7646 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4516,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1253 u120 120),(R (R Z5655 u27 27) u91 91),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7177 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7787 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z618,Z4871,Z618,Z618⟩,⟨Z1506,(R (R Z6106 u16 16) u80 80),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R (R Z7335 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z4955,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1566 u78 78),Z6302,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7362 u16 16) u30 30) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3827,Z176,Z176⟩,⟨Z1031,(R Z5146 u78 78),Z1031,Z1031⟩,⟨Z1861,(R Z6843 u28 28),Z1861,Z1861⟩,⟨(R (R Z2676 u120 120) u124 124),Z7507,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4208 u27 27) u91 91),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1151 23),(R (R (R Z5357 u27 27) u91 91) u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2025,(R Z7006 u30 30),Z2025,Z2025⟩,⟨(R u113 Z2937 113),Z7680,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z477,Z4704,Z477,Z477⟩,⟨Z1337,(R (R Z5688 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u107 Z2228 107),(R Z7239 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5013,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6554 u28 28),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1067,(R (R Z5172 u78 78) u106 106),Z1067,Z1067⟩,⟨Z1885,(R (R Z6917 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2734,Z7574,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z4431,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1168 23),(R (R Z5445 u27 27) u91 91),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2056,(R (R Z7064 u16 16) u80 80),Z2056,Z2056⟩,⟨(R Z2994 u124 124),(R (R Z7738 u28 28) u30 30),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4772 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1353,Z5753,Z1353,Z1353⟩,⟨(R u43 Z2249 43),(R (R Z7300 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3325⟩⟩,⟨⟨⟨Z87,Z3671,Z87,Z87⟩,⟨Z933,(R Z5068 u78 78),Z933,Z933⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6739 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7425 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z249,Z4012,Z249,Z249⟩,⟨Z1107,Z5239,Z1107,Z1107⟩,⟨Z1956,Z6934,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z7618,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z382,(R (R Z4484 u27 27) u91 91),Z382,Z382⟩,⟨(R u56 Z1219 56),Z5609,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2079,(R Z7119 u30 30),Z2079,Z2079⟩,⟨(R u45 Z3113 45),(R Z7769 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z593,(R (R (R Z4843 u27 27) u91 91) u106 106),Z593,Z593⟩,⟨Z1466,(R Z5855 u106 106),Z1466,Z1466⟩,⟨(R u109 Z2315 109),(R (R Z7320 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩⟩,⟨⟨⟨Z149,Z3739,Z149,Z149⟩,⟨Z1002,(R Z5122 u78 78),Z1002,Z1002⟩,⟨Z1784,Z6785,Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z7455 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z273,(R (R (R Z4141 u27 27) u78 78) u91 91),Z273,Z273⟩,⟨Z1133,Z5269,Z1133,Z1133⟩,⟨Z1985,Z6978,Z1985,Z1985⟩,⟨(R u56 Z2846 56),(R Z7650 u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4546,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R (R Z5661 u27 27) u91 91),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7184 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7792 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4910 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1513,(R (R Z6170 u16 16) u80 80),Z1513,Z1513⟩,⟨(R u45 Z2335 45),(R (R Z7339 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4989,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1571 u78 78),(R Z6366 u30 30),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2491 49),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3831,Z180,Z180⟩,⟨Z1035,(R (R Z5151 u78 78) u106 106),Z1035,Z1035⟩,⟨Z1866,(R Z6850 u30 30),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z7522 u28 28) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z315,Z4274,Z315,Z315⟩,⟨(R u23 Z1155 23),Z5368,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2043 u111 111),(R Z7044 u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u60 Z2949 60),(R (R Z7688 u28 28) u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z483,(R Z4751 u78 78),Z483,Z483⟩,⟨Z1341,(R (R Z5700 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z7253 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,(R Z5023 u106 106),Z906,Z906⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6586 u30 30),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7399,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),(R Z5185 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1889,(R (R Z6921 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u56 Z2748 56),(R (R Z7588 u28 28) u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z353,Z4464,Z353,Z353⟩,⟨(R u23 Z1203 23),(R (R Z5449 u27 27) u91 91),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2060,(R Z7072 u28 28),Z2060,Z2060⟩,⟨Z2999,(R Z7746 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4787 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1357,Z5759,Z1357,Z1357⟩,⟨(R u107 Z2273 107),(R (R Z7304 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z5078 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1731,(R (R Z6765 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z7431,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z257,Z4064,Z257,Z257⟩,⟨(R Z1119 u30 30),(R (R Z5247 u27 27) u91 91),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1965,Z6940,Z1965,Z1965⟩,⟨Z2785,Z7628,Z2785,Z2785⟩⟩,⟨⟨Z389,(R (R (R Z4491 u27 27) u91 91) u106 106),Z389,Z389⟩,⟨Z1239,Z5615,Z1239,Z1239⟩,⟨Z2086,(R Z7140 u30 30),Z2086,Z2086⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7773 u30 30),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z607,Z4854,Z607,Z607⟩,⟨(R Z1489 u30 30),Z6034,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),(R (R Z7324 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3417⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,⟨Z1017,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1017,Z1017⟩,⟨(R u107 Z1819 107),Z6794,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R Z7459 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z285,(R Z4152 u78 78),Z285,Z285⟩,⟨Z1137,Z5275,Z1137,Z1137⟩,⟨Z1989,Z6988,Z1989,Z1989⟩,⟨(R u56 Z2853 56),(R Z7655 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1302 u91 91),(R (R (R Z5666 u27 27) u91 91) u106 106),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2178,(R Z7193 u30 30),Z2178,Z2178⟩,⟨(R u128 Z3186 128),Z7834,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4916 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1517,(R (R Z6234 u16 16) u80 80),Z1517,Z1517⟩,⟨(R u45 Z2339 45),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z776 u111 111),(R (R Z4994 u27 27) u91 91),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u23 Z1580 23),(R Z6458 u30 30),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2506 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3854,Z184,Z184⟩,⟨Z1039,(R Z5158 u78 78),Z1039,Z1039⟩,⟨Z1874,(R (R Z6885 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u113 Z2713 113),(R Z7529 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z4340,Z328,Z328⟩,⟨(R u23 Z1160 23),Z5382,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2048 u111 111),(R (R Z7055 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 Z2959 60),(R Z7695 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1345,Z5718,Z1345,Z1345⟩,⟨(R u107 Z2240 107),Z7280,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,(R Z5057 u78 78),Z921,Z921⟩,⟨Z1656,Z6678,Z1656,Z1656⟩,⟨(R u49 Z2525 49),Z7411,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),(R Z5202 u106 106),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z6925 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2759,(R Z7593 u28 28),Z2759,Z2759⟩⟩,⟨⟨Z359,(R (R Z4472 u27 27) u91 91),Z359,Z359⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z5589 u27 27) u91 91),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2064,Z7076,Z2064,Z2064⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7755 u28 28),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4826 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1451,Z5769,Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R (R Z5090 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z1756,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z7444 u28 28) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z4080,Z263,Z263⟩,⟨Z1124,(R (R Z5251 u27 27) u91 91),Z1124,Z1124⟩,⟨Z1973,(R Z6950 u30 30),Z1973,Z1973⟩,⟨(R u56 Z2793 56),Z7639,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z398,(R (R Z4495 u27 27) u91 91),Z398,Z398⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5638 u106 106),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2099 u120 120),Z7164,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7779 u30 30),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4861,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1497,(R Z6062 u28 28),Z1497,Z1497⟩,⟨(R u109 Z2327 109),(R (R Z7328 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3434⟩⟩,⟨⟨⟨Z163,Z3764,Z163,Z163⟩,⟨Z1021,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1021,Z1021⟩,⟨Z1833,Z6802,Z1833,Z1833⟩,⟨(R u56 Z2640 56),Z7475,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4166 u78 78) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1142,(R (R Z5340 u27 27) u91 91),Z1142,Z1142⟩,⟨Z1993,(R Z6996 u28 28),Z1993,Z1993⟩,⟨(R (R u56 Z2862 56) u64 64),Z7665,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z460,Z4570,Z460,Z460⟩,⟨Z1307,(R (R Z5673 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2214 43),(R Z7218 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4925 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1549,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1549,Z1549⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29166 ok29166)
