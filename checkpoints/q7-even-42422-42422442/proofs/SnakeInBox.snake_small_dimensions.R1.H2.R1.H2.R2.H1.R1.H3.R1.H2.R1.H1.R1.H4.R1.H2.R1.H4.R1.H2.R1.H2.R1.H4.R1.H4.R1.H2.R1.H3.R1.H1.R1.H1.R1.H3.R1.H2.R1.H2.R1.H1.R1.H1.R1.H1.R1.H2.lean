import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964249595932) (lf 57349) (lf 57349)) (node (lf 131954281685160) (lf 8265006128515753967656) (lf 131954281685160) (lf 131954281685160)) (node (lf 761883) (lf 1071960074803331084) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 15839232108) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5033517067) (lf 13825064988) (lf 5033517067) (lf 5033517067)) (node (lf 175926222979120) (lf 9298239982621621616704) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925351) (lf 12751896596) (lf 1925351) (lf 1925351)) (lf 14093884496544902529118)) (node (node (lf 253979) (lf 123158724870216) (lf 253979) (lf 253979)) (node (lf 1044949476249747592) (lf 950350791846445092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835670185) (lf 8707628904894762926116) (lf 136904835670185) (lf 136904835670185)) (lf 3440961)) (node (node (lf 26940786647049) (lf 1080977167783411740) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434569) (lf 15839420524) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 1071960076816597034) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3506545))) (node (node (node (lf 1597587) (lf 1134999476013858856) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 1135006070465789996) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663131) (lf 855777397218557966) (lf 1663131) (lf 1663131)) (lf 2089207)) (node (node (lf 81000834017453136196747268) (lf 131951999451166) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1614019) (lf 8855446074954330406990) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 11141382182) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 105014166282383) (lf 138552290541646) (lf 105014166282383) (lf 105014166282383)) (node (lf 59928551710733) (lf 14161330214) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 1044925280483213348) (lf 16846282987) (lf 16846282987)) (lf 3375437)) (node (node (lf 128104984289445) (lf 7527028273677414498334) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353737) (lf 6272559594774731063308) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 104465416257584) (lf 132507192107185) (lf 132507192107185)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 918844280247222307) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319574676) (lf 1144037459110920236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980386013) (lf 6567779561946705330196) (lf 16980386013) (lf 16980386013)) (lf 8523849851)) (node (node (lf 113260302033034) (lf 12885426220) (lf 113260302033034) (lf 113260302033034)) (node (lf 8412670172895966150788) (lf 122608298328076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 936846589766008882) (lf 7047274535) (lf 7047274535)) (lf 3473693)) (node (node (lf 1400995) (lf 139654889193596) (lf 1400995) (lf 1400995)) (node (lf 130306155323533) (lf 127558314950712) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 129753378816036) (lf 139104396091627) (lf 139104396091627)) (lf 3490133)) (node (node (lf 26941055131661) (lf 8855247890182446678046) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 6567779557548658819084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 130853695766576) (lf 16577880243) (lf 16577880243)) (lf 12885426211))) (node (node (node (lf 1122313) (lf 1117015865977405536) (lf 1122313) (lf 1122313)) (node (lf 172631513251882) (lf 9372062981116543303732) (lf 172631513251882) (lf 172631513251882)) (node (lf 1585320401457348688) (lf 8707655917696434176020) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139105067245805)) (node (node (lf 14295408787) (lf 131953475846196) (lf 14295408787) (lf 14295408787)) (node (lf 99135754527523827993837576) (lf 950349691261059092) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 1556640) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569)) (node (node (lf 10847144904496058220550) (lf 123151745122332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644899552838074382) (lf 1044951125180874820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735147) (lf 9002803834970951778346) (lf 8523735147) (lf 8523735147)) (lf 3309923)) (node (node (lf 7449436199) (lf 9298077834343338311710) (lf 7449436199) (lf 7449436199)) (node (lf 581655) (lf 8560054939110678544396) (lf 581655) (lf 581655)) (node (lf 139104933028083) (lf 1540152) (lf 139104933028083) (lf 139104933028083)) (lf 16107462768)))) (node (node (node (node (lf 1106053) (lf 116559171977244) (lf 1106053) (lf 1106053)) (node (lf 131954281685160) (lf 9371873823335123632168) (lf 131954281685160) (lf 131954281685160)) (node (lf 104576584825608356753915930) (lf 12751831052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040562678857908) (lf 1099008064202113132) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 13624254603) (lf 16643981340) (lf 13624254603) (lf 13624254603)) (node (lf 175926222979120) (lf 8265060189303468556360) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 765702107344224292) (lf 1990891) (lf 1990891)) (lf 1148555360443547838)) (node (node (lf 1279038238836817932) (lf 139651399532616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99740291179273090748661770) (lf 122606552809508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150634525732254580904) (lf 792723698129174564) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567)) (node (node (lf 57727112224777) (lf 1144030862041055260) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 16376291444) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 12752076842) (lf 62129856946225) (lf 62129856946225)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 131954482479148) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 1144024264971190316) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 103363622928398) (lf 6510321749) (lf 6510321749)) (lf 13872496543863466164312)) (node (node (lf 13691363466) (lf 11274649640) (lf 13691363466) (lf 13691363466)) (node (lf 46734412161093) (lf 9372081019704308629600) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 103365502828586) (lf 15906709733) (lf 15906709733)) (lf 3326217)) (node (node (lf 999903581619609742) (lf 136353669906516) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59928551661581) (lf 1004400585250062384) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 104466222448676) (lf 15772246187) (lf 15772246187)) (lf 3359055)) (node (node (lf 1044928033423917192) (lf 810734797835304990) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080987069898670284) (lf 81373255860236) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057856721) (lf 11811618864) (lf 132507057856721) (lf 132507057856721)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1135017070347386952) (lf 11074183301) (lf 11074183301)) (node (lf 12752142502) (lf 7527136372163099492404) (lf 12752142502) (lf 12752142502)) (node (lf 794719) (lf 90169885884436) (lf 794719) (lf 794719)) (lf 17114833147)) (node (node (lf 10403094675) (lf 14227767340) (lf 10403094675) (lf 10403094675)) (node (lf 15503794375) (lf 9395920908) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 114359947362360) (lf 15638257831) (lf 15638257831)) (lf 3408159)) (node (node (lf 88253503491431971867082756) (lf 1008893184392282140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132676) (lf 1826872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 846773498109362214) (lf 139104396091597) (lf 139104396091597)) (lf 3490139)) (node (node (lf 59926403964941) (lf 7600923336363444011038) (lf 59926403964941) (lf 59926403964941)) (node (lf 990909030104334484) (lf 7674584201973245181964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867123) (lf 11945836594) (lf 68727597867123) (lf 68727597867123)) (lf 13423370312))) (node (node (node (lf 1188989886728839174) (lf 1117024657037197379) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 139101174472885) (lf 7822338327135587500096) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095008) (lf 8707664924895688933396) (lf 123709958095008) (lf 123709958095008)) (lf 139104664395965)) (node (node (lf 954862087049461892) (lf 109964048269376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 128106595147973) (lf 1062965520469164052) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 15570567272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309875)) (node (node (lf 1384489) (lf 864790088797028380) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 13154017348) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 855781797144182826) (lf 140203907735787) (lf 140203907735787)) (lf 3309929)) (node (node (lf 4362477613) (lf 9298113863140357341214) (lf 4362477613) (lf 4362477613)) (node (lf 1827015) (lf 792710503989641228) (lf 1827015) (lf 1827015)) (node (lf 139104664576181) (lf 1099008059235991608) (lf 139104664576181) (lf 139104664576181)) (lf 16643981379)))) (node (node (node (node (lf 1597573) (lf 136352529055772) (lf 1597573) (lf 1597573)) (node (lf 16308936883) (lf 9150666016837537234984) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 9003074034455920082956) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 134153572876356) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476885643) (lf 10603560990) (lf 11476885643) (lf 11476885643)) (node (lf 106115691323553) (lf 8855365006862502707272) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 103365100175396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227907)) (node (node (lf 1279072873654419468) (lf 131955086458956) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15772278987) (lf 1044957720103157796) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 8707655926492527198244) (lf 7449976939) (lf 7449976939)) (lf 3260741)) (node (node (lf 57728185999369) (lf 1117024657037197340) (lf 57728185999369) (lf 57728185999369)) (node (lf 123709085573325) (lf 765699906710355976) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695761) (lf 134151828045866) (lf 62129722695761) (lf 62129722695761)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 954870335466537012) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460787) (lf 1144026463994478636) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241820749) (lf 738678309751390228) (lf 6241820749) (lf 6241820749)) (lf 13872496542763149099064)) (node (node (lf 2080497675) (lf 113260972589096) (lf 2080497675) (lf 2080497675)) (node (lf 117111747322053) (lf 950340894362599432) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1062942981286101034) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (node (lf 100344827939109294114947084) (lf 14161412144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 1071960076413943844) (lf 68727060930637) (lf 68727060930637)) (lf 3490127)) (node (node (lf 7181017131) (lf 1080950779504066590) (lf 7181017131) (lf 7181017131)) (node (lf 1745107) (lf 792721504743063564) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587536) (lf 1098981674983522352) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 1080976073842098252) (lf 1006706695) (lf 1006706695)) (node (lf 135252682358950) (lf 9298023803242437673012) (lf 135252682358950) (lf 135252682358950)) (node (lf 1843423) (lf 846770198366470164) (lf 1843423) (lf 1843423)) (lf 17114816747)) (node (node (lf 1220629) (lf 16912449580) (lf 1220629) (lf 1220629)) (node (lf 8486430125394151096454) (lf 950349690858405902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1310776) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 88255274414894044026257412) (lf 1116985074618007580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854107422429315212) (lf 1728700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 104466222465062) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408225)) (node (node (lf 59926403915789) (lf 9150449838557864919070) (lf 59926403915789) (lf 59926403915789)) (node (lf 729171) (lf 855775198061051916) (lf 729171) (lf 729171)) (node (lf 68727597867061) (lf 1062953977610338354) (lf 68727597867061) (lf 68727597867061)) (lf 14227767331))) (node (node (node (lf 11342520453) (lf 1144050657881211000) (lf 11342520453) (lf 11342520453)) (node (lf 16912982196) (lf 9298077853035035983936) (lf 16912982196) (lf 16912982196)) (node (lf 876647) (lf 1062930883168108564) (lf 876647) (lf 876647)) (lf 1139548161054572732)) (node (node (lf 10738630792) (lf 123158187999296) (lf 10738630792) (lf 10738630792)) (node (lf 128106595147913) (lf 122606553661476) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 6494001601647080685604) (lf 136904835915945) (lf 136904835915945)) (lf 3277113)) (node (node (lf 57727112241189) (lf 1116998268757737500) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 14161674320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 103365501976618) (lf 140203907735759) (lf 140203907735759)) (lf 3244397)) (node (node (lf 7583834161) (lf 9298239963929923944478) (lf 7583834161) (lf 7583834161)) (node (lf 6510288981) (lf 96766418878476) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205973) (lf 134153170813044) (lf 136905641205973) (lf 136905641205973)) (lf 16912449603)))) (node (node (node (node (lf 1597575) (lf 756691601501478942) (lf 1597575) (lf 1597575)) (node (lf 31339638579221) (lf 918833285130780716) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728715) (lf 10738581518) (lf 1728715) (lf 1728715)) (lf 2040055)) (node (node (lf 42334217805837) (lf 112160789856286) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115624206496) (lf 8855446073854818779212) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258181) (lf 11007164452) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 1288081172555055118) (lf 116562057658446) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 59928820162635) (lf 14161313828) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 8707664933691781955620) (lf 7181262891) (lf 7181262891)) (lf 3408201)) (node (node (lf 97318121824393) (lf 1144052852273938460) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353743) (lf 96766150443016) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 8707664940288851722288) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 1008913531800387648) (lf 4630814725) (lf 4630814725)) (node (lf 134702859460773) (lf 1117009263874179116) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241755165) (lf 103364831641620) (lf 6241755165) (lf 6241755165)) (lf 136905708437736)) (node (node (lf 113810124955783) (lf 136350717116456) (lf 113810124955783) (lf 113810124955783)) (node (lf 8412670172896167502018) (lf 1098994316682887176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1044931881311469616) (lf 16443547813) (lf 16443547813)) (lf 3326229)) (node (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (node (lf 121510062301381) (lf 1062972119552196658) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630988) (lf 12752027684) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3375445)) (node (node (lf 128654337392778) (lf 7379508364282998194206) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 1062937482385784844) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 12752126000) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 1080980471888609364) (lf 13355786375) (lf 13355786375)) (node (lf 66524816023593) (lf 8855392017465150701620) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 6567833605142233874452) (lf 1843297) (lf 1843297)) (lf 1711436586065756252)) (node (node (lf 10182836931262867980292) (lf 112162266251316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57729259970569) (lf 122608298344462) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 130854501482606) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)) (node (node (lf 1026919682362613922) (lf 109955994976284) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100949364644900102929465414) (lf 1556563) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 792726996664057898) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 3288653839) (lf 8265042151815214858270) (lf 3288653839) (lf 3288653839)) (node (lf 974931) (lf 846770197829599244) (lf 974931) (lf 974931)) (node (lf 68727329169461) (lf 134152364916786) (lf 68727329169461) (lf 68727329169461)) (lf 15033172003))) (node (node (node (lf 1138699) (lf 12080021532) (lf 1138699) (lf 1138699)) (node (lf 140200686117023) (lf 9150539929242110165056) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 1062952876085444628) (lf 1925349) (lf 1925349)) (lf 2089087)) (node (node (lf 10738630792) (lf 139650862661696) (lf 10738630792) (lf 10738630792)) (node (lf 128107132035209) (lf 116012436684880) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 6567806592340562624548) (lf 136904835899561) (lf 136904835899561)) (lf 3522875)) (node (node (lf 31338833174537) (lf 954875276826345500) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523156041) (lf 15570985064) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374758) (lf 104466222497834) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3285391)) (node (node (lf 62126769446953) (lf 9372080983420424912926) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 1062926485121597452) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461493) (lf 1062963873886077008) (lf 139104664461493) (lf 139104664461493)) (lf 17046683715))))) (node (node (node (node (node (lf 90119) (lf 112155286593564) (lf 90119) (lf 90119)) (node (lf 16107577512) (lf 8855301938875533361192) (lf 16107577512) (lf 16107577512)) (node (lf 1007691) (lf 12617613324) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618382004) (lf 15973449838) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9597722763) (lf 14227767324) (lf 9597722763) (lf 9597722763)) (node (lf 175926222979120) (lf 9298276011418640646208) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 9003074038853966594068) (lf 1990887) (lf 1990887)) (lf 140204578889967)) (node (node (lf 10671579283) (lf 131954818023496) (lf 10671579283) (lf 10671579283)) (node (lf 1044949476249731208) (lf 950356289404665892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063176) (lf 9002776810074652622884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473729)) (node (node (lf 57727649128485) (lf 1008922871206674460) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192783) (lf 1099009165123027054) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1098981674580869162) (lf 1974385) (lf 1974385)) (lf 3277173))) (node (node (node (lf 7158066364012550996100) (lf 1135014319756378152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 1144013269854748716) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056347) (lf 846773496498749454) (lf 2056347) (lf 2056347)) (lf 2023655)) (node (node (lf 9887797121271134789636) (lf 136350046027806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1630403) (lf 9150666041026793046100) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 792727003643379754) (lf 7852564549) (lf 7852564549)) (lf 3211529)) (node (node (lf 105014032031887) (lf 139651802185806) (lf 105014032031887) (lf 105014032031887)) (node (lf 59928820162629) (lf 1004417077522071594) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1062939679261130788) (lf 16040943819) (lf 16040943819)) (lf 3391821)) (node (node (lf 128104447385737) (lf 8264898036627138740254) (lf 128104447385737) (lf 128104447385737)) (node (lf 8855446076609906966728) (lf 6493920523659648335884) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 1044931877552980016) (lf 132507192074449) (lf 132507192074449)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 918844288233209928) (lf 10000375941) (lf 10000375941)) (node (lf 1098977826827436180) (lf 1117024657037197356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 738671706507608084) (lf 14832804045) (lf 14832804045)) (lf 1024123)) (node (node (lf 113260302033030) (lf 13422362668) (lf 113260302033030) (lf 113260302033030)) (node (lf 1630279) (lf 950367282910494732) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1062947379332612146) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 1466531) (lf 756691601501437980) (lf 1466531) (lf 1466531)) (node (lf 121509793800333) (lf 129756532932664) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 134151425392676) (lf 139104127639757) (lf 139104127639757)) (lf 3539285)) (node (node (lf 59926672416811) (lf 9150395795362336374814) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726246480931749908) (lf 738667308461096972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 134152230699056) (lf 16846315699) (lf 16846315699)) (lf 12886237248))) (node (node (node (lf 1188972292462395396) (lf 1135030264486920288) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 172631513251866) (lf 9372080995515052818484) (lf 172631513251866) (lf 172631513251866)) (node (lf 1585320401457315920) (lf 9002803822876323872788) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139105067245757)) (node (node (lf 12147925125) (lf 136351522422836) (lf 12147925125) (lf 12147925125)) (node (lf 99135754527527676485877768) (lf 116008409301012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 1062957274937262148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337)) (node (node (lf 11342766215) (lf 131948911886364) (lf 11342766215) (lf 11342766215)) (node (lf 131405666967755) (lf 1062965523690389572) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523735143) (lf 96768432144426) (lf 8523735143) (lf 8523735143)) (lf 3178857)) (node (node (lf 7449436175) (lf 9371864810638310735902) (lf 7449436175) (lf 7449436175)) (node (lf 974871) (lf 8707628891700623392780) (lf 974871) (lf 974871)) (node (lf 136905641320661) (lf 129755123646520) (lf 136905641320661) (lf 136905641320661)) (lf 16107724912)))) (node (node (node (node (lf 1138821) (lf 116561319460892) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 8855392010868080934952) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 107761535320076) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 15839248492) (lf 2023543) (lf 2023543))) (node (node (lf 10403045515) (lf 16912449564) (lf 10403045515) (lf 10403045515)) (node (lf 175926222979120) (lf 8855355999663247949896) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 792723705108496420) (lf 1925315) (lf 1925315)) (lf 1148555359906676926)) (node (node (lf 10478164980977407000588) (lf 113263388508236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893214411) (lf 116011228758052) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 846773497975144484) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178821)) (node (node (lf 31339370061833) (lf 1117015860944044060) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192777) (lf 16376389748) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8707800044979138199594) (lf 62129856913489) (lf 62129856913489)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 136347495456812) (lf 2483101701) (lf 2483101701)) (node (lf 11363716797751741530132) (lf 954875276826345516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510321741) (lf 104466222268430) (lf 6510321741) (lf 6510321741)) (lf 13872496543863466164280)) (node (node (lf 112159649513604) (lf 105564391079976) (lf 112159649513604) (lf 112159649513604)) (node (lf 97926681079912863791333380) (lf 9298276037806919712880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 104465014456362) (lf 16443580645) (lf 16443580645)) (lf 3195149)) (node (node (lf 999903581552459918) (lf 138552693194836) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100344827939109294114947140) (lf 122607358115888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 882808892064038948) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207)) (node (node (lf 1044931881915941000) (lf 918821190502809630) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1080987069898670280) (lf 738678309214519308) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 104466222546992) (lf 132507057856689) (lf 132507057856689)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1144024269602144328) (lf 13221666949) (lf 13221666949)) (node (lf 16510337202) (lf 7822284277342989189172) (lf 16510337202) (lf 16510337202)) (node (lf 778319) (lf 6494019607249497178132) (lf 778319) (lf 778319)) (lf 16980599027)) (node (node (lf 12013707411) (lf 15033172012) (lf 12013707411) (lf 12013707411)) (node (lf 13490512007) (lf 14161117196) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 127554087092280) (lf 16577847527) (lf 16577847527)) (lf 3473695)) (node (node (lf 88255274414894044227608610) (lf 1134993975837704220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8117504253868195217548) (lf 129756533588076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 8560081975002093977638) (lf 139104127590605) (lf 139104127590605)) (lf 3539291)) (node (node (lf 26941055082509) (lf 7822284265248361283614) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364884) (lf 8707601870102859120652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306159701) (lf 104466222563378) (lf 66528306159701) (lf 66528306159701)) (lf 13690830915))) (node (node (node (lf 1188989886728839172) (lf 1135039060579942512) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12886450356) (lf 8265060184905422045248) (lf 12886450356) (lf 12886450356)) (node (lf 123709957996704) (lf 9002812830075578630164) (lf 123709957996704) (lf 123709957996704)) (lf 139104127525053)) (node (node (lf 2080563219) (lf 112163071557696) (lf 2080563219) (lf 2080563219)) (node (lf 110514274869385) (lf 1071972719723921428) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 1099008062188847212) (lf 136905372803303) (lf 136905372803303)) (lf 3326259)) (node (node (lf 26940786663461) (lf 900825483422728220) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532684431) (lf 14161576004) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 8707664936990316838954) (lf 132507192090831) (lf 132507192090831)) (lf 3342697)) (node (node (lf 7583703085) (lf 9150593953745941037086) (lf 7583703085) (lf 7583703085)) (node (lf 2023647) (lf 846773496364531724) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 15838576696) (lf 139104933028069) (lf 139104933028069)) (lf 16644595832)))) (node (node (node (node (lf 1138823) (lf 138549404860444) (lf 1138823) (lf 1138823)) (node (lf 1089970077883973778) (lf 9298239969427482083368) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 129756331606096) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 98966650126366) (lf 13624500363) (lf 13624500363)) (node (lf 106115557105825) (lf 8855446071655795523656) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 936838893184614436) (lf 1876069) (lf 1876069)) (lf 3260675)) (node (node (lf 1302559) (lf 136353133035596) (lf 1302559) (lf 1302559)) (node (lf 15772246155) (lf 1062965521542905892) (lf 15772246155) (lf 15772246155)) (node (lf 8255283307) (lf 9002803831672416895012) (lf 8255283307) (lf 8255283307)) (lf 3293509)) (node (node (lf 97318121824421) (lf 1135039055815114780) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595533) (lf 1062937482117349384) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 801737494453698608) (lf 62129722695729) (lf 62129722695729)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 1116999922052169780) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573477) (lf 1008919572671741996) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 765699907515662356) (lf 8389369941) (lf 8389369941)) (lf 136905775554793)) (node (node (lf 2080497671) (lf 116559507521576) (lf 2080497671) (lf 2080497671)) (node (lf 125908377215173) (lf 116007603994632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1098971778305130538) (lf 15906676933) (lf 15906676933)) (lf 3178773)) (node (node (lf 15101075617) (lf 138553498501216) (lf 15101075617) (lf 15101075617)) (node (lf 100344827939109294114897932) (lf 14966718512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1098981674178215972) (lf 68727060930605) (lf 68727060930605)) (lf 3539279)) (node (node (lf 876587) (lf 1116979577059901470) (lf 876587) (lf 876587)) (node (lf 1728707) (lf 103364831576076) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587504) (lf 12617908272) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1335324))) (node (node (node (lf 2617319431) (lf 1135019269370642508) (lf 2617319431) (lf 2617319431)) (node (lf 35737953542185) (lf 9298059832039456702516) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 855777397621211156) (lf 1827023) (lf 1827023)) (lf 2072701)) (node (node (lf 46731190509587) (lf 17046683692) (lf 46731190509587) (lf 46731190509587)) (node (lf 1646665) (lf 950356287928270862) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 107764757299268) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 99517145063557) (lf 1134999473395925020) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898083468) (lf 1540191) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399416012) (lf 1071960076548161574) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3440993)) (node (node (lf 3288686631) (lf 9298023791147809767454) (lf 3288686631) (lf 3288686631)) (node (lf 729159) (lf 6494019602851450667020) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 12752142386) (lf 66528306045013) (lf 66528306045013)) (lf 14228414548))) (node (node (node (lf 13490004101) (lf 10603446300) (lf 13490004101) (lf 13490004101)) (node (lf 138551351550132) (lf 8265069192104676802624) (lf 138551351550132) (lf 138551351550132)) (node (lf 942183) (lf 1098959680723943444) (lf 942183) (lf 942183)) (lf 1139548160517701820)) (node (node (lf 1310868) (lf 131954281152576) (lf 1310868) (lf 1310868)) (node (lf 128107132035269) (lf 122606956314666) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 747687701855387684) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 31339370061863) (lf 1135012667535654940) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125265038) (lf 1062977069569114216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 1062942977796014122) (lf 140203773485263) (lf 140203773485263)) (lf 3309933)) (node (node (lf 35737416605737) (lf 9372026940224896368670) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385289) (lf 855781795130916876) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205941) (lf 1556668) (lf 136905641205941) (lf 136905641205941)) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 756691603313459230) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 1008905279020367916) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056403) (lf 846766899428884494) (lf 2056403) (lf 2056403)) (lf 17114783987)) (node (node (lf 9887652997285959254020) (lf 113260301500446) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106115489988768) (lf 9150666036628746534988) (lf 106115489988768) (lf 106115489988768)) (node (lf 7047258149) (lf 765703206855852070) (lf 7047258149) (lf 7047258149)) (lf 3326211)) (node (node (lf 1288081172555022350) (lf 123159127523406) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 44535388921869) (lf 14966620196) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 9002812838871671652388) (lf 16040960235) (lf 16040960235)) (lf 3424585)) (node (node (lf 128104984289447) (lf 6641584558137745408030) (lf 128104984289447) (lf 128104984289447)) (node (lf 123709085556937) (lf 9127264264) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 9002812845468741419056) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1116998271643877440) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460757) (lf 1144030862041055276) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369885) (lf 1062937482922655764) (lf 8389369885) (lf 8389369885)) (lf 16712122600)) (node (node (lf 86871016292486) (lf 138549740404776) (lf 86871016292486) (lf 86871016292486)) (node (lf 7822338331541218279556) (lf 950349690724188172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1062946279820984368) (lf 15369543845) (lf 15369543845)) (lf 3375389)) (node (node (lf 417827) (lf 139654083887216) (lf 417827) (lf 417827)) (node (lf 130306155323589) (lf 14161428530) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 8707800041680603316260) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391829)) (node (node (lf 128654337392778) (lf 7527082316872943042590) (lf 128654337392778) (lf 128654337392778)) (node (lf 64327135043605) (lf 10738565132) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 107763951239216) (lf 7852679219) (lf 7852679219)) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 1117009268907638868) (lf 11208351879) (lf 11208351879)) (node (lf 1405158271937314856) (lf 9150666023434607001652) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 12986944728738600517712) (lf 792714902036152340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065690716)) (node (node (lf 10182981059645083369476) (lf 113261777895476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729796874249) (lf 1004417075643023374) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 134153036365940) (lf 62129453998121) (lf 62129453998121)) (lf 3326245)) (node (node (lf 1026913085091496068) (lf 112155286667292) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100948774286038799349235726) (lf 1728702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 846773498377797674) (lf 69826572574799) (lf 69826572574799)) (lf 3539297)) (node (node (lf 7449485351) (lf 9150485867354883948574) (lf 7449485351) (lf 7449485351)) (node (lf 679959) (lf 855777397084340236) (lf 679959) (lf 679959)) (node (lf 112434528969722038816768052) (lf 12752224312) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 15033720928))) (node (node (node (lf 1006739467) (lf 12885426204) (lf 1006739467) (lf 1006739467)) (node (lf 17114325151) (lf 9298113881832055013440) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1098981673104474132) (lf 1990885) (lf 1990885)) (lf 1720444884832141406)) (node (node (lf 1269787) (lf 112163608428616) (lf 1269787) (lf 1269787)) (node (lf 1044949476249747652) (lf 130856044986478) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 846770199440212004) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 57728185999399) (lf 1008918473160097820) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412365) (lf 15571083368) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 882808892466692138) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3375473)) (node (node (lf 11216124835161333661736) (lf 1116985074618040360) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120901705) (lf 1098955282677432332) (lf 8120901705) (lf 8120901705)) (node (lf 139104664330421) (lf 13960183888) (lf 139104664330421) (lf 139104664330421)) (lf 17047249022))))) (node (node (node (node (node (lf 155655) (lf 112161125400604) (lf 155655) (lf 155655)) (node (lf 16107700401) (lf 9371810772940340330536) (lf 16107700401) (lf 16107700401)) (node (lf 614427) (lf 1062953975060201484) (lf 614427) (lf 614427)) (node (lf 9150688575524852891828) (lf 16376103028) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10403029131) (lf 15033171996) (lf 10403029131) (lf 10403029131)) (node (lf 21475369016) (lf 9372081002112122585152) (lf 21475369016) (lf 21475369016)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 140204578824383)) (node (node (lf 10671579275) (lf 136352864600136) (lf 10671579275) (lf 10671579275)) (node (lf 1663051) (lf 1004399484933111844) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 93469494558756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506497)) (node (node (lf 31338833158153) (lf 1080980466318344220) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 15973638254) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 12617859114) (lf 62129856946281) (lf 62129856946281)) (lf 3309941))) (node (node (node (lf 1089541) (lf 112163272884268) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 1008916274136809516) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956932425629850) (lf 96766553096206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2039929)) (node (node (lf 9463480452) (lf 138549069316126) (lf 9463480452) (lf 9463480452)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 801734202898137130) (lf 7852564517) (lf 7852564517)) (lf 3227913)) (node (node (lf 999887088878043278) (lf 123159530176596) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 44535388872717) (lf 14161362986) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1098968476816965668) (lf 16040943787) (lf 16040943787)) (lf 3457357)) (node (node (lf 128104984289417) (lf 9150341752166807830558) (lf 128104984289417) (lf 128104984289417)) (node (lf 1008921229322191048) (lf 855765302456254476) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192074417) (lf 1062946276330897456) (lf 132507192074417) (lf 132507192074417)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 1008916280780783688) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319459988) (lf 1144046255204073516) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353237) (lf 846766899831537684) (lf 16980353237) (lf 16980353237)) (lf 1040507)) (node (node (lf 1812111379) (lf 13690830892) (lf 1812111379) (lf 1812111379)) (node (lf 5302198343) (lf 950373879980359692) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 11946688562) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 1351717) (lf 86864371630108) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 129757338239032) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 846770199574429734) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 24741897609229) (lf 9297969747952281223198) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 846766899294666764) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1062947375842525234) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 12885450816))) (node (node (node (lf 9740205152082650513412) (lf 1144037463741677664) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 172631513186330) (lf 7527172407557188288576) (lf 172631513186330) (lf 172631513186330)) (node (lf 123709958095056) (lf 96766955749396) (lf 123709958095056) (lf 123709958095056)) (lf 139105067180221)) (node (node (lf 14295408773) (lf 138550545711156) (lf 14295408773) (lf 14295408773)) (node (lf 99135754527527676485861384) (lf 950367283447365652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 13154648132) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162419)) (node (node (lf 15503532199) (lf 136347495268380) (lf 15503532199) (lf 15503532199)) (node (lf 131405666967751) (lf 1071972722945146948) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 801734195918815274) (lf 8523735119) (lf 8523735119)) (lf 3211625)) (node (node (lf 7449403407) (lf 9150512888952648220702) (lf 7449403407) (lf 7449403407)) (node (lf 1728711) (lf 93467883945996) (lf 1728711) (lf 1728711)) (node (lf 136905641320629) (lf 1556536) (lf 136905641320629) (lf 136905641320629)) (lf 16643981347)))) (node (node (node (node (lf 1204357) (lf 123158389325852) (lf 1204357) (lf 1204357)) (node (lf 11289920812058490978322) (lf 9298113868637915480104) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1810643) (lf 8707800028486463782924) (lf 1810643) (lf 1810643)) (node (lf 8523817079) (lf 16376119412) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476787339) (lf 17046683676) (lf 11476787339) (lf 11476787339)) (node (lf 106115691421873) (lf 9371864833728054919240) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 801730904363253796) (lf 1925283) (lf 1925283)) (lf 1148553160883421374)) (node (node (lf 1279072873654468628) (lf 116561923440716) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15772262603) (lf 122608298524708) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 855780697229885476) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195205)) (node (node (lf 57728186064937) (lf 1135030259721961500) (lf 57728186064937) (lf 57728186064937)) (node (lf 12396716465226540220488) (lf 720652915320127496) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913457) (lf 9003074050948594499626) (lf 62129856913457) (lf 62129856913457)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 138551552344108) (lf 4630585349) (lf 4630585349)) (node (lf 103915996995749) (lf 1008918473160097836) (lf 103915996995749) (lf 103915996995749)) (node (lf 8389402717) (lf 1071960074937548814) (lf 8389402717) (lf 8389402717)) (lf 13872496543863466033208)) (node (node (lf 13691363460) (lf 109962437656616) (lf 13691363460) (lf 13691363460)) (node (lf 97926681115941660810297348) (lf 9372081032898448162936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 882798996190953514) (lf 15638241477) (lf 15638241477)) (lf 3244301)) (node (node (lf 12953329823) (lf 139652204838996) (lf 12953329823) (lf 12953329823)) (node (lf 100344237589254090412032012) (lf 116011094638640) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 936852087592583204) (lf 1941613) (lf 1941613)) (lf 3440975)) (node (node (lf 1400875) (lf 954849988058644510) (lf 1400875) (lf 1400875)) (node (lf 1080987069898653896) (lf 747685508469276684) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057660081) (lf 1062952877964492848) (lf 132507057660081) (lf 132507057660081)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 954875284275494988) (lf 13221798021) (lf 13221798021)) (node (lf 16510238886) (lf 8265006135112823734324) (lf 16510238886) (lf 16510238886)) (node (lf 1040479) (lf 6567806583544469602324) (lf 1040479) (lf 1040479)) (lf 16980599019)) (node (node (lf 12013756563) (lf 16107044908) (lf 12013756563) (lf 12013756563)) (node (lf 15503843527) (lf 9396019212) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 129753110380600) (lf 16040911047) (lf 16040911047)) (lf 3490079)) (node (node (lf 88255274378863047984037892) (lf 918826688060915740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707800064226900869260) (lf 130856045215854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167116) (lf 96768163708966) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163)) (node (node (lf 59926672416805) (lf 8265006123018195828766) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098995421161226388) (lf 9002749775282748817420) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415253) (lf 1071960077353467954) (lf 68727329415253) (lf 68727329415253)) (lf 13691805772))) (node (node (node (lf 11342520455) (lf 1144046259834699888) (lf 11342520455) (lf 11342520455)) (node (lf 138551351550132) (lf 8855355995265201438784) (lf 138551351550132) (lf 138551351550132)) (node (lf 843877) (lf 97866467393556) (lf 843877) (lf 843877)) (lf 1139548161054703836)) (node (node (lf 2080563207) (lf 113262583201856) (lf 2080563207) (lf 2080563207)) (node (lf 128107132035271) (lf 1098994317488193556) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 15839002732) (lf 132506789404841) (lf 132506789404841)) (lf 3522869)) (node (node (lf 31338833174565) (lf 927847081589604380) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 1062965524495695952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 9002812842170206535722) (lf 140203907735783) (lf 140203907735783)) (lf 3178861)) (node (node (lf 4362477609) (lf 9371954882630858309662) (lf 4362477609) (lf 4362477609)) (node (lf 2023623) (lf 855780695619272716) (lf 2023623) (lf 2023623)) (node (lf 139104933028053) (lf 16375513144) (lf 139104933028053) (lf 139104933028053)) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 138551552344092) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 134149814779916) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 130857453863016) (lf 17114800375) (lf 17114800375))) (node (node (lf 7453250302387237781643) (lf 105563719991326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106115624304816) (lf 8265069198701746569292) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 1062939682751217700) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 10551960965571011592206) (lf 138552156323916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8634004080183119200394) (lf 1062972118612672548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 96768029491236) (lf 7315742795) (lf 7315742795)) (lf 3342661)) (node (node (lf 92919941079177) (lf 1135043453861691420) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573321) (lf 10738532360) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 846774598292095024) (lf 62129722499121) (lf 62129722499121)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 1135014320561684532) (lf 2483200005) (lf 2483200005)) (node (lf 134702322573461) (lf 1117005965339246636) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820701) (lf 801728704534691860) (lf 6241820701) (lf 6241820701)) (lf 136905708437736)) (node (node (lf 5301854223) (lf 123156577386536) (lf 5301854223) (lf 5301854223)) (node (lf 125908377247941) (lf 1044951121154342920) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 11409817642) (lf 15906676901) (lf 15906676901)) (lf 3277077)) (node (node (lf 123158188531870) (lf 139653010145376) (lf 123158188531870) (lf 123158188531870)) (node (lf 114912724082885) (lf 950367285460631602) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 12617809956) (lf 62129722466349) (lf 62129722466349)) (lf 3244369)) (node (node (lf 11476942986) (lf 1144001175226777630) (lf 11476942986) (lf 11476942986)) (node (lf 1990867) (lf 882793497290637324) (lf 1990867) (lf 1990867)) (node (lf 1085498367919390896) (lf 1062953977476120624) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 548892))) (node (node (node (lf 9597689991) (lf 1008919579315667022) (lf 9597689991) (lf 9597689991)) (node (lf 66524816023605) (lf 9298077846437966217268) (lf 66524816023605) (lf 66524816023605)) (node (lf 2089183) (lf 8707628896098669903892) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548)) (node (node (lf 46731190509573) (lf 105565196386356) (lf 46731190509573) (lf 46731190509573)) (node (lf 57729796874309) (lf 103363623149582) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 127555966599272) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 125906229469349) (lf 1144006672784883740) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 1827004) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 12617826342) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473761)) (node (node (lf 3288686607) (lf 7527172388865490616350) (lf 3288686607) (lf 3288686607)) (node (lf 974937) (lf 6567806579146423091212) (lf 974937) (lf 974937)) (node (lf 66528305913909) (lf 9003074055346641010738) (lf 66528305913909) (lf 66528305913909)) (lf 14227767363))) (node (node (node (lf 13490266249) (lf 11274616860) (lf 13490266249) (lf 13490266249)) (node (lf 12953575583) (lf 8855365002464456196160) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9932570644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9335178535360133824700)) (node (node (lf 1212552) (lf 136352327729216) (lf 1212552) (lf 1212552)) (node (lf 114912455598217) (lf 122607358967856) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 8560036937906308562980) (lf 132506789388457) (lf 132506789388457)) (lf 3391803)) (node (node (lf 26940786663433) (lf 918844280247222300) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 1071984268823871592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1098971775351849002) (lf 140203773452495) (lf 140203773452495)) (lf 3342701)) (node (node (lf 62125695672361) (lf 9298275992726942973982) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901717) (lf 8707664920497642422284) (lf 8120901717) (lf 8120901717)) (node (lf 136905641074869) (lf 1062957276816310340) (lf 136905641074869) (lf 136905641074869)) (lf 17046683683)))) (node (node (node (node (lf 1335435) (lf 900827138461597726) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 1080962874132037676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728667) (lf 846767998940528654) (lf 1728667) (lf 1728667)) (lf 2023667)) (node (node (lf 9887797112474035109892) (lf 116558836432926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 565315) (lf 9298276018015710412876) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 103365234393126) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 88521357615247) (lf 131955220676686) (lf 88521357615247) (lf 88521357615247)) (node (lf 59928551710789) (lf 116011094556710) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 97867541135396) (lf 16846266603) (lf 16846266603)) (lf 3490121)) (node (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178579145) (lf 12617580552) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 97868346441776) (lf 132507192107241) (lf 132507192107241)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1116999922857476160) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 1080987063388209196) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305045) (lf 1098966279941685268) (lf 15101305045) (lf 15101305045)) (lf 16712106216)) (node (node (lf 927828394254614662) (lf 139649252048936) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8412634141899923931268) (lf 1004392886252634124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 11812470832) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (node (lf 114912724033677) (lf 116011630624824) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 114360215797796) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424597)) (node (node (lf 128654337392778) (lf 7822230222052832739358) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762974726248130400632900) (lf 6272631652368769122316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 9003074054247129382960) (lf 16846332147) (lf 16846332147)) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 1135023667417153620) (lf 13355835527) (lf 13355835527)) (node (lf 1405189058262892584) (lf 9298239976024551850036) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 12986944728738600517712) (lf 846773496901402644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347548)) (node (node (lf 83418980840616371454885892) (lf 116560312827956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99135754527527676485877828) (lf 1071972719321268238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 1540256) (lf 66527500509225) (lf 66527500509225)) (lf 3162407)) (node (node (lf 8412526037914533249156) (lf 113254932512796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465358) (lf 1827006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523751535) (lf 855780697632538666) (lf 8523751535) (lf 8523751535)) (lf 3162467)) (node (node (lf 7449485327) (lf 9298059819944828796958) (lf 7449485327) (lf 7449485327)) (node (lf 778263) (lf 7231889365801174908940) (lf 778263) (lf 778263)) (node (lf 112434676543674628493180980) (lf 130854501072952) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 15033172035))) (node (node (node (lf 2885787659) (lf 13422362652) (lf 2885787659) (lf 2885787659)) (node (lf 139650863194270) (lf 9150593972437638709312) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 12617678868) (lf 1876163) (lf 1876163)) (lf 1720444884832075870)) (node (node (lf 2080612379) (lf 113263120072776) (lf 2080612379) (lf 2080612379)) (node (lf 936859236700815496) (lf 1310803) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803241) (lf 855777398694952996) (lf 136905372803241) (lf 136905372803241)) (lf 3375425)) (node (node (lf 57727112241161) (lf 1080976068271767580) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 1071986467847127148) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374734) (lf 936852087995236394) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3457393)) (node (node (lf 132504104607913) (lf 9150395800859894513704) (lf 132504104607913) (lf 132504104607913)) (node (lf 761931) (lf 9395699724) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 1062977068025610344) (lf 134705544077493) (lf 134705544077493)) (lf 13086588956))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281685160) (lf 8855364989270316662824) (lf 131954281685160) (lf 131954281685160)) (node (lf 1007643) (lf 1098982772079230988) (lf 1007643) (lf 1007643)) (node (lf 9298262528114529304756) (lf 13154893892) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11476770955) (lf 16107044892) (lf 11476770955) (lf 11476770955)) (node (lf 21475369008) (lf 7600977402648716738632) (lf 21475369008) (lf 21475369008)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515)) (lf 1148555360443678942)) (node (node (lf 86871821664394) (lf 138551887888456) (lf 86871821664394) (lf 86871821664394)) (node (lf 5302231115) (lf 116009483042852) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 6567833613938326896676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881)) (node (node (lf 57728185999397) (lf 1117009263874179100) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843418185) (lf 15973736558) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1098982774092496938) (lf 62129856946257) (lf 62129856946257)) (lf 3342709))) (node (node (node (lf 872488965) (lf 123158389325868) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 1117002666804314156) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 846774596010393614) (lf 1810525) (lf 1810525)) (lf 66528306077753)) (node (node (lf 112159649513604) (lf 139648580960286) (lf 112159649513604) (lf 112159649513604)) (node (lf 1613893) (lf 9298240000213807661152) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 93469226237994) (lf 6778560549) (lf 6778560549)) (lf 3293449)) (node (node (lf 999903581619609754) (lf 131955623329876) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 59928820162573) (lf 14966669354) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 11006312484) (lf 16846250155) (lf 16846250155)) (lf 3490125)) (node (node (lf 1044931881915957412) (lf 9297915704756752678942) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1080978823360118984) (lf 8707529812508821061644) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507191877809) (lf 1098975073886732336) (lf 132507191877809) (lf 132507191877809)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1117002671837872200) (lf 13221601413) (lf 13221601413)) (node (lf 12819259559) (lf 1144050653250650156) (lf 12819259559) (lf 12819259559)) (node (lf 16980353229) (lf 9002749779680795328532) (lf 16980353229) (lf 16980353229)) (lf 1007731)) (node (node (lf 3422724115) (lf 13825065004) (lf 3422724115) (lf 3422724115)) (node (lf 13893181639) (lf 1062965519932293132) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 12617777208) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 29140078370853) (lf 864777994168942620) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306960629901) (lf 134154579509304) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 792724797640802342) (lf 132507057823949) (lf 132507057823949)) (lf 3391835)) (node (node (lf 59926403964965) (lf 7379562407478526738462) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364932) (lf 855774098549407756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 1098976173398360114) (lf 2007157) (lf 2007157)) (lf 13087801408))) (node (node (node (lf 9740205152082650513412) (lf 1117024657037197347) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1414197356559417370) (lf 7822320312737077985344) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1013431976714698912) (lf 801722101290909716) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139104664527037)) (node (node (lf 14295670933) (lf 139650057355316) (lf 14295670933) (lf 14295670933)) (node (lf 114912455614661) (lf 1044951121959649300) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 1062977066146562152) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227955)) (node (node (lf 1035920284480454790) (lf 139646432804892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 1098994320709419076) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567834702) (lf 846774597889441834) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3228009)) (node (node (lf 1450033) (lf 9150539910550412492830) (lf 1450033) (lf 1450033)) (node (lf 2023635) (lf 6567833600744187363340) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 13153894456) (lf 139104664576213) (lf 139104664576213)) (lf 16644333688)))) (node (node (node (node (lf 1335429) (lf 131954482479132) (lf 1335429) (lf 1335429)) (node (lf 12148170899) (lf 9371954888128416448552) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 114358605185036) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 114362363281476) (lf 8523800691) (lf 8523800691))) (node (node (lf 13624270987) (lf 92369580261406) (lf 13624270987) (lf 13624270987)) (node (lf 106115691421857) (lf 8265069196502723313736) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990851) (lf 90170691354660) (lf 1990851) (lf 1990851)) (lf 9408965512754617893054)) (node (node (lf 1279072873654468620) (lf 123158993305676) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13758980235) (lf 1044951123033391140) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 8560081973902582349860) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 57727649128457) (lf 1144037459110920220) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858317001) (lf 6272523563778688778248) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 129753781469226) (lf 62129856716849) (lf 62129856716849)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 864790095440904244) (lf 1409392645) (lf 1409392645)) (node (lf 103915996995733) (lf 1117004865827602476) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510321693) (lf 12617629710) (lf 6510321693) (lf 6510321693)) (lf 13872496543862660726840)) (node (node (lf 1171471) (lf 112161460944936) (lf 1171471) (lf 1171471)) (node (lf 97926681115943859833552900) (lf 950337595827666952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1044928582776586282) (lf 15638241445) (lf 15638241445)) (lf 3293453)) (node (node (lf 15100813471) (lf 131956428636256) (lf 15100813471) (lf 15100813471)) (node (lf 100344827885064449117683724) (lf 1044957720908464176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 1062952877159186468) (lf 68726792478765) (lf 68726792478765)) (lf 3457359)) (node (node (lf 368683) (lf 1008893184392396830) (lf 368683) (lf 368683)) (node (lf 696403) (lf 765699906978791436) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 1071960077219250224) (lf 132506789224625) (lf 132506789224625)) (lf 3506559))) (node (node (node (lf 1105927) (lf 1008918479804039244) (lf 1105927) (lf 1105927)) (node (lf 16510337190) (lf 9150449850652492824628) (lf 16510337190) (lf 16510337190)) (node (lf 778271) (lf 765693304271880212) (lf 778271) (lf 778271)) (lf 17114816755)) (node (node (lf 945853788618653843) (lf 16643981356) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 15503777927) (lf 950340894765252622) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 134151156957240) (lf 16040911015) (lf 16040911015)) (lf 3522847)) (node (node (lf 88255274414891845003001860) (lf 1080956277062172700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132620) (lf 1540179) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399416036) (lf 1044926379994841126) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375457)) (node (node (lf 59926672416781) (lf 8855301933377975222302) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 90169349013516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 12617924658) (lf 68727597867093) (lf 68727597867093)) (lf 13826023502))) (node (node (node (lf 13490004103) (lf 1135043458626453624) (lf 13490004103) (lf 13490004103)) (node (lf 16913006781) (lf 9150503900445091135552) (lf 16913006781) (lf 16913006781)) (node (lf 942181) (lf 103364025581588) (lf 942181) (lf 942181)) (lf 1139548161054703804)) (node (node (lf 10805747849) (lf 116561118134336) (lf 10805747849) (lf 10805747849)) (node (lf 114912455614601) (lf 14966489108) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 16375873652) (lf 136904835915977) (lf 136904835915977)) (lf 3178809)) (node (node (lf 22542605918217) (lf 1008911876090232860) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 1071979320820219984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 97867943788586) (lf 132507192058063) (lf 132507192058063)) (lf 3195245)) (node (node (lf 7583703081) (lf 9150666011339979096094) (lf 7583703081) (lf 7583703081)) (node (lf 135254830104774) (lf 8707655913298387664908) (lf 135254830104774) (lf 135254830104774)) (node (lf 139104933028021) (lf 130854635929710) (lf 139104933028021) (lf 139104933028021)) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 139651063988252) (lf 1335431) (lf 1335431)) (node (lf 31339638579237) (lf 9298275998224501112872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826971) (lf 765699907113009166) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 134156257230956) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 109961766567966) (lf 1155085) (lf 1155085)) (node (lf 106115624304800) (lf 8855365009061525962828) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 1098968479770247204) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 1288081172555055126) (lf 139651667968076) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1679437) (lf 1071972720797663268) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 801730897383931940) (lf 7315742763) (lf 7315742763)) (lf 3375433)) (node (node (lf 128104447402149) (lf 1144050653250650140) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595529) (lf 90169080578056) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 855781797546836016) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 918839888039215168) (lf 4630683653) (lf 4630683653)) (node (lf 103915996881045) (lf 1080980466318344236) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 87970862792724) (lf 8389369933) (lf 8389369933)) (lf 16712122612)) (node (node (lf 113810124955787) (lf 131952670539816) (lf 113810124955787) (lf 113810124955787)) (node (lf 117111747289221) (lf 1071972718918615048) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 103365905481776) (lf 16443547845) (lf 16443547845)) (lf 3293461)) (node (node (lf 303139) (lf 136355548954736) (lf 303139) (lf 303139)) (node (lf 114912724082829) (lf 1062965522482430002) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1062953976670814244) (lf 68726792233005) (lf 68726792233005)) (lf 3293521)) (node (node (lf 15704875170) (lf 7084360459103108497438) (lf 15704875170) (lf 15704875170)) (node (lf 1728659) (lf 1044923083876270092) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 1098982774495150128) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1597468))) (node (node (node (lf 11208302727) (lf 1008922877850550356) (lf 11208302727) (lf 11208302727)) (node (lf 66524279119913) (lf 9298086853637220974644) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 9002776801278559600660) (lf 1826975) (lf 1826975)) (lf 1711436586065756268)) (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535120437257) (lf 116011094360078) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 129754989854828) (lf 66528037642313) (lf 66528037642313)) (lf 3260709)) (node (node (lf 810740302977712260) (lf 98959536521244) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 61028331806735) (lf 129757338910828) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399366860) (lf 6567833617236861780010) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3490145)) (node (node (lf 7449485355) (lf 7600959365160463040542) (lf 7449485355) (lf 7449485355)) (node (lf 729111) (lf 765688906225369100) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 129754318340146) (lf 68727329300565) (lf 68727329300565)) (lf 14228676692))) (node (node (node (lf 900812293645844612) (lf 360476) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 17114341567) (lf 8265096213702441074752) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 104466222317588) (lf 1892581) (lf 1892581)) (lf 1139544861982818492)) (node (node (lf 1310856) (lf 138551351017536) (lf 1310856) (lf 1310856)) (node (lf 128106595131529) (lf 14966833312) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 6494019616045590200356) (lf 136904835899593) (lf 136904835899593)) (lf 3506491)) (node (node (lf 57727649128487) (lf 1080973869248479260) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 1099005866588143720) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 11408965674) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162479)) (node (node (lf 62126769446957) (lf 9372062969021915398174) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288969) (lf 97865930522636) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 13154877508) (lf 139104664461525) (lf 139104664461525)) (lf 17046986878)))) (node (node (node (node (lf 1597579) (lf 878307491728326696) (lf 1597579) (lf 1597579)) (node (lf 64324987412517) (lf 1116991671687872556) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 846770197963816974) (lf 2056395) (lf 2056395)) (lf 17114783975)) (node (node (lf 9887797121270128132100) (lf 123155906297886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 581699) (lf 9372062994310682837068) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1062940782262845478) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 105014166282395) (lf 136353267253326) (lf 105014166282395) (lf 105014166282395)) (node (lf 42336231399437) (lf 1098994318696153126) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 103365099323428) (lf 15906726059) (lf 15906726059)) (lf 3342667)) (node (node (lf 97318121808009) (lf 7379454321087469649950) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 720654015100207116) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 103365904629808) (lf 132507192107217) (lf 132507192107217)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 1135014321366990912) (lf 11074084997) (lf 11074084997)) (node (lf 846776247694688404) (lf 1117015860944044076) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101305037) (lf 6493992585651732906004) (lf 15101305037) (lf 15101305037)) (lf 2056315)) (node (node (lf 113259295359110) (lf 12080021548) (lf 113259295359110) (lf 113259295359110)) (node (lf 8412670170696942895236) (lf 116011228561420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 103366039699506) (lf 7449944167) (lf 7449944167)) (lf 3440925)) (node (node (lf 1368227) (lf 139654620758136) (lf 1368227) (lf 1368227)) (node (lf 130306960662733) (lf 127557509644344) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623227781164) (lf 9003074047650059616292) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3473749)) (node (node (lf 26941055131685) (lf 8264952079822667284510) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762089264516544363790356) (lf 6493992581253686394892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 129754184122416) (lf 16443662515) (lf 16443662515)) (lf 13087703092))) (node (node (node (lf 13356032135) (lf 1080987068958376032) (lf 13356032135) (lf 13356032135)) (node (lf 172626681348122) (lf 9298276004821570879540) (lf 172626681348122) (lf 172626681348122)) (node (lf 1585320401457348696) (lf 855780696156143636) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436585663037532)) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (node (lf 99135164195684672269221896) (lf 14161133582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820872) (lf 129755124072556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247)) (node (node (lf 1026919682161262724) (lf 116553870049308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100949364644900102929432590) (lf 950373883738456132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 8707655929791062081578) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 2886000655) (lf 8855355976573503766558) (lf 2886000655) (lf 2886000655)) (node (lf 974919) (lf 7674611223571009454092) (lf 974919) (lf 974919)) (node (lf 112434676557187076642734132) (lf 134153036005432) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 15033983072))) (node (node (node (lf 5033287691) (lf 13690830876) (lf 5033287691) (lf 5033287691)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1062953975597072404) (lf 1876131) (lf 1876131)) (lf 1720444884563640414)) (node (node (lf 237595) (lf 116561655005256) (lf 237595) (lf 237595)) (node (lf 1044945627757707400) (lf 1728672) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789159081) (lf 7674611236765148987428) (lf 132506789159081) (lf 132506789159081)) (lf 3408193)) (node (node (lf 31339370061861) (lf 1135019264605519900) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412361) (lf 1099008065611399276) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 1062952877561839658) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3482023)) (node (node (lf 12886352040) (lf 9297969753449839362088) (lf 12886352040) (lf 12886352040)) (node (lf 1007709) (lf 1062952875548573708) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 15570796648) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 105564055535644))))))
set_option maxRecDepth 524288 in
private def p27983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19243444f898bf611143384f8787f210bc22f4f858cf63c7c22f4f8387f210bc791845e9bfb135c2988dfc8797039c1e54f8187f6135c3174f15889a3c52775c1011dd5116e1fb838b08b53dfe70e80229efb0f7c1714f7b887e0e7c2324f7989e612447bbc5410c9a19b27bac4af02b13dce07e86411d8b04347628eea9ee33b143d24f6f88ae09d47b7805502513dbe22b82751e523afc08180229edb11141e54f6b8c8a3d927b4c20b04953cee37e87050f4e1d6436387571e76045a7b3c44d0aba07c414386fd0f4e1b1c3d2811707c619fa750c3b11d413d962268f648d9f1c243674f658e9e1d5c3d387590de61e9438282650cfa075c1434f63998e336c1128c909ec3185c30984909da73b4c08b4f5f8dfa1c143d387590d8e1d5c08b840108bd3b3e76787a49ebb185431b4f2b9e561b1a7adc3690af53d66328864f09213d5e1d8844307953d561d883ca9ea70ac41e34f51885a112437e874f0f320a1c23085950cb53d3e38286cd02313d3604b810e9e970ec41e34f498eb21d5a7a3c0ff02193d161378cdc9e8711043384ee189e63b827a0c6c71e7f1e9c79ec6fd050d393626184a91c993cee1eb845e9e73373c69a82171bc13cde2f285f309213cbe30a84550bc217ac3248f2e9dd30ebc7744f35885a3bf2799c7510f3a1e6c798c6430cb13cbe3438f2d8ad215b42484f27889a3c9a795c7a70e9d3bae2268eea9e53115c13a81269e4f117c3a787a71dd71b1c3d28eea9e2711347894eed88763bb278cc4511e313c9670f8f23850a1d5c3ac87049e4313ec31d473b9dde1cea78fc74f1e3b1e9c3d24f1b888e15243394f19887a11a278bc67b0f4a1e9c37e82849e2b157433e4f13885a3b24779879b07aa1e743a8845e9e23114476b4f0f83e20a1a786c2c706013c2e72286589e131e743cd4f07889e040408b4f058f3e1cf41e04f038ea2387a780c7410eb21e8432c4eff8e761c663ce87189dfb190c32c8efb9c8a387a39ec7910e793be621a8ef5875e3bd277bc26f0bde09aa77ac3f10782392470f4ef3889a1904764867b1de31e6c777c79d0f513bb622686411d921e6c3ce86c90f523bae08b83e30cf53ba61e086bf8e7a1e4435f810c9dcf04b40794ee589861a1a771c65908be3916722879a9dc3185422a84eb092219442b486869dbf0ec42f88e4b09213b762f085eb09211b363ac86cc9db7186431b4ed98f3a1af276bc44108d13b563ab87590f253b4e1428ed18d8e3b3e3d386fc9d9b18841254ecb88aa18543444ec98c821962763c6c71d8b1e9c35d4313862610922abc4510aad3b0e30a8ec18bea18da75fc105024d053601c814c9d7b110c15883c89d77021c2bf44d189a613441f74eb98a4a15e275bc6210d113ad6244848d019a084a759c48d0902015c0b34eb189521412757c4a90aa106ee0a081ba9d5b147c0ddc087037539ee73d86d29d57133c2bc40ad81221092054c0a9001602b2754c51f036d3a8e0a18ea29d4f12dc3004ea58992066c73e4ea3819608d47314ea1887a0f2a74fc6190a0218e274ec08d03713a6e14e8329055d1c4e3a687129d331314248453b8b0a14ea165c2cb00453a5e03e80a09d2b0a741dd82ac8a77144429d4e9380f6026a748c4ab0a0d3a3e02583c501d139362ce85068f0f012c726469d8d3a1e1a3b3c7890ecd1aae3cb86aa9d1b12242bc4e8b8b1a1382744c7890ee13a1e14e84a307760aba742c13d009208dc0af46e58f2a1b9233bc6990f0919be33784110ced3a0e02e83ee85830a841604e8180be0fba73fc4c30a0d1e0e26185048e231c443bc87828d2b031c38886950d6a036a73ec05b02cd39ee3cb86e09cc304f473047758d3a1dd236ec7950db939e63b6853c9cef0a8c02e836b099a0b421a9c193027a39dc0ad847708f20d4a73bc0090016059c24081b89ceb1b943ca86ee9ce70a8402684bb057939c6150804d09760afa35bc0db0d331a6435b400582760012727c13b02f6393c002c00504190d4e0b3801303710d361a9840f069939be3b986af8e9a1aba736c6ad1cd71e243874e69827a013425d815a9ccf1dc436ac7890da900d6250803502a1399629480930375398e2df82129cc312e42df8213001a057a2abc43d08cd154e2a984790aad28463d386c6818712cc33640c18182004c06149fb91c624a42ec893c89b727ec26d8a269417284c50885cf1415143604681bd8a3e06f2285c50d08ee142a72fc4511cbb0ec41f74e5b88a211a21b9c45306e5396604380a49caf0ba41f74e558a4a15ea729cabf15820fba728c52703713896712812b020a008a727c4c102c1393615083c5096e0b02725c5230a421092724c75109d31e7439d44e789d211b42734e47886a0efc085873d0f221afa722c79d0ea11cc6183832c8d3f1a7c3984e438266251a71dc451072a38ec20784649c83039c07a43dd87c60f7433d4e3f88a60b1c185838f06dd38f6228839506e70b1c1b94e3b858e11441ca836e9c7311441cd843f08c938de18583489c6b170c109457f8a4a06f22bec57f090215f2719c62104f938c622781010c8a0464717c67b1c5b1b343ac87ae9c57188c2484e2981fe098a713c09103753896081812a9c4712ac281454b84aa0a122a1c5430a961242710c3ed00ea0bfa70fc44907e210a422f4e1d810a02242124e1b826e053270cc043014d) (ReplayFast.packedGroup 6 0x15062a08f929dd7114c16383ee9a3f089c1148d1e85e30bc41f74a358bb228d2767c451087e0e6c2334e8988a20e842354ccb8ea21e6e3ce879b0d7b10ec798445f8876112435e845e8e1f14f4744870e8d7b1d443ce86bd148710ec7a34a278bb2289a393c7590e4d28d61d7843b146928e63a087a08e4711447bd4719858a1cc416f87190e4528de2578506946b196406b8f049453185431b863b0bca3b82513c43b1fe1287e224845e943b173c45fc6431dc51d5e18586c7887e0e441a444dd8c1a190421d85d10c5a1e343ce879b0cb1136e07380f2851704f47ba420189ba136c1458615040223044548ef7117e07e46d9428b918222a41458259119d0a2e46080ff09ba136c3ab8455115222fc0fc828b1dae04bc44882810dfa1e9c3638f0707ae233c33dc4d905110a2e45481f9147e136414586fd0f4e1b1c51f867b135e082413d8da08cf719ec78348bf89ba23323abc8a9117e09641298a43143e07e47f387570eb21c1414348bf83da233c2248fd91f0d1c1e0688f5489b7137446088a909b63f8c1048db30c323bda26dc4dd118222a426d825904a63d3c5238a43143e07e41e58a39086a0a1c37e86ff0f4e1e7477586bd13663d1c097850b81a203ca26dc8c101fe1c1c26e88a909b6142c5238a45148207e426c8f11025e26d43d2ced30cf70f5c144450b889a19147d3867b1486114422081f905163c5c37e83e30f4e3b4c3d289b30cfa04bc2ad8467072a28d226dc8a90a16289c26d8a47148a28a40fc84d907f60a2c37e87010f4e1e44363878f0c5e0f8c78389b5025e332a26dc50b0c8a3e9c78b83e31da626cc09784da8cf7113451f8a3d0c1a07e433d8ecf05051c1e46084dd115222fc12987070796234c22486451eca0f541f8867b146e1e940fc8f3e8e0f112450e8a2303f219147b2828707aa1c1c33d87090f6140861f88f64a00719343258490917f10bc460845909ba22a48108f4f200629140fc828b0dfe1c143ce87590d7a1d5c7a38e1f01a222fa810c4491f0e1d5c3ac870520060a2c0fc8a44a03f1c0438dc7910e35405e27d90089def3bdc31b48bf9fa628ea26ec4dd118222a480b8253201e22fa80bc8c109ba22a40f681ff201e09ac6cf50038c8a3d941ea8f169f931d6c519cf470d8b1c243624a27a02e289226ec8c111521374513901f1f923e0c07f8a3304b228fa519cf83135e192422a8a3320053f267e488cea03f230426e8a27203b192475b4a279152289c7c1c4411f21289e5138f4f947e291c3228f6507aa0fc478b8a3904a60f2c50f4a2784b23f247d38a4089bb230c5138455118222a47a7844108ca233c12c84dd0c42192422a86870b46169c0f68da29e9f22a44608f83119528ce2278571146607b405a8f4ea03317a42fc8f2c944f22a44608f832032289c51482591f4f11347d350199152230480b8fe11122233c227825911a63e9e3228fa6a02f28fc52084dd07f60964802c60d0c8a18bc3c58fc18f4e11347e04f838892406432490051f06289a802c44907ee03fc802860b119e09647c384dd202d401622a84490d0e15c480e874f0eae1e9c3ac86c70e0a3adc7e689b3200a28d280ec3f7085e11247c3845d06fe28d280cd019144e28a480dc3f91ec9406622483f71eca291c7c1c2591f053d9607f842f089219147b2845e8dcf1e2437350179daa18ba80ac74f20271e9c3d290118c8a3c52807c6191ddf17bc31b46f59dde1bd2806c42f0c8a402e07f8f279e4e0f5c1ea8e2ea013186431d50078bde18f2802c0b50231400e3108686a0030fe43228f269fff0e742d84eb788ae09ec75b4ffd8bf219b27fdc6451ff3113433d43bf875e0efa7fbc3f9085e3e163068645089a3e12144c44f05121bf438087a70f221b1c3c7811707c618ba7fac10d19733b6437f44db9152290c0fc84db040232e27a7cf4f05013ba621a8ee89fe718ec26383ee9fe3035c7744fef85520b727f6c0d702193fae110810c9edb171c7b64fe98dd21a5e003874d0d2d3f9e70f8a39079717ec1e5457f828215fa7f2c4a909213db61d88f6c8e831d643a0405d80ba02fa394c7a70e513f8e0fc88cc9fbf11343068fde837b05040de4fe1888211a6228812f08d13f7e2ae859b0cfe3c743bd4fdd880e0ffc0864fd387623f4a7e4c2591f913f6e1d783f501ae175421a83c09ea70ec47a94ebd87623af27ecc75b1f1e0a2a7e4c4491f0e1d5c3ac87051f911df63bf877c9faf111c2a4866c9fab185c2758634878f111c33642b385660f1a7e9c5ed1ed93f460f28c2487970ec422283ca9f9f111c3394fcd84b23f227e5c39706e53f260f682889da7113c7694fc787620f2a7e2c60d0c823c5a7e1cf090dfd38be2268e2e9e2f113478b4fc18f4a19ea7dfc6411f7b17447714fbb87da092a7dcc30b08493ede3ab87590e0a3c3a7dac449085a19047c24fb381ae10d42ea8ee89f631b0c3ac87a09f5f190c7d6c5d10cb13df67be86289c5f38bc08b4f8b8c4211547c54eeb8c8a3baa7d5c0d102193ea61d785cf07813e9e3068f169da33b441444fa586d203027d1cecf050d3e860688f468817104c20581269f3f173c7984f9d81fe3daa7cdc4e90f193e663068ef29dc711241fc842d1dc53e5e3ce86f49f2b0ebc15483bc9f27186c30f84909f2311441d084649f1f1c243834f8d8f5a1cbe3bf872e9f17)) (q (ReplayFast.packedGroup 6 0x1a2434685f321ff130c7ac50fd8d121a347ae863b0ca2193c87dc4c30956124287cc10102313c9e08086451e4d43de022815ea1eb183431650f3896243c628d84908e931d2438982aaa1df140431d50ed84ee3d6434450eb8a62256a874c15b0012059a873c1811b51439638a86daa1c715d42b98490a1c33d547a5866d01ca437e25982bc8e671a1c2ac873306bd437608280b70249436e2ad86411e3a19f286cc0fd022d435e16883eea1ab1e6432a5041877a4104199473188621cc482083bc9f373e6c31450bb8c861bea171c71b21760b8a399c7330d9e0462869c1150d96157c397835ea1a3284408c50cf8ba23812866c4ab1c46120c30050cb896e0ae2864c263218f1be43d150c5861e0d42861cf49143d16f62de8600a18315242a282bca17f11142f68f74a17b020c05250bb80c203da85cc2c706d942de801866c9fe3110c7ab83c90b8e0a9c7f850b58e3e1c6c7f850b381fa0432858c7a1215f3d2423050ad80da03d22a0c5450a8142ae18386faa15313f480350a7808e429625b82be9e9b3d341a850a3858a3d7a850c4fd0c75427e15f84b3069d42763138ccc9c6f0e4c71b4e7988ea39e284dc6150c75426632490978c2a1a1a84ac06101f10c260688a42800f0c24003509389f212427bec71b0e3e3df2304c2c50c11424625d82c0a11f01d407a508d8e5e1d52845c2c70751422628d8550a10f10fc72d50858b8e1af2841c27b024d4206261857aa0ff011c15e507d9472195283dc35920f33e34340507789fa18f283ac62104f6092a839c41f06a141c6310827b0d1d41be39286c0a0db140427c82bca0d71904830c60d20c141a6343855902360d74833c72f0d9541968018424a0c70f8c31650618ab61a0282fc04100760d3282ec44108c9416e02180a48b8b187410885c4a0b3101c7fc456b89220c442b5836c8f371e6c3d4475d8a221254271853d0eba1d9282bc60d0d010b961728eff9dfe0ef282ac08d0afd414e1dd8628a0a31914827c60d1ff141362b2867e8e0f171c3834e4985523922825c60d1f694126162835a8e8f13843a38764a08f010415d4f7d8b9e135c7be50458962153a821c0830155392621485cf1c3e39241de50418e4a1cfa81fc35f1f1a19f23c0c7450f5d1a7e34f8780a07b183481dc6411ff140e625b82bca06f0c2c1b650358882119a304c55f06bd180e304847b0c0539ee70d8e7b03f540ce183835aa06310141ad502f88ba39241e0502d8d2e1d22815c6210d1140a625682bca04f058c1275025810e02aa7f8cff10c51408e21e8464a003013425d815e9fe30f7c16e4fe38ae23e1e32486869ee73bdc3434f5f860e0d6279dc3ed0c753bd602582bc8d231a4404f4edf8aba19fa754c6411e293a6e25682b88d231a443564e478db21abc0514e43807a01041e44e2580b20fba3d3c2b51e951e762f18ede8f2f10d47f8479588763dca3c8c4491ebd1e3e2248f3a8d2b086c34a478988ae38923bfc3af1c8d1de608090008eef10a477a41f383e63f8a0a6c4a702991dbe21d8ec88ed711247c34761827e3aa229dc4950a751d7e0a08ea88eb3127c74d41b7827e06da01ac13700691c260978e428233113c08c44638892118a106c13b04190aae14e82aa855b0a7415642af853a0aba0a5c1370295054609b815086b7112c1ad43c1875e0f021dec3af07790f0e1d783c288c311242304115889e045208dc44f023519f6226867c8d031134340436188960d821afc44b06bd0d66225835886bb112c1ae414f826e053a0a4c13702911be638486f88ddb1c2437647458eb21d12361c7590d851c763ac871c8d231e2434846a58f121a923a3c7970e8d1c363cb870c8da71e5c369475d8f2e1dba392c77f0e491c7e3c8878e8d371e7434d46fb8f4e1c7a379c7a70de50c2637d83088e9b1bec3b547158df61c5239bc74d0e6d1a9e3a686a68de31de437846b58ef21ad223ac79508e91d2e3ca877688eb1d7423a47498ec211d23a3c75f08e910263a584088e8b1d24204471f8e8a102234dc74708110c2638f8308800f1a6c00346938d26001a348c691000d38be3068645020238ba0b0c4c1027304e40b0445b8892116a08bc44f022d1176224845c9fcf3dec24481b51fb3006c1094f5388863d4a33fc44d0cfd0ace22282b29dcb11547724ebf88ae3afa76bc4551dad3a1e01b8e869d3b050474e4e7d827e39f275dc1411d7514360a0850c9cc7050c7314e61846639827c5c4cf1ca939460a08e509c6b050c71a415f827a057a0aec13d02b90ae615082b8857f0a8415f45c5876a1712713c1411c4d033e1db80ce82b304f40ac415b827a056a0abc13d02ad06d60a081b488cf1144233446588a211920b3c13f02cd0f3e1d883ce87930ec41e443cd87620f3218ac2a506290aee15082ba857b0a8415e436f88a60dba235c45108d50b4615182d09ef705040db41b9828206e21b8c45306e10db6229836c86eb114c1ba468f88aa1a3a343c4550d0d1a2e22a868a8427050c109412988ae04a2092c4570249049e22b81268d131154344468d88aa1a32765c6491d953de613b8f8a9d5b05047564ea5827e3a92732c1411cc93dd631b863d1faa184c7bc4f658ca2193c2b68ee11e6e18f2095c45702553d3e16483ee9e7f0c2c1a74f0584f6102a159c3b10bee0aca772c61f1dc93bde2fb85e71e59) (ReplayFast.packedGroup 6 0x1e5a905c45507660a8c904c62107dd3f261c982a1054a3f22903c2a1054a111c2a4835097af2fa45fc81c317ad48160d08e52a4070ecc15192018c320fba8dec2771d9937362f78f5c9a6337346ee82171a6143f68de854d0a3a1a1a83ec43320fa0f021e2c43d079109861e282be84bf0984203825ea12713c4849452189861484248465f8c2a43f232bc65707fe197a8ffc0b5118d3cae2308f2b023147f636787b120993c7e78f867ca1d313240c984af21d12bce0da8f7b00162bca8fdc27f08aa115c13e8b5ca3f305040dc848b0045217e022885e95e711e40ad4af195e62bc257ac08703692bce57a81bf15e5394e2578b57808a056a57bc27f15ed0fa61f483eb16ae394a8fbcb2b039e2d128fac4af034647ce01f815aa3e312042a84b5783a22d5a8f7c5ab041146de1838641236d47b617c8076a3d7144429e51e9807a01da8f3c05702cd479602b8a158992059a504c45308aa2822503c45308aa28542b28a069413157c5044af7a2ca2bda533c3f714cd478e2168f269413157450451e1a28a026a8efc167003212428eec0b50231476e13e824aa3b310ec321900aa3af014403151d58332474e02b84cf02cd45962288457026904e602981388b1b0b6c271414b8936163425f9165029547462c691cf897e138a8d9c45508ae09f25a0c45308aa14945a051078bea46ca699c3f1220d2d0626785808dbf1d3436f4b11899e39f2584cb1116822cac0c18b08965f088c6994b1196222cbc0c38b04962305fc0c68b10a39b00cc1558e6d0139472e0158e1a9ccf12848e38e670a79472625f849b22ca471a7adc51b099e167c7ad51c78062386a8d6c2f51ce5024e26782a1028215fc801800b0122024c8d6842488e311b4238853ca38b01948e1c7150d512a5e2b2867c952304cc0794a8b95222a2c1bf8a96a383088c10c8d06a37f46fc11182191a3146fe691821d1b892a1e1c48a8695130df41c08a88950f0e0c1c58a8695230dec1c28a90a37b146c2a651bb888a17b47a5456f8ade0b341b65065888e41928dcc2f7095a010415f51b381ce3d5c8d983cca0830fcc8204635895212c431a408b8192022c01150b587f6135c85a51b78706156c8db868107aa0f7c22e908d06b146de3d687af0e5e3d241ac83d308b93c8e2178f23143d46d65f58d0b03a236b227cc4f90c7146ce30c863901ea46c602084ad05ee0af28d7c045015546b62228447058146ae25984b70cdd46a66d98d350396300a8cfd19f1a6946668d4919917b2071c5e25199839246628d4cbff1a5e07146bf51a781d203d208ec11d011602ea8d2c01f002202aa42fc4b502b5215642f884507022152817c3f1205d468e0968126a3430e44232519f980607146c2519d82663c428cdc4b902b146660e88cfa9b8701140ab4d9d9c3a416a632cd9d1b52086c10c82171b86319489d8d14818711142fb80c31e95465e07f87969a7f04f40a08d049a07340c69f81c31a252f365e68d3f039e344a8cacd15179e073c6a0519399da072465a51918a4a389e71384249c1736246dc81bf0386070469c8e0b22d230228b5c5251ef5371e038806d0045346e0cf815698d731ac68d8d99037e346268dc1c3038e341a67cc01b01d131ae6b58d57039a33e2633ce1d22d60292620cc6718d6346c1138c4098d708941118c6a98cf371c63382291a2d463e1fa8fb2a31b12d40ac518b808603a2088d1451c3504260848401022146261fc8a1ea30f06bc6c25185888a15142fb866c995706d4655518386ba46061fe845c995706bc655517f885611728bec047208545ee2dc83690b6545e602483cea2ef012402683c89ee71214245857a94ab19cc7b9867094431df42cc4a19944214cc2988a189443295429a8a208807100c1ac51758e3e3e028b9c4b10c0145c622183cea2df400c2de516d8012029a8b5c043008e0f2283dc565058a0c1c83d4e1589ae38527b9c6490a823dca8b4c0452261459e04180bea2cb138c3a686daa2c7122430241038206049a8b0c5d90eed457e87282aa819f040c067515d89c6456e03291598d4e1da28abc3690751455601d80a6a2a70c1c1ae51519cb6104c13c8126a24710fc891462f8e3e18ba8a7c5310c86196a708c2a90b9e38428a6c4890aa1410621882a92081452e2e888bea2931d143d04f018866173c78083c0a28f30546e181cb1a85451636a86aca28714dc32d513da27a45148a18d5aa28b06fc0e58bd8a28707145f5513d9a1644f467d5141837e07346bf513f838e36b289ec1c1178944ee02491398972057a89bc3ff143d44d617683ee898f131c26283eea26738146e7821f1a69446688c845ca26312d40af512f85520efa896ca391d9144ae2ea88e48c5b18b476a845ca253002c0dc51278f3e1972398c2a90e6144961cc8466a2470e7c233512181fe10ec08750b3885e42ca88fc07501ed1bae37587750a7938de2a48e36a23b183488dc6410d7a3bc47fc51199f821d3a88bc6c30ded3c0e76c8f029f93111c2a483488ddb10d47e48e1e84570f043a186ed04553d9630a86891eca1a32881c4412205405680a8e1ea22b011405251138c8228d2888c40f08c9443e2d5863ca21b0104160510b854a1092884c1fd0529441e214845ca20b183471851038c9218547658687051e3d7431d86730bd6178426190f0a20318647ae82770c76))) (q (q (ReplayFast.packedGroup 6 0x24e2506ce5b15fe11ac20883ef07321a1c2b682d092a728344a983f5251a3ba2972c07101c603e2374c4390132043a323cfa90c8e24ca34bc27d19c1191e7d492ab042a4b9407e842f0ed61d3c3a8875b14221bcc76c8f8f1e0e3d1c08c8287021e03ac076802f00f61fb43f881d50d2e099412f86e90c8e0832973c20b04c54b967d4888aa5c719e4670827f022609f2913c101244d2a965528284a5c339bc29e46b7818e1ada96fc23123b54b762fe82b5856a0f3a96dc7450ded4b6679892b98f464ac67c78f0e9f534ac42e784331e621e843a0850b1f514ac695892ab09b6220a958c0f301a24ae476c86ff0d761bcc50880fd256107ce0f9923f116d1ade35b86e8a5af10cc7cf455f818230621afc55f06bd4b5604b87a10d864482940c05b01751cfe154873f2145195619592810ca93d067a08116a5a74a1c2b88399081e10441b683ed0d0d428e1bc90a2a5a302d4837c1f124490cb6837832ca59f0fe434f52b981fa4ae2966c4331f514b2e1f28424a59310cc79852c78f1e3c3a962c6431f86196295fc43f257d4b0e285810ca58307c447052bf8722119a95dc0d11dd116f6301841f082216f415a92baa57b107c2088f53056216f495dc4b106914ae621d810c8d3f10b450f462d87f218b21afc59b0d3e0d7a95bc4251c960c527d6c5d104aa0a14380871f20c63eb42008ed2a0c70f5c8314aa5954a3b4a95ac36507dd18be1f1862e9d4f0f247538f54a5673ec40874aa58e020f5c55252b18c860464957c287255b075413252ab84fe09b466e52a987ea175407e8796a0670dec81949ff84b209544ff462b84ae18aa39fc73f254f0fd421883bc9e9f188c7a752a59c8603d23d2c1f909b209643d252a388aa188472e82eb01e94a8605a835aa53f10dc798529d8bf217a4248529b84aa040494d83d71da54a6e08082550a963b4c5528700a5330e6481150058c1a04043229005209e1ea43d58f970e3e18a410d8262a52f02d4399529584aa3e9a949c3871fdd3b467688118a5230e54232462b89b218aa552c71f20c52976298853511a129665528a5914b94a3e163839505f90b2e15182caa51b22cc2e788baa51712cc25482faa5131aac351528787321192942cf2d0d0d4a0e3108686a5030a9c2e3921a8a0712a4281527f860e18c2845c437211549f62e78658a48717dc7aa47818c8a1e04828411586fa02d408a906724851cfe397873ea19343247984aa594b21754552527b88fa1214282527988fa12142815277898e140a90cc4850546122c1529218a4eb479c07b5273810649c292fc19f24bd49c602a80baa4df093c124861d04254246026909083570aec15c8e73008212b40d5526d8b3e1a1a935c3070c621ea2934d1ab0571499e024815ca4cb020c05d514d8196084a5c3cea120720f12503c2f51c860af21fec47b22990cce5038b86865f0cbc1fe8332a0530bcc814526389763a127d4c3f51f51435618f90d48c0311e42448600a2e715348b9502b84ee40aa930c479091217fa92fc4b916ad497610b8c68a4b7188434650d58c8642ec86a524d8b7e49322a6c47b0912153285dc44f217549661bd917ea4af12e40ae431d863a1ea292ac4b10bfd494e3248672a4a3114c1638e5ca287058c011508b8c86450a17fc2ff21160c0a927c05700ed0c7678484e9086e0fd42e783bd063a18c2926c4b90c01492e1b88375058e0eb252cc5cf0ba2296218ec31d0ca9458e23c9162a49304f411f5247870a240a922c1af04c903c672180f0850707c42af82830b361df43814fad850a3b4c37f84071e123eb2921c55f22a5453e21b914f1f873f0c14352418012002c05d4f0d872a3c323d2c1010f4948fe0fc81f7115148f62e8923b8a62195a528c4ed09ea3d62525ca510ba2173c5254a5194a2175453d5239837211e40af4dbd85460ecc1f74d8d8a6a16626b0ceb1095247c2681cd031ac207340df8d8c9ac336f40e38d60a46f11e42408508a46b050c09f824c9bcf37b463a83bb1bcd48ce18082fd095a0b0277fc055007601da404c38906fa246a318c3af08621a6a16ec8091016008a035ceff05b901a6034800100d518ae31583d50c6148c678e9050a177040485d4c7387ea31ca897c431225d477e09f91de8297060c0a54e6783a2399a917c437229d39261fb8e489413147c2a84a079412281a545ca8715152a261c18a88a05f10a48174b2f844e2cba89fc1bf227d3bb607e8eec906b115441a522d84d220b2130c4b704c1468621f91a0a35f021c8d74d1b807e346a915c08d0369053609b814c8eb300cc3ac45c18b821224241857b0b861a3a8a8c13122a144ee11e913aa453397c81183671cee13341d0857aa43b0fd490e5103a2063c42913c2630dee3e5c36687a9242548967a081188c3f04cc78c461b8c3e186c7ac92239e5a1a2a910ca11089e190c783810107b61bea90fc0751c81016602c82eb05a148765138407146920d61d982a30c2a0fba416c5ef0cdd2096412882d10a614d44354831a43a20c42e78834a43b17542e8885c9e030fac212482987e23c02412c8250a6214dc414482590a214cc41246c785420a94363521b887a3d2a83ec2a1091e11f41e48f4b01ce1802639c5cf20f9311e6208c73042e311a90cc57906e9485e0cf815aa42b0a8415182fea4270404908cff9241f0f8c08b520d87e6) (ReplayFast.packedGroup 6 0x41663eb87d321363d742558f79220243b424186069f0b190c8644f5181ee03cc30a86491eba425c80485e10bd63a8c2618491049a06747594f15924a24ac3208f511e3a3c523c7c3f91f090f7637e83dd0f1e3c741ea90588f2315743c844c58ce218f431b84c520051be67008d35038e3612367c4410e4611941bb839912324a844644409860e10e407e844f08121a6c36786f90e5643e413281e321454a8648683071f0623fc162888301fa1ba435d872925414f0604c8c02a77f1e4479e53bd9c864c129ddc43d1c862e1a9dcc5f326eb12a431e474986f645fc9ba874e853b0a743a4468d8c2a1a329dbc4c91cf91c4661c8cdb044e331a2c3c4a30b0d177e19182d705550ae617982b88b0f0eec74a87110bbd0e362c3835707194ed62d58eb0a76702940428124a763191c44453af8026002c03b53ad8b1247aa9d5c58723d54ea606380da841b16ec1064ce199ba33841468cbca74f1a2c284c42302550b2e256850880df0b2c011806f05f94e9613a91a3025a022a9d1c1331cb519de0808f408bbb031c1dd85bb01b619dc2ee4c6d98da088c10e8dc898db31d410b8c6c998b087466253a1973a0b646fb539f86220dd29cec015003602fa7b9c4cf01823dcc2be857b1d6e11e47ac539b8192041a9ccc3291ccd25e6214842b085e25e23c6c5d10f193cae07e8f2a88e71b74372813908e608329cbc49905b201a48e182aaa72b04b4670408b81ee03cc02a803d01154e4e01f84af02b94e461db83b101d14e3e00880e901e503c607280f0a4cf08f4933538d80a24e2e0138064a713125426082db0b22138a8dac00b017d2f168da8bc49ed31d3c3798f6904c53f0632080fd1e820a1c1f18fc0a70f0fe4231538588763b647848a4325ee3cc29c1c6bb0f32290c35e92f781a24bda9c0c275052d332e6658e1e89e7185c30984911dba13ca9bfc01302cd4df6116936f0426006c91c537b8306471a690cd091a4205dc6794c439886088469251b5a6f646d40e58bfea6f707440e68bea978b34bc5e291b4a6f3134486b4f438c923d0a293c5271ef54dde09680f6a6eb112c21590aaa6e73e8c8284c87990e37b41118d42a0f30ec41da86069f1b1404786c0751e1919fe31081b90a4e1a1a1b0c67f1f1a0d82202c11b02320f841f18405080e41e41b05371825e04a29b7c00d001606e42448212a6db009c24a832926d70b64155536981fa3d029b3c615214128d61f98a34a6cb0f54779536380ae06640b35361825a03dc0398f6ea6bf10bc50f535d8c3248d227bc4f709de3d6298dc11b02320f5c98d535b802e007405d512f885a4c923d3c5f10f4d43861f9912e85c70fec1714ff187f63fc2633c3b118cd3df61f98f7c9683111487040939682024a632c21518c94d661bc907a85cb0fcc17250ed8c4243b238cc3790e314d5e2db833b0b6514ae186852a9e6710b4799869ea6ab08cc9a9c5bf0c0d4d462f68edaa69f040478e8a110c8a4842940c4cf1d71483e0469280a26f066c103435d816a0d727e0cfc10df91e465088f1d0cfa19fc203920e87bb1bf438287911e3a3d2489b83dc978b073c5e2534d8c2e18ea9a5c04902bd4d26277863a856b44e415a815ea68f0a941508350a11b190432d435ba11a0d6a27ccf3709f10dbe00c801f054602ec1b744f389e618f2818c11b02320f84818479387f21e4a524cfaf14914d162168faea68702d448c510b8766442a9a0c1e9050d4cde99b88e8a67f0c34266857aa67b0d441a6830b07554cee6828d4103922f3a99cc37f11d94cde1c588f2a66b10b47645333876a1812998c71b0e3e3fc2997ce2500ed49260a19248a65b23dc1e588eea65701bc07a532986160dc2993ce450cb54b2e18592cb06e94c9632193238a66196a7dcc4531f710ade15b83c8a64302d4490531f9d7a3a8c7a9531d8e1a1d928c1c30b071e42e28c0c6cb14221cbc3a7918106b50d76343855923060464200840508ba42341ae531b8802117298cc62104ee1a328c1c6cb14221cbc3a79182a62b4c543d44f9b9f360f027efc1ef1fbd0b3616683ee9dab117476a862aa62f192478d50198c923f5c80c8686a1eb171c87a461b8c361a221afc1eb06bd4c567cb8264858312cc16053139e2e4bec1424f6781fa3d9a957c0fd20a2191471887a90f623e5c7c792ae9c473b942818e230cd909860258260a62307dc143530f83a232ea986c78f050d28361c584628f271e2c5068792a61712ec15f530983d2259a983cfa101e54c161e490391ea918be3178284a607430c382462f9da618bc380530183be32d297fc3f90dfa1c14506cf1d1e92283297ec143027e094297dc6ff1db23f7297cc5fb1d414bde2e38ea0a5eb3b6421c810ca05b035481652f389b207e42cd52f1a1c61a3a91eca111e0d3f5e3248fd68f1b18ac3c68f0924794bbe25984b11e950d7e16280b506bd434e1c082c5016a434a976c43b0a6e1ba47d8865aa2a70dec05a9152a5d712042a752e98f561c7c31452e3a07a1cec9664d598a5a2f5c0e481cf1ab1427e1438cb9021d3dc682884351ee23d1a0a7c02b029d191e97186469f5324ac48382a91229283689b904e92a7427c1a546479f52250466881010c8e3ea495584db01e603444a98101050e1bfc76c888b021a10d4495495381e6034407b84db0c4209648fd8953223e01b4506928d83e2)) (q (ReplayFast.packedGroup 6 0x93c07b80f303eb015c8f441f383e6230445581f511e5270e4f389c2906748b44e24831906220ca4f3d2e913ea17644f352e98ba217544f452e79eb24bc291ece6d014148b62e789bca41311549044a4b9496322a67bc1c919ed44ae23b92ea9497328c0e28bb093f727ec895800690b7292c5418a790bb2293a0a7c4a5029d20ce42d88330bb221ba52cca591556296c2ec8aa2a257173c895522181fa190478b83e31da5480607b80f3007a18642288e5b21423a24206932ea2834bfc143513f8a4e45ac3435085a4021412697cd2f228244fc6ad4d2f9a1634bc0e18cfa9473173c35e8a39259941666f08d3502da35526efc60d25d2414268fce050c4e37fa637cc6f1a3e377a825c1a105153fb613b86211d9a38d43444e758c7612ac7ae4acd87ae48f435d4ac9886a3fb2496c61508ae04bc72d840d0822104c1f790971cee0492495c12f08d524a609080c0924f097473a820c924b00a424b82d907760ab448cd31d09c9243625081d1238d23be3948f1d1ebe23261ef8680913b1864125488388764c8a3ebc0f301ee00f407447d38c0e18e21afc0990a6e2ffa093d0111de248ba003c8c920962494093800711de1f5c3e9835f1252220c07f889d1256190c21d89191cb611ac21f890d0152422c29b80990f322b345648c130df6154c18390849233001c477904b0266249244ec44104d248b42f793b909890d7e8258925000e23bc099835f113a24aa47fc0a92781227600388ef024e09a466e435f919224b444e9059121a412c4928ecf11fe448c49384d7087e119c1bb839106be246282cc1011192190c9768882925b2324321904b124a001c4779151125a220c07f843b20b24bb44865059a09624948918927264a1e6478e906b257e2462825d059209624b4003827711dd4166441800711de412c4968f79125610b432180ff20b224a41fc8a1f0e9e3b3437992e6a0974884825534587ee0e148458e459c8a45fa6d4c5c71db5049e0938da91105413e32292269f7f18642288edb02662a449d1846b0c7603dc751840d226a12ac263824d033a141a46ec0151cc5049e4948127113a23747df9371125a41443d48f09268a413a9b8c00711de23744948fbf02023de413b8ecd1256082c21685d11f093efe49488dd124a001c4778fbf125a4da6815934388224e8a7dfc925000e23bc8ce892b0ba2183488d8882824f001c47787d70fa609d47df812712493efe82788dd26863efc4965343800e23bc7bc914b1255413e827892a9b5348846d4889ca60709dc6f94da9a09e24ac321800711de4164496900d124a04cc2358da90f523aa454b8927210b0e6448c4da99e1218646d4504f800e23bc84289291ef224b4322904f0f523e5c44188c9255b03fc9225221800e23bc3eb87d32191421600388ef20b21f5c3e99085219309d4861d3a5025a04a2842c00711de4674492892d2097227480688829dc3190c9224da9a10a18da459c6431c510d9e6f2828d1b51001e1b3904b0e9e28448618927000e24b480e8621113a3f8c9a190f8800f3b8400389250f1e22cc49450c39f6e412e7708007124a287c1fc83f7125223fc30c8f21124e4324459892c9dc3001c492842f110522ce30c88b3000e2494441842f050e1bf43828f1d1e92287c1ea83f71dbe23fc7908926916707c40f68927214222ca1b3c367125a24ac00389251e2a3b844944f1587f2412a770c007124a24ac1b3892d1e26171c78a8927085a186431c84fd09f622cc47f81ed07ee1f4698182868d9f0f54861436786ce249c003892512561b3c4948fb7259d1b3e3e883678fae1f4c1b3889d0d9e3adc32787d59dc24022367c929000e2494441876b12560d9c44e864301fe188413d8f6886cf001c13f811306ce24a409a864686cf001c089827f278a15c40608919016a04d460c400786ce22743ea892d269e1bf4003892b11924c4436789268fab001c495844106ce227408086211f0e15643ea892908ca1b3c1bb892703e23c3c96892250e062464057877d1c76166c26b88fe8fab0d9c44e86cf0fa3432449340078c860d9c44e81010fa21f544418007124e1c8c48692ed1191090e35e80d10416171c121508394221bcc782d2ad21f1001e21d8643020207c478792d126d2489484f86fd0dfe03ac076807b0de6488476c8f0904ca1464521922f005e001a1b8c39126510d9e09783671e2224aa1b3c88306e224a432180ff00ba24b482887a91f2e09940d788c8824f04bc093937080bb04bc228862104f6420c78293711d7e107423383ef06ce01721b8c3711fc224aa1b8d3c7125a19142268619279e1ea433e8ff90ab20f6480889270e4618ec31b93c9121a220c27e84eb0b8e1e6421b80ff1f0a1bec1058305060e093448c83991cfa0dc29e7c6191e124f229e6d01125634ac43d853c98c6e171c9e453cb80be059a9e4d3c7125a1dbc44153c78fae1f4c13d865ea78b1f5c3e993c3a1363b843279096824f022c09352b98b8e3d72864d0c911ba3734495888308763d742e38f3120b24ae447750c9a0b2220c3eb87d30c2a085486486491f0e3d7475b8f510bc217ac44e80ff026a438c82e891906ee02d439983e1058a045447f8e3912194a861368de0a1933d7486484ab201143262e3905911de220c495843b0c2a11543039079090616fc1f7824d00be059c9b392d9124d) (ReplayFast.packedGroup 6 0x39a40b480db05a614b415f8c9b0326065c9f98ca3195e4fc42c986271952139c742876918661a9c0148b8c857f1a64644804d0976057c10a8e6902d2036c1698053057e30cc01480670d420d0c652822d19510d0e0638472857f1a6464484bb0d29036e34c8c890eb22e4406d834302d2064c64d85dd057e32b234ace8519510afe02684bb02be1a5415f8e730d3b110c7e34695842a013425d82bf077209841198c33194a00a406393a908e61aca2eec0db0d3232241a181a1195e064c64d84c10eb212540b4852d19522e4416c802d054e329c15a8025196603e4313804922b613945d787650bb71c3415642b5846e08e46198cb3056a3a521a1c69919120d0c0248157046e32a21a1c75901f10ad611c8cb3077608b46528695194d036e3ac8699191214b49f993f1008a32a406d8157046e03e206dc699191214b49f993f1008a328c65493f5196612743ac8b9102d2036c7428237095e12ec6578cad05b2164c15687130ed2502c27342ad805a0b64156936b07720c5c074801b1c31036e0b48699191214b49f993f1008a32a49fa8cb3093a1d645c88c33005217746568e7326160d0c1dc82b5042a08b46528ca7018e16ec06d86b30d7211cc34e8c9b0bb6065ca0145dd805205a434c8c890a5a4fcc9f8804519524fd465983bb0bba1c543548ca70d2a2e3465282d9045a32bc25790f68bbb00a434c8c890a5a4fcc9f8804519524fd4659849d1d2a3a1c16c8537195e12bc0af8215045a177465247598d323224296803f0eb24fcc65193f119522e540ca8c9b03b21e125cac03f27ea32cc7348157195a08b411b8ca51866329c01b83bb0d2a3a1c18b93f68eb31a64644803f0a5a346c86f819f097212ec6598cad172a18045d7822d046e1d625d6c01301492e569d780a4971b019c0288785a17a305a34cc1c7196900968cd84b9227243dc0b48025009a00fc34c93f30f0a412c0c98b8d24c6339c64f84c100a6019c3508b938dba04e25c6c1c9195a32bc64d82d926da014c8e2469982d24fc45dc8bb5171a412c0c9849f176e2eb416c84c100a6019c35186a90e1a1d34155853509c51806a048bb2892716ac75740dd99aa18049fe869928121e1401f91f5033e346c86f93f51cd2085411b822d092603740e48cb3195a1d666198ca5194e0eec01986950eb103766718ceb1876330c666909d006603723c2cb9303922e4234cc60127fa12d486f8b9481bb0eec2dd80c70d2a176c157878501321a6406e50df807e485a836c04121bd18063008cd5996a071464c4cd39222026444346df995207146484601a7fa41b484886010c4a443ca048cd3096a4254024913b02b6336c0b481930342128c64e86df19a9443e8c9860120da42449fe915b221e4fe431e85ab209606848f782690aa54fe625a8667047215542448606a21f07243129091004e338c9fc82392096466c673926302d2064c24c910ea7f3072461d909119c64fe46755193a0da42449fe8ca9212a456e89d8e85046e124c25a915a8dbf130416c86de8c03464c25a906d21220184300940519a63a1407c5405a7fa464ca0284b5212a0124a038e8502b6336c66a81690326128c16c8c9d09821b7e09c86df09c950162d581a11ac1456e82580270092501c0ab8169032624640e48ce724c6443e64f84c100a6456c2724919996232bc6568c9b26da0b642608918a0db41b488791930c0312e466e82390c01443e9fe85f520964022300c6670c021552836d3fd280a443ca049401281a0f34734804d20da18f2a06c4b50092056c0d0863ca21f50148879400a4c7339c16c8ce2a21f4ff493184452326443c2a952639eaa498c7a55405a7fa5014a03c049280e5034a0484b502b606846638cd50c4e336aa06ce85095e12d484e54078392501c6598e85095e502c6575405a80a4ff2a05c627194d4276675909d19cd502666b9407839232a2a02d3ed034233a66778ce90c4e3342a01c627195d5006489809911114ffe9ff8baf037e2eaa9ffc1cb038232229fec0a9177632f40e08cb4a7f712242aa53f98776001a9fbd3f301524fc29fac23922714fce9f981cf0392328a9f9ccb1038232ea9f8cbb11772070c5d753ef99723c3a9f6ce6907994fae0978f18a7d3039c75053e7a70a1bfa888c395222242e2909c7a90d92191490950318e561b248184f6981fe3da29f2c61921dd4396872814ca7c7016c05f5179809a45e2748c61920123a4431b53e18c42093a79ed34f1e7940fe2b2903e86c31594162830706c12dd62c4859316e93f7607e8f41050e0f8c37e86ff1e3a3b647ee8ff8a7bf192c2e253dd88723d1a9edc5f51ead4f6600980a6a7af10fc1c8834a9f633ec43b750b7888211942f691bb1fa6039431b863d0c2e40a4256833b216d4f5650890d8a7a704349e8c6bb1db23c743a88ff907aa287a9e7c0fd021e1aec5088f1d279343641f1903a8e630fec2e78730a78f17d47e353c5807e03e29e0c6451ff64ee63d48f9725594b2632183af0b9e1d143d092c88fa711dc26187d2a74b0da42be52678972499a9b8c143027e09229b5c49926d54d4e22182b106914c8e7018d8525ff07846aa49278436249a978c4330b9e3e62975c619201218dc2559352a5d3037c0794e279cca147c71349e7842e37524dec017003a02fa419c9e7106526e64dc82a9137948b61da8212938b)))) (q (q (q (ReplayFast.packedGroup 6 0x17fc15087c91c221fca403c37f0c3e46744038843109a214c07f83fb0b9e4aec548837e8bf721642e7886a879b0e0c3f1437f908a0dfc3e783cd0bf61edc07f87df2416112c3fd8e390c8a414493587cc8bf7001c1e685810bf634943ef45fb8f8e211415084451e9617ec8b692950f7d0f3642282a1108e1edc3b5842f0ea23b647a380d1079a427400343cd885e1dac3a88ed91e8e0344784800705420f342e386bd0fe5211e422842907660a8c3c792090ff521162c087ea903b10ec52188018d8a1e8c798437fa4160dfa2bbc64308960c1c656437f86fe1f8c3e385810f9e15dc43892b1221515de245837f090a15dc2c092790f9e1fec2ad8e150f91118e6a08c13038a363a1bfc5810f9e0dfc3e4880110221c8c403881d08c6205a40ec7231882201c692881510220a84247847d101617fc70848018fd6200440e8c411a4a10e418380ff0896001c96487f2903b1c8c3e648018e461fac3e687fb08c719146ae437f8b021f3c1bf8801108a211c07f876b0e9e284423191dd1039118e4228847085e1e3c425876b0c42407413d88490c863da21bfc7cf0fbe0fdc1bf87b701fe118c8b6d20b0ff5118e92c874f1e3a19147fc83d90e910dfe3e687cf0b021f1c3ef837f08c61eda8a4c2a10fd61fcc45f8a1d0b8e45c4003446381fe10bc1fb84630ea23b640878097240e3d1c06887530fd61fcc79188bf143a189c9988006a23336146d981c31c01434e221907ca13b11141e450298c1a19141fc91189abb18349ac4d0d8c8a18342b2868099fb0f1489d921a988f04048694c4384f64e9a620c4550c9211047f085dc8a1309ec2848eb6984302d40d78c2096df0b141bf91809647311c620821b043e310a56dc54f069921566ae8d0d19fa07045e34581a13a1f1c6de87cf09160ecc151801f090a00648a492092406186481490a1017a06e42c08b2307562b6c42a837f0706240a591c0750a02485256dcb6f15b6078c591515b803e006409680bf025145268a4848b091e121423e861923be093a8a4d149051e2d549015149891e00842428019240618640798167049a084c1178b54a21f18640799275171a3b6a886c61f000d442e322855b0cf9215e15088632376215a87fc27b1d9536f630c8dbca14717d4673509da3f6480a82bc0d10791349621e907c988f31046238219043a34926dec4511b7941160d19392a053186422b8dbc9feb0fcc5134d5d9fea072c0e28d5c9feb2fb40df8bda9f4711147a54f458132245a78fc049046e055a0a7c225029d3b4e25c93549c5716fc731824f004238aa757c22d24713a5609092709967112c18386fb19653a1e041916d22cd3a06074800923691e6e81e85cf0f35393e15091ba9c6f1a7c1ea903a994f46fc6384c8983e2329a3d6c7ad0e5e428a1b0c8d106c2234c71b84410c923adc22885dd0c423de4232926d0ce632241354e37919a3de446081f10882192475b92831c6e2242711c6491c4538de23282051f4a2cc4612920906ca47fa6d1c0ff1e1e03447fa4403858a0e042ad840320ad05b60b68da29b7717a49ef48c38c1a0954989436191a211046dd860d1c6e3e0c7f084650e460e6444888c3118a231c8ff83609c6f467446088cd03e24dca6ddc8d1119e467446084511e2241749ae92030c3204bc31d90b70c6e38dc7c18d4f073e16bc454820112b6432c0f6895f12b20aa46dd4e37918222444668f6710ed351e2ae8d469b8315f46e04e2184d24e026a7c6192141351e3228ca699d7002c0af4ce781ce0f32672c0e727b5338e78f8e1e99ab0aa415d8ce4999b03f47694a5d91863334767919d1d122972666cf111e89330e978800699671c841984caf8b8e3f1a656d149245d329e7d1867c94bb154c46688c514ba33b2652c39908d512de7c883a109f63c8421e863d07da12da651c27b24b50aee15d904701f1327e21f93a2993745dc89c4c89888211943248f8724da15a42b6866d246a4a7261dc13f027a069a25bc2fb060212dc8864c339d024de2035c3f305520de4162806a982f408c750921b095a012c81482f3073e141a5dbc0fd21663b1c08b4baf849a2e560ce91e49723111c71b4b8d9d460932275c61709d618ea52ac2392335249671080750f0e03d248cc4830c46084c1254785822a0df41f087328eb300b49b546b984ee093a27bc61509ee18ea359cd4f0306351a34cc6150d1a43fc34446959a92308c0ef8d5a8577012c15d45dd803e0084083910a8bb7466c8bc815689cf0e7c81144e5888a192452a44738742408a1a1d2870ae20afe2089096856b12a42ce854e81b7146c2d0904480cf146c2d08550805300a40334025835e329c15f8cad093e036c16986991912009465482b5055b055c01f80f6804b32a40b482bf195a127c06d82d30d32322429682b5055a00948258d1b032632cc6578b911936189c260891909ca24945d78765186601142ed42ad8d32322415f8cad093e036c16982b502d214b49f98ca327e201149fa8cb321ee12bc65785930c4e139c3b2870d068630cc156807517210d0e01b8e94856b0ad411b803718650afe06d82d30d32322425d804d1cd2057c0b48215194e0afc5c891f521be06546578ca3193612542c984c109c632a43b193f5045a1b743728cb3194a16ec72742bf994e1a64644804d057e32cc9fa8ca8857f1a64644804d0976) (ReplayFast.packedGroup 6 0x2d0c0638497047e1d8c372820c828b02543af8b2482772abc58e809708320ec4206852d039e04ec8488e71069e2dd4690413b839e14b4557823907ce18e41da8095164a4df401a8b1d012e106420683511562051419483b316ca2d8459a8b67167a144425f8495027616ec313882b0e8d051645483e70c7205141d88a2b145e2b5c5598b8316ee2d9c2c484bf0eba0b6455c819503b62c02559c62715692ac604b840d08320d441f3863915ce2c7c5768ae30c4e28ba557d1f501e90ece194858916c900d601a816b02e62c1c01a817702ea05cc55991f5167d00d601a8b2082a3162428883290a7900d60b48b1d012a2c9410a83b102a200bc5588acf276e13241d98b1315c205fc0c08aaf23722d0c01a8ab70db22b745b286af00f60ca404f4ab7876246e410a84a1006a162428886db0eea14f41948b3c955f2abc55b4ae182d24edc58b8ad183ba2b421d9c141076a0ecc5a34acf95622b3c0bf8183167d2b3e587818d160d2ac6558815301e92abe0ee8aae95631324558818b031e2cfa55ac3bb16c12ac62648ab1156a06345594ab182d211dc8f94151963a02545928141042a0ecc1db8aeb02a22b842648ae7031e2ac401f8057004602345674ae1842a02545928151163a2bac0b481531562063c57393b7159f0774567415182d205041da83b307622bfc57081cb030606045738ab1276e13248dc8acf15ca01ec25381510db21abc04f8b1f168f147c7f24b3b899e059c009857e963f2ba41948ae4963b02548b58b24834f0ed41d990fa82db069c0b688a8812b02540e98b5b048e2c8257fc031005e2b8257dc4950a792b7e1928b62812b025459d4ad7968e0eec59e423f897e06343138e8a812b082c1f3824b15fe075404a8ade835b0ed41d990f2812b02540a2820b047e0a3c20d812118de0a3c090840d1c2a04d204acb1903ae025458f4153832a479a04ac13d035a025c20e841907660edc0ea8ad715f6025456e84cf163a054c8a14b1da3ce03d257dc20b07ce092c20d8b1d15f60a3c0908c6e95af2d3458e8ad6963f082c1f3824c963b2c440ca80f496032c7458f823916013f2638987730ed211c42714f9ba63a138a7cac49b02e213042714dad895216a42834d738a3615ea028c05100c927f631389fc9ab306648f24d0180864e4239ac3230e6913fe16b8325115e13fc47d4ba183862f647428ba097d736b45f581c91ab52f5e6ac8bd7038235ca5f1cd591b492f2e5e581cb039e07046804bcb977a2f2c0df8be2977b070c0e68bbc9627072c0e78b129ee739cc9338f4a93cf08944f34b5f86522d7a795c47708f215e25b1c32716c502ee00c801f01753ad61f98f949d5f03f49124c6fa50609f2597cc6f165e31141128c7a9ceb048449482911cea04d4969827c9d33417409a4e95a67a0eb273ac291040938567d284648e6b177c16b8e6b0e6a0e32709c61d1d3138460f8892e9abb0b544234a4ba7fe292a6a5d0e3213134861ce88cc9a1f0d84466853111893436041836927c5161e2d39156806f00dc2c34cf5805a4e5a679c13f1ee533c65069018908f00e44234cef804e475a656c43b211931060468e9480d710c40354c0f8c4244fa2efc49f0bbd2eae30a8e7496d3072c9bd42af894e0aba0a7c185029d2bf656d8eae856b146c15a4adb845a4dba1b7c2a506dd191e329864694ab48641bf47a788861e9a363c6c706fd28367e4837e90e30fd47cd486d88a64b2a435c0e725450dbe1b7837e90bb0fdc50642af80720aba42cc617099218ea429c101085a4c32428c26911cd213601d90bc909700ec72c484994aa4fb2423c4a722be0532421c4a11c35203e40791451219203e0188327013d033611880cd1cc5201e75a8e4a8ffb07340e78baa856f110c15b47f3874e421c1d546b39a46073c5e1416d8d6605b4690817302f6343a359c7f30d6605fc0c38d4a8fe733cc678818d19e905b60b5817102d91f3e22382708f9b0dec48e415982b2055c23c91288f9312848e547bb81fe4bb2082c10503691d266078e1303a234f2396c42f1e55100e39687ab080517ee7a5823d0791160607e81188aef10ac8db43cda3ce093a1bfc5810fd60dfc3e787bb0aee0fe41e6880f070617ec40a842d08ba1d4478493250ff917ee1c185fb0e9e4e1a2fdcf1d0bf63de440b43cd8e9215dc21787cf0f760fe41e6838308ba1d4476c80ff08b216043e483a9021a03448a447c9885e0fe422e87511e123b6407f87c908fa0a84245810f012e2b6a3e4c7f3245e1f323a4c37f1ef21f3c2bb83cd085e0fe41c1845d0e9e3c742fd87fa85fb0a8415182fb05fa01d493d45fb8c8a41821e6c577085e1f3c1bf87bb07f217ec3a487af1e920f3422e47499ef2343443645fb8f761f3c2bb858110d61d2442885fb10d51d261fc82a124b21d243a845fba1a6287442c45778fbe1eec1bf8581091e11f42bb919d1a4a17ec403457786fe16043e787c90aed202e06885c7103915de8ce8d251016217407f843b233a217409993a3087e2bf42bb884c8f930dfc8ce87f30772123c2c0847d06fe46742ff85cf0f91201e2ff87c9826633ba3a4cf091db210bc07f864322421d2432d832916d11eee3e48843100e1eea422c2792345210e3db87df085e1de48b6480786fe09d48ad47c986fe04cc30f91231d12201c003837f0c3e4674247858108fa)) (q (ReplayFast.packedGroup 6 0xc24753452194261a0a24bc74708224e8c3de852111be03fc324841b144e1b3c52d8497259d289e1c5838311ae236c16392088a4320d429047478e8e284e41a8aae8e8f1d1c341c411274624c432786490822237c341921d1d4e001a3a3c41101fe10ec327864908c21d4476c8f09021a3cc40688ea713f51b3e07f8a59117e296c41d8aa28d07193c184d14d1d99031e18480c70f86115490186830e8e1b3a41dc3f1144d20060b2824e861318fc32480c7048e19fc184883b0c9e1044753914d100120ee42d883b149e22fc526483b9076465c1f883f514f920ee53b8fbd14f1200620886490c9e031c123867f04da0c24905862101fe10ec20d84551d4e03440868ed90ea228bc524883b1002171c5098f4a9003091c33f8649087603fc208864f1d4e0344400810c949310ec07f84110c92193c75380d1021a3b643a88a2f0d8a1e8c7d74a139426134489984bb1eb128be52792cf14990c26324826d0cfe091c063841114ca119446a830907360e4451784110c92193c20d84550c4229ea517c85b145d0c26479864f0c92104418485311c0223d48b990ce861310ec5378a49243a1e8453486c3061129265248a6e94cb1924136867f048e031c46a841108ca0ddc391846925a63e4444a80ff087618fc2278a6511da0c1c06080b515aa1a6c8184a658c9e192420d841108aa29947fa862114d229ee6198a139d4e4534126479d85460dfc05d857106e91b9650993188cff21e43ce82770c421e741258e35002a192453d84110c9e19fc753860327c209c43724a7b906a29ec557d35d0a4129ee13b879d818e21ea341c6150c92115497586830d9d1a3697784ad0b651486327868d21362eac29042478c92091c44546e5a632133c14a8b2f0326059a123c649018e091c98c88f6895b12b42558f4a8d07108c20886370c76130c3ce42478c9e1924211841108aa091c7ae909b1756130c303883526ba1e72123c2470dca1a0a509d3e11fda3b3414c80cb12a3475407c46838c9224cc3248683000e0fc44a846838d061a143278649082219fc75346e58d061a1412380c70c9e192420893430dca19fc7538a7b01ae180c136885b18f5254607f893d1f66001a3eac00d00ed091e32488e4818f192412380c711c9125e24b87508d6f3f0c32d40c7848e21e44a8824711c610ec123863f0faa3b647cb8f0911663e7c32c8f47224200be063802f0d6e08323eac64904fe09b437f87d5050d2546324827f04da25446f945bb83ca3552123c64904fe09b412385bb12a31a1441145bb8b7631dc4a88df113ff089c6ed49518c9e194420d84551bb6088c10c8d291b9604f425c8e2b2406134424845bb8c9e45346e58ddb0436085c6f8913b1a51091e123864904fe09b42dd83b90bb228ba2ddc5bb048e192413f826d0c9e10446f0825313fe261c4a886211d4e453412687d51e72064c6d949ff9bc2192431f843b13fe19643d086c3142628be3018e049427193c324841106130c2475349ff844e086c415ca43222e22ca411c45526ba480c36747078e0e18e2410c63901ea1c1e8228b2e8dcb188497e865f88aa480c32f467fa29a092a24bc43b0c7e104476c8f09021a1c1c32c4247892e1a1412344978c9209fc1368de10faa1b9432786511b56125c341824f1d9a064c8a68d29044631da24bcdab1bde125c6a881931a52088c10b8c77229a372a123c64904fe09b46f087d504aa1b94328867f1d3a208c73a8cd91952078464e8193048e2082411cdaf1ab607846a482471b2a086c10c82171b62317489d8d0a8cff192413686510cfe36bc61181e31ef6356a410cc91042e32fa33fc64904da2084616867f1b02285c0c982471a612086324826d0ca220844118c1d03c23dec60f48238326091c60d8217184d20860f181e50cfe35140c9824719f6085c6b3467f8c92050433f801f0d9e24f23eac6510faa380c0eb81dd057236123eac6851be51b964ff86e50c9209fc136863f0faa269c07f825303da376c3428ddd1b3e376c66382811cea1bf45178c288fab03f43288649155e07c40f68a130faa376c3428ddd03ae07746b88e9d18511f5632488211046193c3ea882a955f2abc129864911752abe31f8ddb1da20a0434286fd1bba28be37981e304c9285e0ef81e31aa527fe328827b084604ac74e862125fa192413f826d0c9e28bc127824b02ca38d48a68021092227fc07a81530332285a517c621083611541278a2b80b613440b34a179a5e23424ffc4b509622cba415c25313fe285a409c6f30df91b96324827f04da16ec37289948e8f1a1476646e58c92204c40a8df30d0a1b3e32786510836115480484f72786424c2638e908b770954324827f2541125e0f281e118563a746bc42b98372023461741ab876e48b20a8cc33049d052e32282851e2e1b3c382414995be2d7c5b641458c8603fc96d82648277048409a409587ce092a01ac095164a1d7c2dd8b1d042a00d409d8aff028a125c0a486db0eea2e0415c8b750942079c10a83b116f22e140a5851102a20b4c7338b6b062e06aa2ddc035028a22a215cc3b1170a2e0425085890a22054429e8b6b062e0c9c25682b916e1125e09d8b1887670bd4823423fa5c2028a0a2c1cb027602545928b13163a2c5c2868ad082772d4409d8239076a0254592937d155e2c7410a814516e62ba45be8b3716fe) (ReplayFast.packedGroup 6 0x288c4ab900d13512f1e6b181cd1b1d2afe6828b6d1a2913ce2758edd09e618da428d19d04d22afc5df8851174609a446f4bbf84d221e2428cf7910a12ee676d80f31d4622725d8c08723f12e9e6c98d17039a37125d2d26f019603ca5d1d00d11250cbe1c382a9065d2e0e0128b85170632ea5c2c02519612e0e0df8c9496ef2bd43fecb770ffa32540e58bb896ef322c9878bb096e300ec42693b295cf2f2c5734abf84ea2afa5a6c0ff16992d7e0da922b012204925a6c60d158319140d793151ff52afe1458ebf195528ee145829893d700fc8fa91390c792156222900119363e8a145c26910aa0a2c5c2913b051e2dc455f428b85162b0455f826910aa4004147909d13d604b45af89ac8517194c5608361157e09a442a90011ef20a3c5a68a4101fe10bc1458a47231e1dac51d8751088a3b6482b8f46879f11141e74b65839e355a598cb31189e35d41108d6496632cc462b82191ad92cc6113821b18992b065608abe96172c2c0e081c918c12c2e5d181c3174d2b0642a8293051e09a45b18b7716ca2b045858b311bca2e9410c8b6717e52dde5b18293051e39845c28ba5177e2ddc5c14bbf977e37925d2cb631bca2e945dfcd87044e314a5d2cb7716612e16742847b22992e0e0e081c918be29246da4b7796ee07046d082271b6d2dde6f282271b6e301c0e191691c112d966f28d69043608645b28d8696c73dec0da847919d52d1e5eb8be2961744ec5248b6303862c2a598cc5f174a070c8b48c7e962b326c7a54b0b9ba2378c10d8e08958307040e48b630cce36d255fc2691ef22afc1348f7910aa0a3c14588e320022b040f588e710f22384322860d01fe4ab437b8f970d861ea4374904d11b22e4446d4ac185260a3c6dc428ba0120a2c30c824e957f194c55f48559ef209a43298b1510aa2afe1b08c1f144521565988abf1616072c42a4abf85260a3c1348af51c152156149828f10aa2afc5a38ac117092db60df81c31a812d160df81cb17c92cc6134828f05262cc47054b3396663452598cb450cca19ac1498b30968b0a4c6df8293168a2fb45b64ae795ce2ddc0e88cf696ef2efc0e38bd2968b2bd41498d151ac6071c59b4b298a9202a258ac28f1bca2c541478b29044632047518b7696530a3c69c4b15851e374c69c82171bc92af658a8b2915792ce60e691bf24ba329a595c1cd17ea085c5fc4b299652073459c821716892ca6595821716512c568fb8b83162a073c5824b83842e074459c4b738c963f64728421d96e62e0c62d821d1b252e0e111821718b12dce68491c1187d2c3600d8b8296170a3c5868b0b05262f1c42a8b8516e5307e4ab8a1b201a04b44d44b339ac607145f84b3196622ccc7134c1d9b7e2fb60e88bf0968f2d1c5f64c1b801633e2602c0871c312fbe5e78d15038234125c2c66b0cca389a5bbcde516ee3832577c1ab15dd2e0e00680a496ff073c6914b7d990e2df4112822718912df663a82291a4d2dde1128d3896eb3f640dc4b738396073c69b4b719c1a379410d8dd296c72d8c6d04b6d852634525b3c4b921ed02b605681b496cb44ec6294b639b6e086c6cb4b6198ca35dc0df81c30382349c6f5916917f90a2e0cb828a96b700fc0ab4b4d9ef22232577c0cd084927ae322844d051e0ebc134919d025a2d3406b843501fe3d1c8c786bb1db24d3c37d8751060a387c4f58619113a18dc0d586690cc63a8c0668aef08492d36096828f169a2d6c4398b5f8c8a320491382191bc92d365a68de496b703448ce877711092d36322821b244e21ca5a3cc05039a2f1a5a1c1e7232a07340e58c12967f005486b4b3799da0a4c6df4b35899249d2597c27727c12c863058e30963b13448f3415d964205747b18ea3163905760ae8b21998e32fc10b821b0432336c648926718712c7e2418e8c963b331c648822318711c466498cc9042e33020aec15d0e22398c0068ab482bb01248a6847b02b92c6607f8f84962f040c094926f123239f2587c24720552c1e30a82470d1126f61238ee487b340ec307861107b21904226843b01fa3bb47e093c9279e1b24784869b195a145424e81cf064239e2422c12d04f204a442284230d1615c41bf89bd01152c067db8e1e95ff10b4917838921612bb622190c495d74e747404ae99b8e03e2573cbcb1a22357c0e28bee95cb3c747a48e3695c730cc1264ae197ee34740e28d6e95bf085c10d8d4295bb4fcc9f8480f83a2203a56bcad715ba366c10b8d1295bb089410d8d0695af369c684821f1b252b56222924295a30f9c7258f60959f486c77a8ea0957304bc0794ab780aa0da45574ab58466495a559c58523d52ac624f803305551d762c2875c955f023405f4aa38936062470d4a7b80a605bc0324a7988ee47c2537c447069d29a60128bb91962071464a4a65895e06842834a5b895e06842824a599b1630340e28d3a949f065c5884a49896a3a12517c4cf144f059c02f9084942717f47aa483b997a0a3c6d9436786ce34e410b8dd28e8f03fc21d92b30d791b3e597914d22651a0e35d83d727a919fe6d9864f985e14860ec8d54848f031c123864904ee4c647f693e10ada00540b382712211125e07f918e86130e24722922e848f091c33f80c704ee03fc324863f0e8e0ddc24b85211f7a20ec184838b0712001c5098905257a244a184c5211426193c32484110d9e))) (q (q (ReplayFast.packedGroup 6 0x31e13f8a2f018e425c2b485710c2a11541dc8f210c7618dc1bf935d09e6069c64d4a2f88aa4d749018a28937b029c03b8ae7173124b63218d20857f16a42ce82bf08c91f5e05a8b6f23b91e76152879c8a9b185413d92fd1946317c2b8837e8a473c2c34f4243848615343eb85231db6171c450868311c1148e1dc87d70c2a10d46e68f5d175618ec45087e10fc624e42e385e501fa208c32181f90986438c0688f37123a03d428d852323ba34848dc86c912223b6421f8f4c8a9b090c496861504fe031c34387d708aa32dc2a6905d0882310c2ee8fa526ba402476d89bd0b8e178476e8d4b0a36148c9298aef049a44dc34192c111b602d45698797a26a30ca341c0fd0d05181e96888da8a9b090c30a827f125a031c34383b908aa09b48048edb25d62eac3cb860720f209348d085730a9a44dc51781971ef634bc6878e00996f24b43eb8615086a224c06b8f471db21bfc76d81f10b8e0a048cb825307e6223c8778896988718d462147978c2a3d7431d8607137a34da341cac90d061e5a621c4410bd619b2411c823212d24b621a83b90fae37347ae85c7125a03f4621928d050e48947a086ff015e4c841eb84e9234238ec7d483bc98873d742e392d8925b4b6445247d78c2a1154496892b08d210341f791351e75090e3eb8c4304851d6e7ac90968487090c1f888e12572465a121cdcd07e2185421a89390d3e1d3c3a8875b0de63b647848f8f1e8e0a1c79880d103da090c2e380f51a8222da20ec4550839310e58087d6883b107412747d7925e185422a827f0772310c7088d43026a4d7490187d701ee03cc7a883b701960934268826d26c632da6a1ce1104fe031c30a827b0d163b341278ecb1a8644dc8ea86391d4603d26a1c27f04da36aa621c27f086a13e409a8da301e513e630a845504fe09ec1278e1109f2107620e90711886106c515441d84f6133c58881670256017c20e920889f3185413d824f26ba20d40b28d4320e2194427c8f589a874d7441a8c8104f63b341088615049e11546a185f304623a8c87180f5211e30cc0cc8b2c9a8718541278ecd0c7232a474f9137045e39dc59692089a83068c31c4a3394661d0a566c41d02491a464df81f981fa10d40868acd1dd103ae0fc80b1016603ac06a86909a77034407a4d3981ae458269bc4890af5204e7878813116534c69f78f469a530b6c6154d279f6e287a0fcc0fd021a207441586bb1db2284437f8f07050a0a1c07581f9124d348e18380b50e660f848344d21a3ba2f643644785816a1e1235bc1f10a621ada68ed0dd0172008a121c8b30486290a68cc60d255d345e07e909e9a2b3c747544d138c3a092a688c4d91fbd342e09682751c42342614c81fd162d254690190c28dcb3bc482846b98c4209dc35c8ecd24b61b9414c8951052d341e30a863521f9107e92583a8881f0dd4207841f0ce133ee808898899f303fc37446138c7a184c3034953a17a254a5e5c393172246ac5e54cf7898618ea675caf518053326828934f0f521aec3cc8f97005d331e13a8294998309345ca9008997f08ec76d4c5b84ea4dc462d4cbd8f32220a65dcdb3052237ca295c6430a56220a41dd16b0a4e425a0f5cdf3052207ac41d4cb18c8a4ee48084baf81ee1864079863b0c6e3a8c5d74cab9026098a654c63901ea2e541274ca7a01e2834223935d0c32329a30dcca91db23e5c30d4ca98ea21ea471b4ca789e613ac85086370c9a0c3478d8aef18ef093463b801502cd32763ad8f8f2681326e9758ae295d303445744951845e2542583d35d24162c1a5c2c1af1709325e80484fd09d6443a64ac76b0dd71d3c3a886f31db2186e784802e8367127432180ff1dc222cc132820d03661baa295d0c7255904167eb85e90bf2192422a8a0d0a92111c678861b1e5a0f9c7c98e33061a14ac082842499273b844099340846b08d431c4c8b88b2044c8598c87826a142a640c27b0c42409c3c48a5180e2038c07a44f589ea29449114609816a1822583c27722022c1a63bc4eb214231da63fc1c71b7d31ee857870490433b64784882098ef059c8f38009234d31d609a8cdc98df46a475691869043043476480d10b8e2082630c75126bd317e7b28b0698bb15740f893be98b704bc07b8f6f007a2a42017c0ff116610ec35e8a4322423fac0174acf81fe190c97645fb98b639cc2fd48ef887a43342568ace8e430b1405a903e8cab156c32084370a620c1c47787210f32195262dd1771ee6495c7aa4c57a2e64bbc5674c53887e3ee2157d0e5055d06265ce8d35031237fa627cc031c0207246c24c4d9dba19ba61fcedd1ee930e662d8da70442364a5e6c00d2315279e5e68bc1039a279a5e6c21704362f3256fcadf1b9234741128dd897832f0468381cf1a312b7e56f8d27043e37b2616c00927b130ae02984c122b930a66d98bd397a63612613cc271ac630940ef8d4c984f30bc5cdc1d51b092e664548b979732349c68a818b172d2e666138b9b02fe2e62613c18521cd308e15182a506da0dfa60fc0871d5a39443394c07a252056a5f9c64b092110c62188eb497d71d7c29386728c97111432585e70ce12f8e5e28af51a5d2f66225927e97af367c62e82191b292f4e0e08c029797107c2b7900281572fac0558bcb03822ffa5e5cd7f0157073c0e18bd8801b006c00680aa9447089c64b49579436) (ReplayFast.packedGroup 6 0x31c810806d126103ae07e864524263cf47cb826503ae19f40ea87af0d9a43e2063c0c7127e01b603681b301d607e4115825d046a36a4341423584ba1c8c11a905d07323e0c1d788d911ae236c322840884bb224c11a8f831db6171c8cb83f3112d08d61dc8d4f25d608d2115c1f901d606cc03680c7086a08ac793822b01fa0974172cac90d7628443798f1d21b2160432283e304ca078c340425d84fe3b6c2e38c870d2108ae13f8edb0b8e08ac6438ef884573b6c2e386191e4209fc12e82e5196e08aa172c4351346266c07f864501ae4f4a12ec61909fa476c31c85bf229a1dda115c435137e276406b825307e608aa11ac4eb0c3231da0fcc0eb036601b4063827f046a0b9412e8edb0b8e07e406880f51a9e186413f84eb04fa0f32172c4eb0bde401c854865a84bb1c8c25b8d4f1db640242e384d5114a113421a86410ede1e843d187411f1e097407f92c5050a062c44c82e5112d09764d08eb5133d08d607581b3018e18647778cf1018e06cc075823504fe09f430c824b041607b432c423580da06cc075827f018e08d410a844d086a0ebc40c881b134e268c07f864507e23c8c70f8f131f6a09743a785cd0bae184437786f30df6146423a444f8b8e3bca1c2c3851fdd03ae0d980c7089e3b6c2e380ea889f403c227465ba0ba11041cc85a90b5e3ddc1bf8201187d113e063806d0366196c4a08723096e229c76d85c7201213540fc80d101ea018407e844f0c86245c48482e5886a0ebc1548eb505ca1ce43a186fb0d8a0c6c087465b818e01b40d9865b13da387c3a88ed904fe322a4f6caa904fe08d4507843503da36a496242358c3213f48ed82350eed196e06381b313f227b421a80c70c86387c3a88f090cb63b6489083f10fa2073c4da4777826a03ca0d9c06d0366403c7f08457086a0ee465386191db63c8485085c72196294470f87770ea2035c27488d91d6a235a528c43511be243c48088b501ae0fcc154825304562cf41058924946b0264487492783a22eca3ecc3f10ac307a43e841b380da0ee40d98561025e11a4209812512560e6457580f28ac304bc2348413024a3a2455c80f700aa47a483b823b19b906ce03680c70ac21f642c18d1507e234e434f8751036628d23ecc933126a322446f4561924e40842b0460f850e06cc37f45618ac224ca2b1c45721ba347456680228ac3249c32280ff042a01b42c187dd0fb206cc37f87a9050a0a1c33e903b03da15842b181d70c1e097413286ef0de611d43cc85d70edd249e52883f1018e10d449387d094a3031c49a4a35928234e4473492783d2234a190c641146906ce07f8641089a10d41d78ed91f2e3c2434d912114863cc46568321036501b60368927018e2944807845104fe09f430c8edb2012092c12785e103564534687819d01e929464938fe100d9249e52880c7124e408449d4a51925e249e5808926945f18646544927818e4f3449a49259a1e09323f1c501124a43ba32cc0ff0c8a317a075c8e70d06229a036c0eb127203ac0638659127601b40f68fc1050e228437f812f166901b6063865901d624ec64488e10c8622dc0368927114101b63f187e10c8604bc52880f725d201b459a80230f52437454b891c8367034c0d949279dda4884493879481d7031c07593cd128103ae51780ea966b03dc30c8f971e1222cc3b7820b0b8e093431c819d1669345e16182e0959b2b3471240eb8cb2031c3fa87f91a2e03ac4534d17886a368c55c4d0f87de13449e54659818e10d432c8d0f154e0fc494687d09a1f19646878d159c3e3e744a04d0fa79a2aa232ccedb0b8e10d432186590f423d2470f892f1db6171c21a8efd1db6171c49a876f1a2a1e62678c6190c8a09fc9138cb78416476a64dcda91e25249e91380d3124d322621a85d926ca444a5ccc1f10b324bec14346bf8d7e43821e0d12d0781216642c91e6945f15743208c888b33157464440c797321664517827f1936031c3418cab8b8e09ac7a140c7818e16645cc8c9b077227ec3414c9b818e28bc64d8fe11145326e5cc80d7018e166451783b900ba270c40e89f48ddb035c3764671888e09ac3384b99818e1664471492d848e3ada2cccb9900ba24b43108ed704fe3a6491a920b1b76326c2cc43819c7246844828381123d326e324868708824a142cf8ffc8b332e644968ed70c42031c02e8ad3050e1c0c3be86490d0e156413f8e9906ee11049059235114624dc07f92d10b32247c29685730aea4a7433645198a320992496cb9900ba031c07f8cab19364b4c49e8913114624b448f4c9b818e326c49e4cab818e2e6449e8723193724dc06387e90fca2e6402e80eb1145317e65582869733031c21a8b9912620fc462f891301fe287c3a88ed90dd2233a62fc621246a33c4693893684bf075412f4b99818e2e64498893d114614ac4294b998c42031c13d8eb70c7e24c449e83f11ed21a7a5b7c6430d6d2bbe0978cdc95a707c449b4a2f818e24c41f88435018e14ac3e8473383da22e2295c1e9119d0e0605a82c507021cca075c43503e214ac8a786771a2e03ac75749bd9e1e27ba304c3810c11208e21f83911e7d13ce379825e868707c407e930c857f188413d824e84870d0c1bf872326ce185451484b70c76005c00e800f027a050415f88230b4a26f2063c0c7048508060a0813d001e007410080a515cd)) (q (ReplayFast.packedGroup 6 0xe02176d00119f9052e21d80fd1dda19042e38ea101a23b12095c0d125f101b6036800705da047449e812b029604745698381a7ce0a1a095c12b09ce052a095c14b05da04740958381153a13e454d4381823a0bb449e83db02570f641c082ed029604740958aad080e2a7a095c62104f63adc65184230ca248a409544078296047421d893f0c4209ec969868916b2247c31f80ff04564e0a1ecc2ed023a24f408e891307b20f6e0a5811d126e07c421d86b7050e101c37f8ed91e12043497b923a87b3047448983810876052c08e893f11464b4c07e891f0c860f6c9c1438187020bb408e84eb0c1e19041ec85991535183e4fa8c5d15550f6621c811d0296190435b886710d20f644f744eb8702160c176814b023a24f445187e50fd20f661ec93850f510e069f5814a85db01b4003814b023a3f8427582ed0e460e02305c3b108821144324862124124a0c21284cd167e17c61688013020d0bb60a582ed08822b541e284650bcf281c07a44eb823a052c7f084eb0e46179a275c11d02963f8427585e7926e317445144eb82960bb42208f8306e34ef407a42ed86e20bb40a5811d09d6179c1c0c93f114624dc324862101fa0e022f3c4eb06e20bb408e827f127e228c49b87eb12261f9c324862101fa1e141a1891e89d70dc417680d1023a2b4c08e8b991fba27ba1b8c14b05da1104097901d08ce04740a58ad301a20dc41c8839b127e04740a58ad30762114414386450cb21bf41058f1d1ff2182c5714371823a24fc143811d0dfa1bfc78e8ed927ba404454d42ed81a2052c220929908ca1c8c2348377023a228c48f891301fa02d497a903082970bb4036814b000d06ce5098490829706cc1b88621023a052c217806d127a1bac50f846107ee241475e925112260dec48f41b383660dc413d862102960344125820b023a20ac49e437186e2052e0d9901d0bce0f2c08e842f11c613ac49f8645029608641298e2911721bdc8478f490d7e24122f3c0d109d5178e2a4839d00de4d4a0d9c27f026a06cc26d92aa836706cc08e827f0bc6482c3f384e48bc709fc09a86968b8b075459043db942208ac1ed8f06861f0fdc3eb42cd88a6188c166406f861e3af4158839d01c201ba27ac3070d2113963108f870c9246142728ef71e5a171413542bd8c4209ec97e84f483670af408e81b30bc62b4c6a345e3823a24fa275c11d0c2224fa1b8c11d00da24fc30d893c86871924941862101860f2c1d88eeb21c6179c32d41b383660af608e8936836701b40038621057a0bb42178343023a10bc0368007036607c438287d11e920fdc23089db070649444f242ed823a24c2174c13509b50af6651892d0c4209ec97e83b12412482c07380f5083a01d473b8c80836704744de41639232479a08ec06d0d06114408e8007076210f481191071f220e640a8861920121e5c12684eb167e398a0a8d0771faa305c31e411d8d06058c33881b3023a05442f685c71dda3d9c49c415185da24ec2f682ed1282171c21d92d8823b186433886831cbe441c21e83b108a2058c13f8ea124363d7431c80e501c212b417484c7057a141c8ed82130b8609f458f902702a20dc495f811d18a506ce0d988a085db17c42f182ec836706cc76d85ed0bc617c417693cd13f10bb630c8e5f08a2480c9ae9107087a0ec41238687204640247f990e30af60bb46198807049906ce30c8e5f08a210f41d881b30b8e207406883c501ea390c71282eb277601dc22891a10c1d06ce0d98ea08e6710ec58c46ef996e413a366cedb26ba482c79746838d0601b4362d351000d1a0e0b1806d0d0609fc09a92aa836703440d946bf87ee287a348c37920910ade07282b68a9b42cc5db8ed907ae31820b1c16300da04bc78c800689f34f9c787416380da058c2a684f9000e3f4c068861089f3194c42b80070fb63f4c06890bf09f115360b1806d0a9a1a0c217861b11ca03fc308814b1ed603441298a1f01ea22ec1fb8075120d1a0e88380068a9b01b40b18007220e09fc136893311be03fc322843b0c32208437f87a9050e19f40eb82651db61bcc2e387990edd13e65cc892e82c7115c0368163000e0a1427c842f23760a847e980d10bda0ec43fb8f470c323b641f790bf0c721d4449d82e910ba242227cc007050a24d20b1c67102c613e413f910704da25044738edb201237842e382531e6622f41fb8501121113e6338893502c713e42a686151d82091c13f826d106a10bc13d8ecd0d16082c15f841d02c61a0c348928d12722454143838918f51a4607f842f102623846ed882b044e3e12341c3b108ae0fbc26692fd1d821e9c22188070af612441b585e30f12039465444f984fe24cc21d854d04f624bc27c826d11be38440d989ff258919c603680068cb719c45a04611885e19149e88f4682a318641d88e9f02a1183e1d8861907de4f947f982d08baf15943d68a968b9b077c6c2451983be3552204cebd10163d4a1e6c141230d0a162f68f5c83f303442e38f56836710ec69840c7886a1afa036c0c700da06cc0fc88e2836701b40d980c70a563cf20d9c1b3042a031c03688a3025e19142cc89371e22448c49e8913050a1ccc307428580da10d488f80f3120a034451990e084bb49a411ac2a91bed08ae22590aa83f3191406b84351e8e1aec3798e291db21bfc78e8ff9050a0f5410d91968367) (ReplayFast.packedGroup 6 0x1bf405a8a111236045c7f183d7065a24ba1b8c02f006a01b4107827f026a191c499420f806a227c017c02f041e406c036420f805e037e1b88b4d00d9033e06f820f019d03ae58880730f1100be01780eb073e00bc01a901d01fe324c49943c18152110c633402f86e2234c30787511db23c243a786f3005e4074468402f805e01b20d9c6510822482c07381b2873f00d449a4371806a232a08cc1ed116903ae64e860e805f4b5c0174035806a03ac08c4283886a001a100c39920b904761cf905c818f0d942bd4035806a047432492830ab2046413f905d06ee031c2c18283000e10d407e865306c2081460781f72622358c84f87030392288208ec0c70506001c03681190f4a22f40f8806d086a03f41438f410dfe1c041f083e31db21c7c38d810d01a203d4847806105c22422063c11901fa044c01a844106e20a0c228806d023a001c1e0864920ba17741bb862125063e9410088e10fc236ec1ec89111a46247471d85730aea0d9487189031c464a7490480c70cda2e245bc80d10966189c6f343d986ee0e441ec9297123908062ac803504fe41743248283000e11041b8806d1f064b4c1cf926d0ada15a42d185a70cda171c10088d711b61cfc46c43d99c720e4448182c512390f061418007086a01b41fa811901fa00d4329893b1f0641744848399073e248c48b80c70552034407a80610e323d141b0432d84b219ea08cc32d279a0462196c3c1114204641e080350e4641741cc8283000e0ebc21a844d00da226c44c830706590f067f08034865b03fc3c04119806a1104141806d023219247f0905d06ee001c21a80ff065a1d7494185591e1e07c437f87031db21df47a392f30b36034444784d7211e225a196c283000e10d401a905d06ee194c7c192d30e46225c44d889906c20aa418386e901320cb2100d29d1876080208cc0351fc2229a01ac03501d604621a1c3f50b9e0f0208cc119114a04bc01a828300da03cc0688f71000d046601a8283198601b201ac035068603f41ec843500da046449c928d0f4a3c3c7a088bb0dfe1c041f083e31db21c7c38d8f4701a203d4847806105c2241a08cc0350686250407e92d30e464c8448a81190d923b6467c8360868700d44a0805d11490b861fa84d720a60b8201ac3d9006a03f403685cf086a190c96b92c521061e6201ac3d9092e0174310806d0b9e10d41b884510686224c51c87a301a21ccc7c780f5041609343a392c51f9a3c3c02b8035111e228490484d1211e4b4c168449780da0f644538407825e142c51c43d98506001a1b8c28300da125c0034343a5ae2292141c28301d60f62141c28306e20f2c13f83d901fa101c47387bd0f7e0d0c303440786e20f2c14183d90226238420388e687b30dc41e5828327d6224a141c06d252a01b412a8371079609fc14180fd07b232ac55243d980da0a0c12a84ad07b24a6c21c85c71ea619fa256c06d095a0a0c12a89090a96333438083e322e912b621e828301fa0dc41d884ad1f06182c324846525220ddc48e92090c420b0c94b460b895a01b414180fd04aa2a941ec85c708723d4c48b44ad887a0a0c0898371076212b432484650e62192408983b10e4646843054731880e48249418365074d12b614180fd02261cc448b84ad12124a6449184e7a3ba02d427386ca8e630a0c0898742850710f41d8828327d6229c07f84651c72226421c920905ce0f24068873085070dc421e845104fe0a0c3cb858327d6229c32484650bba1ee41a183a68e63043465c87308f2f0dc49f588a1080e229a141c06d04aa10f4391875d27d6225c26b846523420ddc141889a8ebb11a445044078c92101a305d2090c164cfc941474386e21c8c1e588e1095b2284256893a8cff19fc48b4735a6ba3d42227c44f13851cc62a5806c8def125455946bf805a1cd235bc1cf17791a5e03d880e8d233c7c424468382fa4e2233fcfa700d919c60158aa28cb70ca455842338466493225bc723096d177e01685de8cb3126c5b44611a55201b2307c76b00d90476312811c8ad715b42b4857106fe124227cc021271d13ae1bc8730889f18944194381897e1d721b8cf1900da04bc1b883811a3222921c0c371070201b4306843b087a113c7e3438186e201b40a5812f09d6224a1b8c371128204bc1b88381114d13d675e823b1ea50fb61f6861d0ad513ae12a8fc489cf1cbc27a440788e64b4c391843d08a20ec490492830ada0b440048013170e4e6c95b4371880e139c21e872308e6039c1b844e7880e11cc811812f04fe0ec412392d308a21884941826d186603042d3867e89bb30bc0ec8db2895b01b412a88c30a963334068870107ae3a8438f90f4880f101c49c8407025e22841c0c0ff0c860e049c14407895a101c09789411ece2292256c40720460ddc097843d095a3f1c07385c7078a03d415382f52776468403684dd01fa052c968892289bb229c44b889b216a100a256c407025e01b421e84ad02963eb447344ad887601b444988a704aa174426e8ec907f61e6444b8f1d252241ac44d440789f20ec490482c3080e039c1e280f5054e21ac030806d120e0b8480f8f0e880f13e4097806d114a239412a854b25360f6466687010b8e10e41f1871f243624547c082b1120d0b8626b83fb05c10f6e256927687b301b42a5929b0dfe171c76c8fa11d410e0650886f31e0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182e0f18d848bbb21cc96980c1185e176605a88808aeb39d4617455b83c630ba275c1c5180512b68ea8d54818f13ac1ea84ad0c92156c220905d0ce62d449419209099a031a2adcc7509d712b48ce8884895b12b4273c117110912b6443888b10fe10dc5b7887a818f146c063444f93ba0aa44f44413886e4232201c5c7253d0f6e0cd8d5487ab09f46f943c38aba22321bec37d12c625f429b899286fb0dc41b0853512fd0dc629990ea86b3378469a9059030a47545ce434383ae380a190c02519bd0bb611c82371ea90b960178439087629c2162c3070ab60df4226869b0e561ea4464835884e7335c4938c90824b072c5bf411d90a209c208cc47b27f503c608e88df023203c49a88007024a0b9427340f1823a139c0788b4d1261083e65d8cdc823304744998119041e047427380f1024a325c139892e824b049408e87db0fbe432444f4119823a139c49888df023224ca107c4e7023a049410788df06e224ca141d0011629083e096889e841347f48ee412584b2047627380f1023a467409281330c1e0824107861f000e0a0c2c18a190aa602a430188d913f60264608428391ca23840998e89194a235c46d88e311b20264275420f841204cc21f87231d9e4afc233837711c2083c5298a57058a297a107c64111061e6478e88e320c2236a104c2090c3e001c06b80a90506180c4fd8c15013250041a1891484130824099843f08ce0ddc95f8ecf041e24f449082c5120d083e07e843b0c82220c3d086c31f562a42104c723127204cc21f846706ee4afc76787230c82240c390891c824b467430f8c9f04120bb42c18a190aa6083c09289bb013202a4609420f85da160c2a98a190c06083c22789bb013202a460842ed82660bb409289c113763a2404c89b901520aec6054125826611ac09282710aa616b414d42ed84e2182a092c1331cb6104c7739377024a09c45e689eb24564662104cc9f0c3e082417681330ae90bb6301820f089e278404c80a91829082630f8c89000d052e10b8be6823b139c078820902960474190905d005e0e6c17688d501fa00bc00388e91b524832196c02f11e50bb601782ed0a9617b40a18adf105d047608e8321815218741358c02823b047401788d5000e03f42ee411d8296047401788f311ea09ac2208e3907b5052e07e802f0296235425688f685c7032c8c542738c820c84441414b805e052c47b420989ce03c4017840305c6184401782730c4e26dc4e989cb0876190488985d9065a035c1ea83f30f321e844e38f1d0e821a041e18559054e191c4e7855b13924a3c7c68e3d230601cc5ad82092086154c5e2462784e600bc3238627015218742a98bff0caa14cc29a8a708cab2a0429b8a6c8c4f09cc323812f257e189a323c72301521874601462f805e2252313c02f11ee23b4479864121b632f230ec02f0c4d100e2018611005e09cc42d86030c3a336a313c09911d51876017812f136e27444e9921d1395184678c802f025e2252273c0f1126a139c4738133210e4674308855312823d1448b80a90a6e304a308c46b06ee3c6400390871d1225047a289171212176429b904081e303c446542e581fa0b921b8c795269e413c3cc82210edd0c869a7879881e303c41b8919d0226139c19086190ddd0c86273802f11aa00bc19088f501fa00bc47590510c8a10e43d48f9704c641443d5871f0f523b6407e8e2f1fd6181c7a3432181fa00bc08e88f511e6183482886450f521eac7cb871f04c60c8471c88e88c0f086483145dd805e463c47a43db87b623a22a5ce4f216d0dc6078854b06e21774303460f9e3215d2303c0f10c3e001c54880d10f2a24f430388e48c17180c4fd8e048c0f3f6c918873886e3239c078854b06e21776099861f0aeb186407b92eb19810dc6078854b01e203f430f800701ae0dc48c7881d1559152e2a5856d805e23522a5c02f09ce23dc0a580fd095b12b400344f9805e23da273c02f11f112b62ec8fb11591125e0ea8c2e87db15742b28a7487b335540ec81d303b630bc6c290551c050a061be865481e30a0424b80f107da0b844d740f18502125c1f6889f025a03c4003843504ea342c9b884f926c2290450d8a3f147a289430683d881e304b422280f104ea03dc9b888271edd0fb6140849704b10e5e1cb83ed24a10f6e1d8845105a6135c1ed8dfe892f4674201c02f05c73f8444a42c589ae100c16282e287b3035c2ea84d710e10e7e7fd873b1fb50c861fd8f8109ae086c3144281805e2304468843b064229044d7812d04ea0b847948b170206102c0948ebf050228fa190c8d1005e2304099861f14ba0e7c4d489b5064226b21cfc02f041e2302125cea71eaa18742df824a86e317642ea8aac865b17643b742e184ea4dc422b895085034dc43128281000e13e45748342850341f40454259805e23c2107c13318b636f469284f88233174488e411782663372036c623100100d62e385cf1f8e001a017c06d0c1e1d4476c842f1e8e0344017803504fe1dda06fc50b0a9901b606f8371041e0e7c07e802f006a01b413f8135022e447c48083fb023224bc70884d71e820a1c31783e107c61bfc38082551db21c7c38d88df0796001c21a810d01a242541704119806a1f6c3ef862101fa09fc2728fe3000e246c30884e711be04144874117806a188407e806d116a096408c82811da2) (ReplayFast.packedGroup 6 0x34d425081cd173a00ac0c088430db61dd49d68e03008230bc0ea8ebb1b0901066d990551a1a00de4038d848007000c01b80410f72010400180a918061dbc69a823f1bf6031c14e8dff10ee07146c2850d185e0d546fb84b300ce380c1b9835711010a7611f8dfb018e0b4c69a8041000600dc0548c030ede16ac25491b1141237dc6c281c5094e0c943d640c7800600dc02080a91806031c83687311bee25d41c582d50e5625f211fcd35000600dc02080a91806079c063845906ee16b41d683a905de154c443887f10ee07146c2850d141212c415980071a661d543be8d8d0ab2103a0a7c15b032a195204dcd850e32337201bc003173a010404d84b500ce380c0a78c03006e37ec611829d0f4637dc8488e690342064c1808d550592078411f851f1b0900de0018041013612d42d685530aa2147401b90911f12400201bc041000616b404d84b5018e116417a855314f200dc17f42df8786221a01bc653034229948258a5b02b639a416982150c4a17bc0248df71c0a00dc63e414f896a019c8d7804510be361485e8193142e30ba04dc0410006031c69a814f1bf602a4601876f05be37fc1b882d3013637dc253874a85bf2e740a78dfb0152300c02080030ede34d416d835505be37dc259849286e316ac2b3414f973a34d40158041000602a460182f505a6026c6fb84a70f2e07142498d85096212a42868e05031230bc9c686a30da6053c6f042f58082000c2d680c708b20eb216fc02b23c219c214fc6a500d10a767398df7064a0b5c4ba40419b66010400188770ebe2f4a11fc4b5027a2fcc2aa40419b661f2405491a910ed000e70080a918061ba440580a918063804063845900061f9c6ff8495008234d40cf803f235a37dc01983291006253411f82d30cb61ebc38981c90ed2437c6c284b906a638143378d5512fe13041b8852f09be172414e423f80ee015c0bdcd55026f05ec6f04041818e116440580030fce37fc0548c031c02074402082d30e060bd43d78df6808311643f38dff06ee0eb42c185a71c061fa425f851103a204dc24a8061121a472473393990da21b6c1fb8df70eea1d348bf8041207214ec27087531c0a1c6c2e482df053e11d2001c0030152300c5ce880b1c0208fc1698587185e21fc1948df705e637fc3ae8495004e4e3443a86a303261aac6aa8e930a6a30aa2c3cb9d0e8637fc2c3875d832237822c3c80b018e11642c38e030e8637fc25f8e01092a08fc1698003173a02a460187bf0ec61d9436e870d0cb637dc25d804d02b6064c09c8d54847f202c0548c031c02031c22c823f07591d0e0018b9d101602a46018e01018e06842d78ea50eba35541798df7065205e44a640038152300c4058e01018e000c11f875c8007202c0548c031c020b4c00187431bed203e0ec8c2e8347168c0d146e98dd237ea405c0a9180638046d981cf10ed1f268d787c88687125c58883431b65201e0e98d5490033aec70147e9830e37823f3c5af05f20eb23f2cdb3007640943e4cd850f92125a3f0c03b23d91f6e19188468faf11dc0b347cd8f9a24423e4c04520851efe2c291ce8a7307540e98c2f1aaa0654588409b98062e7425982d30136124e69a8b9d038a019c6c28e030a3e14345048493185e160c6ff8189093612fc9c6915909c5026e601876f1a6a009c04d86ad0daa1a943388dff0a7230bc7528a7b1aa914e669a8c030f124e32001cb9d004e0b4c69a81d10a7236cc0c087c90db21abc353809b0006019229ccd3503a22e7401382d3018e116429c8dfb05e637fc0c486710db21abc7498c2f0b0e380c2c291c88a7334d40e884a1173a009c19385390146380c35686d506b2386a3dec7ab1b091e9e16987a68f7312d486f47af8cb61c4c3b9849f018e11643d686f700f6380c2c38c2e8f5b00cc91e82aa8f57074c6aa81d50992065c73e8c2e8f4f00cc0e783290cb639b405147a38ede0a9c1698dfb06061d2c2d581a12096128c2a98d610bde38123cbc76f01361ab436a91cb0f1306146f0474b864a47323a1cd35173a00cc194865b03a2211c38a818902de1ac46aa8e931d4a30ba0bfc2d50555053669a814d02fe3782385c19523a5068e26181a3146d044660180271b6634d48d48181094e0444051462d831e075c6c2851f05b212648e887690d4e4e3415c45678e860e24923435585aa0d5229cc0a31cde4eaa1aac3250932473211fc583173a031c22c823f1bf616bc2d38e030a720d541d245398a2237fc25f8495173a031c29c8df71ce634d40c481d10f92399c36886db08561d2c3a685672052138229cc511097e1254013832905b24db4420870b0e260a743a587730ed2159c29c84e309be183421681910b9218b211fc327047e23ea0bcc1791bc108fe1938583004e0b6c16b8dff1bee16947398e031a6a14440e884a1047d1dbe03e807b0cfe36123aec459075a37ec193874392220e2c47d473f896641fa399c1dd1c051cc619383251c0241b46fb472b8b5637fa390c3431b091c666208df28e070c9c1948dfb0ddf0bd46fb46e9864e21fa364ce03156e30ba340c1df185d19fe2868c2e8cf70da472a40c7818e2bbc442465583b63552323cd550c4f079470146118882494a273c1f110f50e1e5448a8f070e2a521eac387121d031e06384e707aa139c63a45dd83ae36121eac5dd07a9183e44a80b511d9)) (q (ReplayFast.packedGroup 6 0x1fa47334033800a00cc257806921be2e72034c0051c0601a40d083531aaa05e445440339c0600140348003000a380c0198b9d1ab235540ba81a500aa02349388aaf230647a403b905f0b5e3b9c10340339a6a380c002803300d3361499180659d4a156a019c033008335540f282b4806700140cd8789115100166d9803300d201040028065096a00fc82a814c80cb14e46c24033808231bc69a8db300ca37fc0c180331bf601040018317013901a602080051b66380c0348c6f007e12d40a740698066380c03480d90b6e37ec6d9858f12c501a60198dfb008236cc00183171a6a01a46ff8183013b02746018345013735746fb40699b66026c61780690a41026e6d98e030caa04e40024033808200146d98003068200cc01f84b502d62f4c0ad81951aaa026c051417583ca30ba0b5c04100660014001834118060cec6fb833f1b660c5c04d8e030b3e03146ff849902d6361403e87ad05a61c2c6aa81d9185e0da41d584691f4905ae00280330136380c02084b5007e36cc55b814d82b630bc0ca85208137010401984b5000a00fc0a78db28067010400183412352300c19d8df7006600146d98317029a1b643578e93014230bc03e809a827306749db40419b66380409c8dff0b2601042dc888680a3213461740419b660104002816b1c061c2c0288d5482d738040018005008204e40638c0302d636cc32a803f00ae065403b416b800a36cc3d386ee818f0c5c0b58db30e16031a0b5cdff1b66380c32a803f1c0236cc02b819500ee0b4c0b5884b223105ae1c0818d1bc104e602080d9a3ea0012062c2f9034502760188e470cb1010669a8db300ca01042dc8e011bf616540e6896280cb36cc03483d8808338046d98d35039a000c18b8041180600c40328d5500d237fc2c981830cb2399c36c85110a2e1abc70180939b0a028403c857e80cb00c46d981cd09420014001831702d6210c36c86db0d5e1dd40e9806480d32e5400240659d264eb43648d84808338046d98d35039a12840028003062e2d3c5a9833d1bee00e40208dff0b26060c42182af0dae1b6c1dc86b50eea1d34238853f0a7a138432984330a26145431285cf24fa38143cc87a10c061bec3a08215259a031406c40419a6a00e47008db3039a12840208d5502d6210c36d8775275a380c028c067156e203a020c057033a1f82002cdb300060c5c5ce8041000a01440498dfb00ca300c5e9851f00d237fc0c782db0572009c03d938d25120272034cb9d000636cc020800500a2024c6fd806517a601a46aa811183b6028e7019055101d019618b834510be37dc0b482d700ca33d46ff4065805a05a40cb8d5500a6019435086a30dba1c34155846d0271024e001831706760d046fb8c0317a600b40498e0320aa30bc03d809d0d5a39ac3ac8dff02ea1482049c0030682300c19d8df70c5a37fc32a80698992065c9bf81bc80a300140208b9d1b66000c18b80511bf6024c601802701461ab435281111bfe063c16d8068822301046d981110f7905d62ce84c30a36293c0cb8e4d1c7e15ea088c005000601046d98b9d00a204442ce9055030104466d98e030bba380c6fd850d185e4ca41ab88c681272e740288dfb00060d1442f8df705ae024c18189588127065c6aa81db0126380a028c003062e0cec1a08df7180600b405186ad1cd61d646ff80511aaa076c701829d0f7901462d4833b1bee04f418b84c9032e36b475882d3071e0aac1bf84a30f5638146c2851f1e6e4632002c041173a36cc00183171c0201446018027039e028c35686b10dce1d9c3528775059236140888dfb069a165425d804d08e200140ba8dff092a063c2c641759806073c0138003062e028c35887750d5a1a941648d8503163554029817500c5062e29284c3032e4dfc0dc40059bf638046d98e030b6a4eac0ed86f708de12746aa8dff1c0a13240cb926724ae2ad42838de118fa08546e782d30316001401442c9839e145c3d58dff0b262bea088c317039e0444701829d1bfe063c82a8cef185d0a762d184c30cf606066178521098612bc7c581971c7e141a088d3ad03b61bdc24f849d1aaa37fc6fb8e050992065c02682f30596495c2fa90a480a338040208db300a2446475d8b9d053a37ec00183171c0606047348169022237fc24a82db0f7e1da439b838d056b48ac617429d80060cf440081819bee127c5ce8003062e06046ff818f047f4e843ac931d0f7d06067298111832e1952028ce011b6601446fd859512c616d42dc8041022236ca028ce0100822e746d98003062e0cf46fb849f00a237fc2c9818f27423f243ac40519b6638040288e030223394c0cb80c79aaa024e75d806783a63612028c33d1bee127c18b93ad0ee239ac0ed87591aaa37fc0cb8e5280832e746d98003062e2d445aa8d35005606040208051180646a40888df701460a8425986ad0daa19648e58dff094a38140338e030a360ad42ce84c3012636140e98d55027e384c76e8e570a05024e5a890550126193a033c1d71b0a077433f40519b6634d40c0802b062e0d041a28dfb1bee129c16b88470556461c38a86a900a219fa020cb9d1b6634d40c0802b00060c5c70081cd10861b6435780410146300a020c003062e36cc7008d35094207345ce802b0302210c36d8775008237ec2ca853d0a1e145c7bd8d848083000c18b8db31c02) (ReplayFast.packedGroup 6 0x55c6ff8db302ee05ac5ce80531c02000c017808d1806009c0e781fb0dc61a94031408d808a36cc0ec808c82d72e7470084951b66000c0178d35039a05860158e7a82af055c7008db31152073c0e68c031ca634d20abcdb302e6378209bd17b1251013631982f1265d00160268137000a055a026c16b026e00146018e0102de34d40b0804c82d704dc002816b02af05d46018e01000622a47348099116e22bc29981571f9e22ea0bac137000a300c700816f1a6905ae7008005180604dc0b78d35117201340b58de11a3e12e486f404d8b06300c6aa8e01173a009c0268dff092a39a49d08c2a82e300bc455404d980616bc0b88dfb009a37dc1a684fe82e312bc0ad416f83a222a209bd0591aaa05e45ce816b026e37fa0b5c4af21bd058686f91f5097218f20abc41120e5053e1d285b0809f280c017894e800b080c0028d551d76380c70080870152445405283171a6a011c01d84a11bee2e740b780691bfe16bc6fd86bf056900160028045217a013c6aa4005a64616942d38e011aaa361469a8dff1bf6071c0b88001000a077c6fb917d185d05366288c45038e31e206cc0d91be902f605e8df8827339f4920847702b5048e293868a81b334ac0e38d7a817b35f40e38d2c8147149484040a189ce221a04ec87b03da21d2049ce5302ae056c2f9863c80a3120c3e94039808a01341a840339d0602f2018c3e708361a1a002c2d50fb5000e0028033000616840f3820f0409000e0198005007237fc001803100a1013e2e68c2e8063000c01c875d1bfd000e0188003000a00cc70080391bfe00040278b9d033e024c734834c8127067c2d38202809f000c00280331c0200e46ff800118061254013804f1aaa024c6fd85911a51024e0278d550066024c61781df013745ac6c24093800a00cc2d380031c0200e46ff80011806009c18b8b5116aa3e949d290551b0a02843568e6b0eb237dc6f983350672048c3428424809f000c0028033007237fc0188317009d00c601c8dff0066001469a8031031205c42564031800600140198e01007237fc0008c030062074418b890d0db21abc04e8092800300043ae8051973a47540bd40019d7636140008b9d23aa35540ef80508003000469a8045062e013c6aa8ebb1b0a077c046d0bd185d0156260868317261d8a027c061099e064c0b38e69009e37dc9d08759005a4712000cebb1b0a145c18b81c7011a2e748ea8d5502e247546aa8ebb1b0a071c28b849503be30bc02a916706d237ec2c8853d0eda1dc436e86d5108600040b0408d892a0c5c33886d90db61c4c3ba87590a7a37dc2c8833d1bf500e601980050006169426180391aaa01e4046809b14ca05e406c409b811a00141ac8032811b000c00280330072355403c8c0309861694700808d1a6a12bc0d08a650146361404d80d9973a031417b834c8137000c18b8053004e026c35680a08147149460340a180fa0724050409b85a61a949c5408d8006001401980391aaa01e46018e01062e07440188e47121901e675d8d850d02337473a8df2807300cc26180050b4a2d445aa819b02ce017c8428f2b0c42343a019ce03006600e46aa81e5185e14349914041897e2e7418b8341068a37ec6fb93a10b1612647cd8758807301e46ff8005006600e43dc819310be39a46018df727421dbc24c874b1bf616b410140398066380c0018d35008201e46ff808d1aaa026c617850d1b0a07146018341068a00e46fd8df70e26162c16a87691f29026e04686468073126c18b8341068a37ec6fb803902fd023670180791bfe12fc69a849b008200cc0028003062e026c6c281c518060d041a28dfb1bee162c01c82d505561c4c3b481e309c630bc046818881371d8401940798066001403c9323000a00cc03c8d551c0614340ba40799c063a9461780578ec2182a020cd350066000c18b80411bfe126c02b8d8500f235540b8809b180602748a291c681370c5c1a08345013637ea03cc03300f22e7400281990fd222a203cc003062e19c436c86af0e2602743ac807880af010402b803280f337dc1a28c0280af34d46ff849b00060c5c75681bd180601e401880a10d5a1b543f48e1a808301046c29323000a01947014041800a00cc701850d185e01046ac85ba808300cc69a80050a1a30bc7018b9d008205bc3b08d54808322a40f283da8067380c00280031c0200cc02080a31b0a07240e38c031a6a0114902925f033e346c86f8dff1cd211dc02b91e702f5015e7008e031bfe16143378e052646015c03b900919ce3ffc50540a38146437c1a984791aaa3a740ba40a39c0234d40e8884b180501060198e031c0200140018317173a028c0208d850392300c9028dff092a03643ae806881b339a40c992fe808300141a98040814738040198d35038e36140e88cea80d32e7411f8df68067380c7008005006637fc03480a3173a03646aa819f026e22a206cc19f16a22d541a98d8503c628ac61740a380d2380c00183170dee1dc473587591bee028c6aa81e5056a4c8a051c005032639a2034ce0300060c5c37b87730d5e1dc436a80051a6a19c45ce80691b0a078c617809d1806023497f409d80623a5a046c19900aa459c8c18efe80d3000c18b86f70ee21b5469a8671173a161428880691aaa05c448681e500a2300a034cd350ce22e740028003062e066475981bb1806))) (q (q (ReplayFast.packedGroup 6 0xc7c85d40af821e042421a80ae817f191498a40af8256001a04dc02f11110236298841280f707dc79e405b805e3e9c4464057998623da023c43324f901061c488ea8007000c00082048007000c000807a800730bc6d98733185e13746aa808d181e4a02000cb9d000202fc02380030b4216b40fe85ab1c0637ec6ff82db013622a402b850d00b6361469a81c50082300a02bce03185e0d5c02b409b808e000400185ab1bfe1d745ce4057915a3f2c4584003808e080c023800100ae14346c280af017e064c69a819b1bfe05a4001809b1c0604e460181c5119a232c2c5855d11a637cc39682791121026e02b80bf008e37840cd8dff173a000428d8f5b027637ec7bc82db01b6153c31e8d1f09660c0c4824057985e02fc000816b00ae380a023c047017e026c617829b1622380c0a681111be505362ee8db2813736cc39981d50135011e023816102d2055c2c18db3017e2e74001802f0002167c2ce8dfb1bfe442416d829b0a1a05345e981fb053e1b8a0b0cdb3185e1ccc04d8c2f03aa36ca0abc0bf02de36cc000815702c2380a0abc157052905be6d98c2f0e6605ae05f80010a36133c9818578808f380c0238db30002058628685dc808f380c0238c2e82730004020c041015102fe01480bf1aaa36cc00081d30a1a361205fcd55185e00043af85cc80b7064c73e84d3090212d40ad800b1622016c09c854f0aaa16b481b80be8273064c1018d0b0271055e28d84cf04ee15e209dc51b1d55041e23b8106826f1f3449741078902155206cca7f005e2642063ca8b15262a641bc8aa0813f2c34083407da4923cda034cd7b18a20eec6c1406588aa1a148c84055950e0e1a029c4fd09f601da013c4b126e9001636f8bb2800300048b58027000a00041a98db31c06014c14d829503ba04446174053804e001402981971bfe380400083530b6636cc2c9832d0005014e00280011676001401380011c06014c6178e7d09023a72029c353008f07746d94027800245ac01380011b66380c0ee82b4804f34d40008005004e014c267804703fa303c75c4053800a066c6ff8169000238047018585008e014c0634047800a066c6ff8e01000205a4001802f008e0362013c0011a6a380403280271bfe22a4029c0470025009e0028e0100aa22a4009c1d1180500067008b5516a200140098583004e00046d985931bfe00ae0cb80688003009c00985831b0a38045aa8b51000a064c0158e03099e47545ce806902ce37fc000875d115100ae0c9858316aa2d442c280691bfd009e00985831b0a000c0178e011a6a071c0138db30b2a16244608dfb1c060a540468c2f04ee4e92013cd350026160c7008005004e05a40cd81991bfe2e742c285911c0637ec0298c03005630bc1b48cf280cf00bc46040279b0a380469a81c7004e22a2032cd3502760012013c02706b2380a013cd851c02004c002858500ca37fa009cd85000600bc700800500ce004c0b48137032606546d99119173a0a6c14a808d185e04840a68c0300fa009c0eb81fb1c061b84355809f064e3e946fd41378026019c7008d85000634d40e380c7026e28f42178295198e09dc4d88f27148904de0028e011b0a019c0098d35038e031c6d984a102ae0a6c14a8137092d055e0b48003005e06740b08b9c818f07f446640138026361400283431b65004e0ab8d851c02004c00240018392300c0008c2c80d312bc06340138a2e39a48748069002637dc6ff8b9d18064db424f81c906521c3a0abcd851a6a38040e38005115204ee6f08185030e055a033c003005e0014033813b0326446446040679b0a00140338db302d62c4424b416b80ce1c846d941579bfe47945ce4067827600140ab84cf23aa059c02f8de1173a000c0178b5516a205bc501806702d505be5ce8003005e16946ff81911155055e0ab8d8482d706446ff41579c0633740f185751be504ee7008d85000600bc09d8d34829b016c09092648223048490740c78992289a03cc02f11d501a60c990df08ee479a033c4af2109004e88a8b5700261f5a02ac19b142a00de0048bac800b35540028db30222001401b8db2800b00a40024047892a3aec0548e591c060c5c023803b00d1014e00080a88053079c1074005800a36cc6aa811100cd00167008003005e00140298c030052067c06340299aaa00a46ff8e01000a01e45ce8169029a361402a8dfb00c60ad42d38626829b077c03d8c2e818f031c69a40538052000c0178e01000a014c0cf803b1cb234d46c2813b838e2302029cd550352011485e8052811b2e6c6d94029800600bc70080291b66023460181cf118102360148d55011a04ea033c0671b6504ee7008db3000600bc69a81cd118100a6001802f1c0200140d08d350052036660180c783a2230203dcdf302763372015c90d0db21a9c35781d100561a5c03d8dfa805300a403cc5830409014e03c8c2e8053355400281a5173a014c0638c2f00c6020c0d28b9d0342000c0178e0102d216bc46090bd20b648ac0238028818f355403cc0790c4d02f6043911480f701ec9c6809f05a60c5c1d64029817a03640a682d70bbe470c0144063865a221a002c0051aaa018c0638dff1b6605dc7008593116d031e00281571aa9018e6d98e0102ae37fc0bb806302d6031c60181cf1151031e06387e482d736cc0bb8e011a6a073445440638b06) (ReplayFast.packedGroup 6 0x2cbc321843b05264c648158c0f099e10440d98035000e340c296865d25aa074a03dc53300f34c9c967406788864b7202bc18100ce02bc02b828500f2015c03d80af00ce066c1238615188600bc905935d1db615b42f08d4b0c1e18bc0a2800680cf02bc03d805700f2091c03381770336036c1d8905d06ee11040178451250648242ac82c306ca13341d3860f0af60b9c72583c501f603444758439021a1aec50887290b023d7c4e440db805e001c31780fd031a463c46a40af84da01e603c80db1b9a015a03cc0af00ce01ec02b8177021e063484d8ec31eba179411d80790272001c7ae85c700c62eac172802f02ae1f0c3e388f711d2438c2988431212e1cf431f912682af2eac1d38465081a104484b8ee51cfe42b4168920882733d74089806309de04e48888e3b0ae602ec9ad8f368273185407e802f06fe1f0c47684f70f09043e02b80db1eba08ec55c812a81b702bc0c6807a815f02bc003843d204605dc07383c51426179a057c07b02ae03f4033802f02ee10d406d8653088241741b083770c3a02bc360872511d6018c29a832f06620c1c476929111d1036e09c807b09f2173c1fa807b086a055c03380630a62195c3cc87a10d861d041de8435075e03f406d810e82af05cc0038157025505ce095807b1fc200bc20388f6828b03f4564806b9d8e1602033c0670376019c886806b00ce05dc1dc88c50266335452e406780d6019c03d413982e601ea091c6bb0e721e641de865d06524482035c123233a01ac138412384d601ae0ce81a300f607540a2819d0246001c1d782690272026402b92d3026611ac1bb893d0a6e01ac48f41d5833a07540d1c133034507560a2819d00f6048c00383af04d2015c8a88139013210e496980ff13ea06ec4f289db0c8614dc1bc8cb2828b067403d8123000e0ebc13481390132015c969817703760514099846b01520ddc0ea85370b9e410447e806b81fa10e403541d580ae4b4c8a880c104d24c845cf4145800e0ebc8a8809908724b4c099846b057602a41bb81d50a6e173c82089d708960c1c0d7814483ab113c5da4123833a09a40918056837704cc744419d82ee06ec1374139827206069b48056824705dc8118f19087a0bb40548293051e048a09cc1390ca609ba09cc13902ee09a448a413980ae01ec0178177027229c432481810bf217a42b59282830305dc02b92d306fe04e432484410cda15142a08dbb250901ee03d8181233a09c20c0c26b00f7015c0c08ed702ee06740c0807a8347015c72d909b08d610442d19096833b015c9698181033a044c2ec855e8303068c0bb80a903aa015c134865306c219242208c0f014208140c080570c924a0c607865306c205dc84484b5166507560d18177037702a482e80570c92188460781bb2505048e0ea868b02461a34328855515cd07562cf916b15cd074e2e79146834704cc137407381c601cc07a419d833a3c440d141bb8ca60d8402b8649088249b42d38181830219b20d1c87300ae4544137419d825e21ca0c0c23915cd01ae3218cb280af060402b8fbf00d5060602b806b026648020b9c02f02ee23aa035c06b08b203c402b81518c3218ec31b8231047603d4126819d10b101ee2a9837d19d901ae446806b0ffe015c0b98f1100f6152c3848007201e4d3c76d81510e72171c0c0406b80d64f340314151a0ba11448048edb0c320bcc17c91350cce03d46808b6b17020ca4565406b80ae05cc82e83991f0601ec088888102a201ac00341518bda05420b9c07b02e6222c446812700c505ce03d8057111a068c4408ca5073212dc0979023022204ac003934f0e7205cc76d41a3911619040bb81a3074206ea035d0091db613542e3806a8377175c08841a3a04612dc003811106f20aa47078191a1963a6c31e41738b8e10c203dc17710fd015e0c8807b08b205cc02b893d00ae24fc3208177122601ec3dd88ce8323015c03d818d805e23d202bc07b005e1164078805704d223e403d80570ca6063202bc07b02ee015c4a088d3159e245a02bc057221a01ec3cd807b031b18349e0836080af116403d80f1005e05dc47c88eb11ee183402b8007204610f40c6806305020234476879f072a1c7c08883fb09ae00d4314418da0460ddc320860d02ee23ac1cc83a111da41ec0884057805e0ee402b407b911201ec8ce807b0c3e01ec003888d031a222a03dc07b0321066e7f0826c832321ec43c805b84aa016a03dc88902ee01ec134888b10fe223443b86e5211501ee03d8177032210f443f888d086e32bc7cc4191833601ee03d83cb111501ee0c8817711160d8443f8873111a001c43d81010c8a484c03d8bd900c60804440419182ae06440cdccc3111906467f0888a831f09a44ca418d8b9e4e8c2138f9883170f2c078418981de4ef20c0c43112d505de71c843f193e11a439191a1030200bc088806311da04ac3078176830f3b6c30c92de830b186412641838c1a08220c0c181193e21ea0c0d1a10e46327c0c08063110204049684181887e11a464f812a82ff26540178a8282f72a04017899282f3274c017894a82ef182483390f882eb1164078417384d203c20b7c5330a6e277a0b5c64504c9058621e84031f8d055e09784da829b11441e293bb05d6397209dc43d278d04e641b802f100904ae44a802f10e50446474802f10f904260808ac081b7)) (q (ReplayFast.packedGroup 6 0x1dc017807b130a0fc421480af0fa101ee03d803b079601dc7878077005e1bf438286f31e92387c4c3895f07f2076450f407b807637341e58077005e02bc03d8286815f00bc0f481f112c501ee37e87051e3a3d2470f8cfb130901de01d807704d221ea03bc0ff00ee00ec02b8269026a10bc329932d1c3e1d4476c92c280ef01dc01d83cb04d223040038e1f0ea23b6467c87c311d601ec08288f880f700ec13488c10796001c06d8e1e80ef00ec1e58007203a00ec13480631c3e1d3c78e901111f100ee01d8057126601dc01d80af128101de03b802f0076222a03bc07b007605e401d88d103c601dc806816f13e9036e3a786f30c8a4ab203dc0db007601ec4b98ff702fd01ee01d807b025a09d479488d109b603dc5af818f081604a407d842116e2022c0ed81af15822f6c306940081b70b84137407782de265201dc03b00ae02bc49a80570076221403b80570076096203bc03b00ae232c03b81ed0076015c498860d01b604244a440db80ae03fc32092ed0c1a243c09c911a80ef07b401d8057025a136c003807712c21e6c51f4077807607b409684db000e190402b80db00ee262a06dc03b03da2d3406d41ed83c600ec02b888500ae09620f2c80d005e20e20f1c07b03ee325a087c02f085a043a01dc03b04dd068e1dc86eb0d3d0656883814583da001a087c78f111100ee01d80af021e234c096842d1e4e2242087c03b00f602bc0f18145021e325c523410f943a043a0a2cc9703ba190c26d800700ef1b94023403b84de08341478077028a06540a2820d01de02bc01d82310526190c0d181fb000e025c0548f570b8e3b8c3a38996828b02bc01d82311c82079203bc0af0076083409688a702020a3c149864300f622f40a2807723ea47cc01f822d096a09242dc924f073a22349768916828b0834149820e80ef02bc01d820d025a08c41498643028a068c0fd8007006e02a427a82b700ee03d2118c1f7041908be0da8a68841b00ec03d80af192e136c0f2c00703470fc432181a3030f173c49f4145828a265c0bb89f681b346545a18bed166d00ee06c8643085a01ec0f28293051e00ec78a93d1030e36e499a908d0b8e073c83b9121111106561168195049100ee2168f27052607dc106820f045e001c34881fb006e02a401d84f500ed08be32183f11c3e068c3a785cf0de64ab4444420f972e08dc07a420d9e2a26920fdc1df0ebe2d0c60e919483cb0364216807b192e3c9c78a88a283bf2ccc5a28bee81b310b409684db000e387c3a88f0901b242320edc3930ade39f4972911f12a5063e124822f01e5022e1bf808a830f1e6457287a0811b2f940e88d0480f7015c03d808d131a234455380af19622aa2046c0af00ae01ec49a807b031e02340ef818700ae076c4c592f105d2260a0edc02f03b629f41dc8cc8830f063c04680af030d077e02b89cd005e2522046c08d00f6015c497408d80f6079402b81df12c2262c29990510f523c240468657027225ea0efc057196228fc828911d0f5204e4784808d1459063e02b807b031e24ba0edc96f14ee1e6c53e418f80ae063c03d90110f623e3c78788f081174dc4045418f80f63b9c068812d09b6001c219805720221ea476c8f09264a290c4b0417b850e1bf41ee8a111e3a10041ff921082f305e4806897280f702bc0c7807b02f62a14017899882f7063c03d817b00f6063c27c86450b3225ca0c7c07b015e25040ed807b031e264c80689f0831f07940ed807b11a232c40c7894b0c1a04220edc07b025a23440d78b5f04ea36220b7c60d158210043c740d996be009203dc1db00f610b40b78c9b01b246243a78f1d03f505be0ed807b03ca078c320842d1e4e077c4f780791dc604e40b741e583ee07920fdd05101b107de1478edb046222720edc1db193601ea0f6c3f10365079665f80f283b701ec320859900f6076c320842d1e4e078c45183f900f23b8c09c83090a6626aa0f1c2752729076e03d8f1511e901ee057807b127506ce0dd8eda80f702bc03d9107000e06cc883800712ce36a4665407b8c8610b4057893f07f20c2403d81db1461077e4b1900d136107764d9900d12c9076e1fc86430346287400384430069076620083ff2489075e02b898a815f09bc58380ae82af292c3af87fc810303fc32184490a9a4d7c799874f0ea21bac50886f302ae035406990d904ca22cc040820d01da3fa2007c00f002228a20eac3f114cd074e02b88f08377171c79941b39df644ba0d1c42d0a450676147828d1705066e79a80068303188422a908f2656343c0b3841b099e41c20abc3af08661a6a033c0e700cd02be057815711a104e62e385cf0271055e46781572056104431f80351dc5055e02b88ca815f02bc49e8157015e222a0abd1bd0416055c3b5874f035e13ca0abc0af00ae24ca057c0af1112055c057884504ee4c6460785710182228c610891e82ef034407390b302e73c0c0034157a37a08c40ab80af205610447e3800707e210ec34f87511e124c9449b4157815e036e02b8930815f036c057414581a2039c4148006815f190c0578145085a3b8c03c85c70b9e14dc29980070d3a25f20a2c0af00ae221209cc69d000d043e26d800681b709dc8de93710d7240ac98c8c0f046208b41088293082215ac7e380070b9e340c2a380a903a502be35c827726e246f4108822d0462) (ReplayFast.packedGroup 6 0x132058c225186101360268007016202e402088a70166010430680d3073e2702069c0b30082224c7ed873b202102ce02088a2816302c4806893b016600ec0f588d2816705dc07940b18082229c02680411fee228a04fce1f0ea23b643a78a11005e42cc06a80d30076085487c80b1016632ec6f0869303de1bc412d404d809a001c04f80b9a01a1bb4473409f809a01be003805f80821bb4449404da01e001c020804d1282229c6658e1f02ee171c3a7820f0de6082c459404d800e01048068e1f0e9e3c7480888a0808301dc01787c300ee00bc22b8041009a017c312809f017201bc47587c7076210bc7a780d711ee0acc80e839711da0dec13440d7805e01dc05c88d52296017a037c151073a110c1588f5300de0d2c2de83c0817301dc017809f079623dc02f83f9034502de069902c813f027c02f8077085e00bc80e878f11f1027e02f8077005e027c003405f80ee00bc47a8041202e013603b802f0f86013402f8077005e23543b5914b0e9e23dc78e901d20a223e2026c02f08ae01dc02680b700be010446a88f5022218641fb90bf03da23dc799845f0b8e03440ae80f4816f01dc01780d700bf01dc01787c3016e017c03b83b9005e0444475932d268a230205bc05f00ee039c05b818d07723d5c2e38077005e22fc99640b781ce17d48518ce51ce6083202fc07700be02dc01d802f0222001c475825d005e044400388eb1c9223da02fc077005e00ec020800700be4c5c04f804100ee00bc3e38a2911e9027e50e88f680bf01dc01781d5085e287c3a884e90e9e3c740038041016e189450e805f06160e4c0bf8549172229bc1538e71214e027c1df40b780ee00bc47a900f00ee00bc0ca88f680bf00bc03b8265267223a2026d2031079010603b802f11e602e402683f90c4a01dc217802f02e6001c020845d0ea23b6402f8fa1211d017e217804d07f200bc03b8625017205cc003804108ba1d4c38f87511e123b6407f805f1f5e3eac03b802f115623dc7b6862a80bf00bc03b805f11a901060208ebd056e038405b417380be01dc01786ed11a903ae0f68002817310bc02683f9005e01dc99b845d0ea61c6c38f87511e1213a476c805f11aa3ebc7ed800701d6135c7d0802f0172111447b40eb805e01dc47440b981e603d47f8818880bf01dc01788f301fe06041e5827100bd02de3e18383008202dc47680b91c7d017e075908f009a189403b842f005e033c039932b03a602dc0b984d9103e017c8148a0482e700bc03b804d0c4a03ac06780732656074c05b876b0eaa1df4847817304cb01dc217802f04d102de1bb838300820bf44768023016e38fa0f9c075000506060268077005e1dac3a88f09030103ae0f9901d01d507ce217804d07f200bc03b933708ba1d4478488f300ee00bc0c0c8c1005e44bc47b4173994615640f9859a81d701dc026802f266e10bc134404d80ee00bc02688f480bf09ec3108ca3049e4cac075404d809a20d430a827b1d9a4d7415f8181048e06ac347920900be05cc77580eb0b824532075d08f01d603d20c0c2bf0c2a03fc760817304e206020b9c07701fe10bc017933708c21d4476c8f091f5609ec87f802f145e171c35e88f6809b013413280ff08ae1864140827901a205cc1d885ed2376395c31c428180ee10bc017933708c21d4476c8fa104f301dc1328fd3005e035e07f8173000e035c46a426580ee11640f6800316a2115c30c900905e201dc217802f266e11843a787511e3a3c24132427181a205ca026c04d04e105ce21781730219013622b80730076116476d900927ca000c5a8804c84e301dc217802f266e11843a78f1d0ea23c248078265805e3b6c2e386bd04c9040e50e8a6280ef04b47948423205601dc10a808b825a09d4081926f01ee2c5c0cc829880ef04b413a808b00ee3422094c8e3143a2392045c42f01160b84473878f11c5022e2178129011501de0968076825304b407180f2811704b4794842104ea04a4081937105c2022c68e84850546122c3fd87eb0af20db41bb902884df09d40fb829684db461c60f91a884d744240fe8a3a84d340a447c417f805e05fc8288a8484cb2a048088a848423084468942599a3e3782122c5c701a2082c107409f81a2083203cc42d00f10216042809e81270114049424187e64a4a037c2a500dd05465068150827304e478d423f882e0412057c1cf015d031e50383b280ab0154063423b887a17ea08ec03b023908e601d80f0846f0f2c42a423180761f3a116c03b0425083e01d8240841b00ec12241f7807609c20f8c03b04d507b601d826c83d30d1439f41e3807634020edc03b1a35076602b8f4283a700ec924418f915207f4460417d83ce279a0bcc43d18ad057610a870680df0adc0374151856e178a09cca0d179504260be8c2a820b0edc59f40db87d62b42057cba10d6d01ee10a815c80ef4e0401dc05700ee221401d8269005e074c03bc0af007637341e5807b0c9201dc0178269203a18849418fe30ab248d4082897901b60fe450f874f0e5204244ad894522a62572084c03b079601ec05782690c4248d4082897900ee373406d83f90ac1036e01789650fb2261a057c15100ee00bc01d83cb015e14ac984802f0c8a41443c787a9080210a47cb924512bd02be01d83cb02a201dc01782870e0a3d2470f89892282261a03dc03b0796)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc27681a90c4609341e58fe701de027a045c08b0c460f2c22283b10162134426781650992176c58480b30c722d245c58b1b16f608944fe40b38cce16cc19940b18116188c24183cb049e09348a680f3051e46cc0458623049e120c1e5824d229a03cc14784450792015c1d882cd00f63d3c26383ef260a13349ab8f870eee048404080a11b823f446a6408b8c46120c240807b07960ec411b808b049a2d547a784c707de05b41678b75090e121422283b1227a34bc0f48f4b079219840708f7e81172d54268407b888a039203bc481059a0c52029c28d16ee0672014c0b1186d005e029801700ee01ec00783cb046e00a414580f70336049c14c402980f6014c014808b0166040c07941278332068a081c00f046e0f2c325914d1e722e8a059c05300f6003c11b844500ee02cc148826c8167014c03d800f046e0f2c22c80170052022c9a88f7926e209ac036806f174607cc32583cb088a1b3c00185f722de06242a186728117014c014807b1ef2022c3a88ed90e9e1bcc508800f26a210bc49f810305160f2c0a9408b801e4d447bc876b127d01ee0298f79111a01dc0b7802900a611640b9888880ef21dc0298f7911a600a4029800f26a210bc7bc878f00f500a6096827500a6005c1358077110e005c88f807700520e2c43e40298052001c699874f1e3a404402981131ef2049a00bc01700a6342c00b8275025a080c14c4029825a136c04540178052014c7bc81391112005c1fc815d111a21cc43a8887085213640039005079621e200bc0531ef2005c01481391112057444688730f661004215860d041202ca09cc05308b205ca059c881027221fa03dc1dd148d00a600780530796111414180171ef21164014807b12ae09b40f3829119c101ee00784450762116403d829104da02cc4544029802e00a414a401780a63de400b803b05160ab45d78bbf051605144548967128a259471782570f26413c831821f191d05165df828b19a232640a3821712aa413c4a1401780a6003c9a8842f051600ec7bc80f301a2038407b8145051a15340b1801683370a340fd8af5193233840df8cb482c700ec22285db023a07ec054803715ea47a498f8f5318ca198c3338b6d164e0f020a2c1630345014e026888b00a6001c00781451112173c029819a828b014c0a240d38392358a059c00116aa2c7482c405380a6194c06940538166014c58740b38366194c22c80b283a7326467681d1177506ee0fa824c81cb039495241b38ca601320d1cba5049106561e5800e831b110c7a541878f221ce20c0c42f201505fe2b3890107aa24ba0bbc61719ed05ce9a880071ef2403c094800f085205764398f271119054e45388e721f23d1c6f08cbb0432097a0a8c889008224c2094c0f11109049e45380771119040e446876b085e1d4476c930681af13c49a640d58c2618ea069c12d04dd02e630b9348816721cc445888523c6223204fcca126023062040c04101e101be05d8a54809b017c02088a500be0134217877900de2c3c4a0406f885e01343bc805f001e014c4a0404d80be013449e405f8102017c020806f2296224a040c64301fe017c020806f07f222fc03c92cf08be171c3a7875101a21bcc76c9121041e082c13381c9112101be02f804d0165017e02f804d001e0ee464a91d9161e24fa02fc215009a003c02991d9127e1fe43fa805e80a7039c07a83b108aa482c3108277165e389410884d102ce054c90f820d0bfa014a02fc3f901010136007806f009900567518e63002a03d2026c04d00be40344a0405f81a6013602f804d201a190c07f842f0892027c80b8edb0b8e1af43a38f330f420f441fb8f490e8a2a3418d8460813f403448b8aff1275017e026809f0082405c02f409f801e0ee4020809f0c3627ca04fc619008210bc04f83f708b60c243a7901313c5027e02088a7001e0ec4020809f1dd622642bb889a813f049c4ea4067991a0864647405388aa074c13b862124122cbc07a8e2509a64b9c168404d801e013431283f9085e027c806935f00a61d4476c844312821fbc13b80671f42092a033cb2f0762482426990d300ce43b204fc041114a003c02683f900a50136026809f127a003c204805307ee241204fc00f00df3b0c587405f912e0fdc0d9404d809a2504007840912120fdc029c45f03f23cca026d00d0082229400783b90c35005e4d9878f1369005600a87d4801f001c00b804d001e3de405c400f809a005c0078007161e4034376810314c10136037801780a63de40268053002e001c01d8e1f201a1d3c3a887f714223b6487c80b5124604e448b8cf911a5014e00b804d000e014c70f874f1422017c98c8571264243e202fc03b08aa1164665817700022d442e3820d165e13440a94053802e003c003900d013e061c4a040178076003c0268041002e228c7fb88a7262e00ec44c88ff1121005e06a800f960e003c02f80b9000d003e02f804d000e010422c803b201e035c84d800f0f3a28a400b80530001035e76d85c7013f4034665894080bf001c02f800707e2010430c8eef1db606ec452404d809a3de4003804d013e1bb4583812881a70104452409f809a001c04f8b071ef224e450e8936813f01347bc804d01a6001c70f81770e9e1bcc8de820b11661fc43f6809f01e5034e0268f7901a6035600380411146287445240d3960e) (ReplayFast.packedGroup 6 0x27a0bec28b00760ab205fc101017d01f62928126801f003c03e4173801e1d6a0b7c00f057905b6007856282d3003c6264165801e3d8206dc00f01b5058e0078d4a82bb003c34c4153801e4f0a0a5c00f0e69051e0079102828b003c8324143801e3d9209fc00f21c504e60078a28826f003c8014131801e3b72096c00f1eb104a60078542824f003c2484023801e008a046c4632676071c04640218cce0082092cbe3013d048610a80f0823b29a404f4029805204741118a22823b333c1148c8e80cf04746628066823b30d461b8217186100a60148c3c814b003c895854f091a146c3ad4005851a001404f402589d634d2009cd3500263802006c00d00762d8c082809f004a0292057c11d024208640578c4a82432d945ea411d9616070c0e4821917cd040e5a3811d0432040a072c0e5024237141108de88243039411382191ba904766cc8bf5038235aa052c105014a33b2082c28b03ed040e5858c5481cb320c634821b18e103665e08d9903962fd2006c00d0133047404f400d81b20264052803b03ee00341098e630b8619b42228bcd16f9036605280208133029404f8099015204b457340998a4e39940728105013e0294081922b22d60494090829301b2015c0da8f7b012207dc334842507ca4e7c20f809915f104966028c6c824302941f4809e820b399402b922b22d6492c20f80991a79039606c80a5013e0a340fb86690cc6040c08280e515ea027c07ccbc101f23122072c09f051a040c7328c05157a039405641059cca2c0c58280ac8207040c6028105024207440a58be88243366410b8da4820b072c59541039672087207cc2190d6503965818b131575036605281f701b21114293866c81b32c8c01d8c1b036902ee56b817d174e04945fd821f178502962a9828b013e214433380bb15be154c14580bb0cce027c1fe88510076029205dc03b14924f1489840a5a29a2df204cc137101202641c1890e81332024485406f8c4204fc0a1827b04a1007e00f802f0f65007e00f87c280bf16b4070404d88ae1092013cd2f013d007e00f8027013e214409e8143009a079c1468366809b009c00f809f10a204f40a18adf0cce05045b08c6518d6085c5b68d3e804f07dc00fc3cd013d0066614809e800b0a440024011801e19bc01384410989003e00780e5233a049c07280170032003c0728f79233a219430693c1013d003e0728011009a027c245847d0aaa46940078863101a213c29b80991825003e00782a100ae33f408140118022007c052805e809b01343db405f801e0dfc15082a5091611f422181048043027c06c829303a50066090802110de204400c806f00be2182037c021001e0a84008848b003e11f402b8cfd014a03e4094402182420084430919d0031008600b8018801f0084037800f091611f42a786c7104a02ea010c00f06fe0e64495836e80330484408802f1079003e0988019001e01bc090802f000e20fc2e7883c803301bc09080110042007c00c88151022173c16e41318242003c037848f08fa17fc0f68e04801f003c093c017101902ee247812108fa01bc2ff8e17106200ec700406f8262049c008848b003e029405d806e826304c43db80410fbd04c609c809f06fe00442458021003e11f400c84410262449423391f9072215445c2413982723f840f24139824e0044010801f0032010440b82dd08520484020878f1021049e7bc80e4817706e41bf82a5054602ea06cc0d9013d02ee1b780bb024e0dd2096c29314d1049e2cf85a7024d04a62aa8102824f027c008847d01562b9c01d815e801f003c3ef412186fe114c9014105a68e0d2c1c9854e8207122c00f81b901c102ae055809e81f30dfc15082a527ad03963e3802f0f6d03868cc809f81c2027c43b80f1013e21dc0178b0f1181038643b802f002e230204fc09f10ee00bc46088cb032a013204fc03b10ee00bc04f8cdc81874d3c3ca904f0f32091435e40bf817e4142059c549105902c654b8e2d0809027e09988c080b3188491a8058811729ac017897a80b3482c03d86491ef211141d892090c42115475b8f87013e392c2b98059020a17c202cc649088a18847c3920b076201ec7bc809f08aa392c07d85731d6e4d44058808b00b202cc09585d920dd02ce4b78971128e25b41fc838306b9016632484450c423e1c90583b1241201ec7bc809f0a3619b42e384551c9603ec2b98eb726a202c404580b30796030c0178059149a29f45008a730c5602d4868878a80b311142a680d1079201641738e9901f1030e01789cd136e27244e8899d085e0e0c1fc8ed481671884905807b1ef2192475b80b1026a447a058c649088a015c339864b018643c47c3409f818612440f8864a8117482c310923501163de4031408b9ef2139203dc07b0116005c1d88f4f08aa11441e58128811701ec1d88f4f059a115422b827d01822b6457b860e80f701ec04f81ff011501ee04f808b0c46120c1e5807b052202c407b81bb01e501ee8ce809f0c4601ec12789c5249e0a2c000409f8116188c24183cb02ca01b4126809f01630a448a680f2813f188c0b2824d07620b3424183cb03e2027c9ce8212813f022c10284ed0c46059412683cb1fce05a403d8445013e0f2498290c10162105478d40b187620fbc26684450792081411b85b1067a46640c7802f10ed027e045820502ca)) (q (ReplayFast.packedGroup 6 0x10ec035810a818b4684053406581460d8c032407d80fa466c7ae407d9eba003c25c85e508ca00c411e807d024e1154263407d890205cc06280f4806302247ae8057076a00c484d84ab00fa069c04f409580ae0422049c0570c21022604486150c6a3d74007810f2342341c2f081628113022430a8635001e115431d8093098e04b2049c6150c76043c84b8ee51ae502267ae800f006205dc0d64085801e043c30a8147010a18d40524085813e003c41d91511eba185402b8455024a02ac0d381950972024c0548085011218ec278843f0129042608485250a36009a00ece87184d003e00f8dcd021e015c00f848d028204f400e848708fe3d74052800f20b60382087c24302a50276307802f0bb1010664d810e802f010400b813300ae027443d818f0293403444a409d802e07b43628645026610a41f88ce3005e04cc33c83c300ce353c04e87d0809f026c47a4041802e013c09980410132015c0c792951111013e00b8099009e225494a88a2809f1914099804f030221ea00bc0170267015c33c82391109041e080878081bb03743da802f002e1f1206ec0dd0f8a00bc3da40dd8fba1ed404f8057193e467400480a90f960d7c3f8404382922b0c5638323158900b694688f6804b068431d400981ba02a43af8009052604cc04f80010f72467a004c009013e00b402b8017004900b60d9809e804b28d444240098ebe0374054809f035606bc00485a10a3615541458c2880130374082809f01521d7c61480a90ebe00940d780dd05260a440fe81ab0086056c004810702ce16ac73487b90b062f4401681e1180100b65f08b8f005a2f720d9c75f015230a20d7c09f001a1d7c06e80a9035e0a4461441af81523022012c75f01ba02a404f802501521d7c0ef809e835712d43af80a9013e077c04f84b50ebe037405480258526009206ec75f013e02a406e8bba8233039c1e4405f80262bd437c40198266015c14d8723013e02a400c805f19d216ac139405f803204cc02b829b00be16ac674405f8266015c14d80190e46027c0548e8903fa18946749237095e301c30040198266015c14d8723013e02a40fe8e891e32189400c8043035e017c30040198266015c391809f01523c6431280190026017e08c925480331c8c02b9035015206ac02f8018835f12e411d9261180d00960128be48357110402b8bea815b399429380ac82f705644b4411ba30e027a05ac30706f602d40bd811b26360f841ad419187ee0e1208ec479023901de20c807682133dec013402d805a042203ec14100f9014e02b805282c32b9c04f405189960142007c03b001d02be13f816107420444017872310fe02bc02b81ab10f204ec0038191046906ae057802f00ae37841298d4f10e90586391802f10fe02bc33c827f2046001c0b08111055224ac0c881aa82c312dc05740b1816a159405840af82c200bc13f812b11123f84234812f111610f40578006835709f47034161813600bc391887f0c8a04049a79213252a1e6443c81af111605840d541af8e4600bc43f83cb0402001c5ec8880835700bc661888a83532f1404f418981ce10f40c480f4834f2c9459681c3169506560559115004d03c6078887a8207190422688eb112a21ec81e80fd063902be28592e2801707dc05793f5001600ec5b380992276199c73081b5020502be0d3852d032a00ec5b38099227612e473080ae834f4fd40058afd032a00ec5b3913b013206a40e781a68353319404c41a797ee08645d4419d97ca070c6094195832a066e33381f6832b4fd400581b500762d9c5a3407d898601f20c7c8f1008221ea0bec66d078e11145e6417b94221d3c365872f24b20f4c819416b800e23a415488ea82af2b7c04c41138cce07b204ac12d0849016622992b4809f02540ab827f03da01640278f25000d013e13f81ed012a04040ab80590132044c01d801f04a609540274113a58e10a4003404f805e2224310802f04fe1b348048edb009e12ac2f090ef02c625dc1878980812b00bc446827f022609f40ab810102f6484c8278f9704163eec0b5809516ba17141f7415782ae0404089802f04fe00ec02b8619031e263c13e8645113a093c105819504c605f449741958c323b6c80490a111ba28520c7c15704fe07b402b8113026a052a0abc09902ae015c017827f253617540f6818f00b2260a0c7c157005e026402b9295131d05f637a901082af00bc0eb40998076055c04c88d482b300bc43c4157805e00ec43c41538c42115400f936702a6426c2b48edb1e42069c0a2c0151249000e00190df1b650476240830d0289042624c82d9021101a65fb8ba904423052033c063002e027c4978133210e334c02b8c03193e02a2029c4410ce9010e02184b923e600a48ce80008087010c25a815b001606f47348049079e00a4003809f035e01a2021c66f005300ec14580210052027c8c68dc302b22b72014c28b013e0a64428803b02ae014c0548b0d15ea1994333866b032a2bc401481ab1b390086033817d0086027c428802115bd019e03385bf0912120c0be8043051a0a2c01d8057002e068c5dc81b7023a4ed4674893080cf05f4021828b013e214401d8213229a006c0148667045d010e01d8dc30516027c4288b0d031e010c0148e6300cd065601d8667068a2c8c7d1918a831f080c5948b0d006e2ec4146828b0642) (ReplayFast.packedGroup 6 0x4c42e380d100ae1e1c3f1801d034213f4006805508a60c442128e950086022c003817f205d01563f18057074601543a4809e803b1f8c33485ed0cc600942f5866701ae00ec00f813100ae18ec1f383eb01b61094294831100ca0e8c02a809f26960072032c057029d013630c81f721de18dc13090a101ae00ec00f91bb0cd204c43338663183601348c581e30192019407b828b22ca047470c4065a2aa03bc7dc830d0fe60d22026c6370cc6199c06b803b003e04c433490ef04c246ec850805700d601c40328e95267a4e440748161001a05fc06480cb0a520134028406b81ee0a2c0f8406987d60f9c01d801f01aa059409b831280c71f5c5ab4061831a306a01ac0e5006a070c598405380763d2c1714029805207da011c3b12665005e00b802f004500d601a8c388083010410e40518132015c09a8710804b00ec60d905a80172d0c02881e7039e07047008d8f0132002c70b805300922b6c0124053839e380401d81e70016385c04c81c11b1e057c23d937d1bae086c6f540519686079c0ce8c03007602640058c1500a2057c23d937d17ee086c5fe40518132012456d8068808f02bc446404181f2072c0e68bf9042e036201ac035044e08646cd403598c6086c62c401d94b200d40e8801c806b2f2460681c717bd00ce01793b0802f005c4464015a01202e427884c9002a0612008c01111e223e443d80310291004601888950082004401980068023011c47c88f50062225443d80351f06004447988d5030e3f6a01ac8f911ea183443d83b90062225407e80511b7600d44798201041223b2028c17510f5011e43d8459201e048446a404188b223dc43d812111aa030c47c401190f600c444a80fd008223b402388f50066001c1fa80510022014c4118e3f0eae025c93982a71a761dfa029c0511f0623cc008804711ea00cc003804111da0b1c1ca887b0062225407e807311f223ac9198075115613641fa860d089a1e442ae8edf1a2207bc3c5877b0f52165c31483190b8e18c431f805280a3011c47a8033000e00c447c88f71c72040a023c04111da1864775840d2521010643d8031112a03f447c8041201e12dc09d88f711e6001c320843b1c720ebc16288ea808321ec018889501fa23e40c188f48023110447c80110bde23d423492910c1a21ec44a88ed01fa011a008cf8311f2008c3e180111c7223d430683cb10f600c444a80fd00e60b0402388ed072a0b1c947804125160bec03a8782808f082447c4041872a0b1c71e90b9251e4a2c17d808f00ee01d4282403590f600c444a80fd000e10d447a83f5075e23e422680230f861f0406e88e909ae377c0838e2f220a4d3c2e385cb0ba601fc1f080ed0e2e1aec12088eb0cde027c09484bd021a02fc0d880b68067116443d818b087a00c422c889511f223dc078864108ca039c509811901ea031c1c880b111d900c60c7812f1e2200cc47c887b0062063c09780f301c603dc06787c300ae00b447a8619240205b42be83ed19b100ce0c78fe1031e003c47a802d91ee190c01688f1031e04d47de8a1d000e136c46a402d90f623dc21d80ff00664fac44a8041005a23547d785d10f321e7c508871f1f0a207430390d8805b23cc01688eb087a0ec443d843b01ce046401a80f51d7a030c1538f3100c223a447c87a109ae0fec904871d1a2d010643d803327d6225407f872300823c64239818880831c8c475845901e2091c31092d3204623b41bb8d22806721ec47b800707ea173c02088f300661e6c47c40418b9e0fd41d78643087600b451c804711d603443cc87a10f3e10fc07a86c30e8201841de8ab9054e225489090bb012e0c141a5837707363df44744033800e0ebc321843b01fe1c8c96988eb11da08ac09140318cf20202016d22f0f423d24016887b0ed623c2016c653245e1e7c3d08727005a07dc21b85310c860c5c31285830062001c2ab803301ce23543c688ab223e23a40bc88ef1bf900ce1bb8ea1078a171c15390b506560444183839511d900c6298850b18e500b643d922f0f421d0436187991e3a03fc21b8531062e190c8908079021a23c4068812f112a414447c8621005a001c1d785cf21aa4a9a016c14d01e900ae03d8604804f222c020888c804b375c1108c848047005c47c401d99fe07245e4400f80ae1854087800f003a008c0a38203107600945d5865f014a0a4407090870151008e087801d1eba1854103802301ea402489b8b8c8047069431d401d9eba003c08780570112008c2068411087e425c01385e50be604fc084861508aa18ec051802b003a02aa013cf5d004e466c30a8027004610f421f90910112024c208909700a21034042810f00ae115401680ab1caa00cc71d8031005e018c47b4065a08a18ea031c02f00c623ac0b585311be900c604480930046104484b843d00ae00b40878027010a3d74050803080670dac1f7403182f602ac769857f18362f5a016c6150c76009c0cb8023087e009c02280a70106015c05e8c26804f02240118411012a425a011c08900ae008c084808900ae008c01381a9010e425c32881b88047185431d8f5d097200c472d84650112024c042800f021e185402b845502ba01f427881970a0205cc09680650156025c0228e1d018a0e9c19b842501f6047c11f8033004642b4068802d005e028434a402d8c1e309401680a1112a))) (q (q (ReplayFast.packedGroup 5 0x1072001c62104f601bc15f806d00061a240c9812d003a004a001c06f20ea00dc0018233003d000e001809e807708440b7403988aa00343108ca30a1239dc1f74031800200c2012c001004900de0a9827b028500d60008110804b081c01240278272054a010c00102e221d200ec4b1003d000601380008007007401280030041001600280b2803f001412c4017800a05a2004c005262d000e0e680168003001401a809f0002446457a801e800300d401c8003000a027c0048045217a00046178d85033e00dc03185188007001401c8b6303ce2bcc0aa81fd000500e6002803500be027a01ac75f000a046a015c477090600aa014c0051e3500760028c6e8033006400e8027800a045a00ec027001e013a00cc019003a009e008802f008d00960028db28043001469a401380262bd400286f9013d004e0028013013d007600e800515dd007600292d326d20304617809d0255006e0138884802f0014700400d800a2d42005c0050cdd0026627800583e2041407b81f1000a003401d8099013e00245fe800b179e08941118217182a2ea457080cb1cc5002e0058009813e003404c803b00122d9c0ed916921ee400423d9115161a02a4030821300690026004800d013e005c1498b84801300241a38345033602645be805315bd005e0068abf002e2f1a002c09f0036003404b808d01320014089801d16fa07140778c98800b025c00d800d03be00840cc803b000a0a4c0d1402183fe00840fb401d801a341404c8d91044a35da005c1db0015006e0ed8097001700fc04f803b2262002a00bc00d157e2db463f400b801a002c6df80d317e1003604f875f002e39948b5922b03e2006c7bd81b515ea149c048800d03fa00a2006c293001a08c4862834f10da1fcc240847900760ac4179916300d218ea00dc01d1ef606d4244801b0459007601d8b6302ad005e3af801703ee00ec012844700722bd40da801b003a398c5b9866c803b026401d80bb003a010201cce65200200e41a880872471009601e81f700763dec7f3852716c6458c012403d83ee02a404c803b076211147f38b63157a02b2012c099164600ec0be80ba803f002c6d9401783e2005c014401d8036306c7478aec802f07c400b81f7051603ca00bcedb03ee00ec02b85ed0cd2199c2f58025003a108406480cd1d1e03a41a88049007a1f8c30c90a10c76003400f8e95002d007e3348667003a10842f680250076032474783510c3242843f1805702fd005e01d801f00a203dc08f815d002d007633485ed0cc6009433380d70076007c098801d061a0d44130804b21de4e44780401d809a19a42f68663004a00ec33380d7003e) (ReplayFast.packedGroup 4 0x1626a84d71e1a00d2001c0030036000c008802f111a00140ac8009252a004a004c00300220014017888d110a002443f842b1e4e011c22b800b00ce003476d8d4f0c32405c0a2400b8006004401793cd111900260018011005e1ecc44680050012004c00593cd00cd002e01485490c9a002c00a80168013000c008800500b60562002c0090006004401788850796001c4468025000a405403340258006004401788850796001c214888d0f1e004a004c003002200bc43f88850796001c214888d0c8a387c3c7874f0ea6004c78e871b0bde19f47fc83df001200d40c884d50c79002630c8003002200bc79082de8007002400e803f0006010c06f80468013000c0218047005e1ecc4428025004e00cc0048649250621fc2b880b51101009601788850006010c0238067004a00d47db885c804b019c88f8021247e00943d28012804b00bc0a588531115000e80e80310006019c01c804900ea48fc012402d8202006401b8c47022a00d471c803c80030004016401180020042024c00101d5011e000812a808b00040504043800204d2020c0010f8500fe00088f0807b0004475403b8002225201bc00111e5007e00088ec803b000443d401b80020044017801a8027026c00088f480074074037827b006e054449680130076000a009c62104f6)) (q (ReplayFast.packedGroup 2 0x4174324928303b2024c2588621001e0064011802b00b235ca002c003000a00bc4468645003216640334005805e000c00c8067001e004c004812f008e04043d28021008a3c3c33b92250dfe1c041eb83e30bb23c2438f8005051218a412a85c702b207649f4888b25ae001a004c003001e3b5c019805d008d) (q (ReplayFast.packedGroup 1 0x4400780010025001e00280110c4200c401d801d01fa010400181d901261924258928320ba0ddc0038dbb027e007c01683e1252d001e00180050022) (ReplayFast.packedGroup 0 0x38003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27983 : (runProg 6 (evenMask 217) (s27983,get4 s27983 0) p27983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h31 h64 h72 h76 h78 h86 h87 h91 h92 h93 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s27983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4156 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5377,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u45 Z2301 45),(R Z7006 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z5784,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2511 113),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4871 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1888 u108 108),Z6294,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2674,Z7419,Z2674,Z2674⟩,Z3616⟩,⟨⟨Z1001,(R Z5174 u78 78),Z1001,Z1001⟩,⟨Z2055,(R (R Z6698 u64 64) u128 128),Z2055,Z2055⟩,⟨(R Z2839 u87 87),(R Z7602 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,(R Z5441 u86 86),Z1317,Z1317⟩,⟨(R u109 Z2326 109),(R Z7099 u31 31),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z272,(R (R Z4780 u8 8) u72 72),Z272,Z272⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5843,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩,⟨⟨Z758,(R (R Z4887 u8 8) u72 72),Z758,Z758⟩,⟨Z1953,(R (R Z6398 u64 64) u128 128),Z1953,Z1953⟩,⟨(R u113 Z2718 113),(R Z7448 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3671⟩,⟨⟨Z1028,Z5200,Z1028,Z1028⟩,⟨Z2092,Z6904,Z2092,Z2092⟩,⟨Z2870,(R (R Z7644 u31 31) u92 92),Z2870,Z2870⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1356 u92 92),(R Z5502 u86 86),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2358 109),Z7191,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z4803 u8 8) u72 72) u86 86),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1782,(R Z6072 u31 31),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7347 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4903 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1985,(R Z6552 u92 92),Z1985,Z1985⟩,⟨Z2762,(R (R Z7485 u64 64) u128 128),Z2762,Z2762⟩,Z3713⟩,⟨⟨Z1098,Z5243,Z1098,Z1098⟩,⟨Z2178,Z6935,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4009 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4700,Z141,Z141⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),Z5651,(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7234,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3189⟩,⟨⟨(R u76 Z489 76),(R (R Z4834 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1861,Z6174,Z1861,Z1861⟩,⟨Z2650,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z2650,Z2650⟩,Z3546⟩,⟨⟨(R Z960 u27 27),(R (R Z5097 u78 78) u86 86),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2022,Z6634,Z2022,Z2022⟩,⟨(R u23 Z2802 23),Z7576,(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3773⟩,⟨⟨(R u23 Z1161 23),Z5290,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2223 43),Z6966,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2973,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2973,Z2973⟩,(R (R Z4034 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4166 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5402,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u45 Z2312 45),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2998,(R Z7813 u31 31),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5791,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7294 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4875 u8 8) u72 72),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1913,(R Z6312 u92 92),Z1913,Z1913⟩,⟨Z2678,(R Z7424 u92 92),Z2678,Z2678⟩,Z3620⟩,⟨⟨Z1005,(R Z5182 u78 78),Z1005,Z1005⟩,⟨Z2063,(R (R Z6710 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2844,(R (R (R Z7611 u31 31) u64 64) u128 128),Z2844,Z2844⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4356 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R Z5480 u86 86),Z1327,Z1327⟩,⟨(R u45 Z2330 45),(R (R Z7128 u30 30) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z4784 u8 8) u72 72) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1742,Z5868,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩,⟨⟨(R Z775 u75 75),(R (R Z4891 u8 8) u72 72),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1962,Z6452,Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R (R Z7453 u30 30) u31 31),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩,⟨⟨(R Z1039 u92 92),(R Z5209 u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2099 u72 72),(R (R Z6916 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2878,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2878,Z2878⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u91 (R Z1407 u75 75) 91) u92 92),Z5609,(R (R u91 (R Z1407 u75 75) 91) u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7201 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4807 u8 8) u72 72) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1818 107),(R (R Z6097 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩,⟨⟨Z904,(R Z5068 u78 78),Z904,Z904⟩,⟨Z1990,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1990,Z1990⟩,⟨Z2774,(R Z7503 u30 30),Z2774,Z2774⟩,Z3739⟩,⟨⟨Z1105,Z5270,Z1105,Z1105⟩,⟨(R Z2203 u108 108),Z6940,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2947,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2947,Z2947⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4711,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1558,Z5762,Z1558,Z1558⟩,⟨(R (R Z2484 u108 108) u128 128),Z7244,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3203⟩,⟨⟨(R Z510 u78 78),(R (R Z4859 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1866,Z6218,Z1866,Z1866⟩,⟨Z2654,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2654,Z2654⟩,Z3560⟩,⟨⟨Z989,(R Z5117 u78 78),Z989,Z989⟩,⟨Z2032,(R (R Z6649 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2815,(R Z7580 u31 31),Z2815,Z2815⟩,Z3799⟩,⟨⟨(R u23 Z1203 23),Z5301,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u107 Z2235 107),(R Z6972 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2979,(R Z7764 u92 92),Z2979,Z2979⟩,(R (R Z4039 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4180 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1284 91),Z5412,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u109 Z2316 109),Z7032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R (R Z7832 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3321⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4879 u8 8) u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u109 Z1930 109),Z6332,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z7430,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3637⟩,⟨⟨Z1009,(R Z5187 u78 78),Z1009,Z1009⟩,⟨Z2077,(R Z6766 u16 16),Z2077,Z2077⟩,⟨Z2852,(R (R Z7632 u64 64) u128 128),Z2852,Z2852⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4448,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1340,(R Z5487 u86 86),Z1340,Z1340⟩,⟨(R u45 Z2334 45),(R Z7173 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u23 Z314 23),(R (R Z4792 u8 8) u72 72),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1768,Z5962,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z7328 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3380⟩,⟨⟨Z813,(R (R Z4895 u8 8) u72 72),Z813,Z813⟩,⟨Z1967,(R (R Z6490 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2748,(R Z7458 u30 30),Z2748,Z2748⟩,Z3686⟩,⟨⟨(R u29 Z1051 29),(R Z5218 u86 86),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2887 u128 128),(R Z7658 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4636,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 (R Z1412 u75 75) 91),Z5615,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7218 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z459,(R (R (R Z4811 u8 8) u72 72) u86 86),Z459,Z459⟩,⟨Z1833,Z6110,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩,⟨⟨Z908,(R Z5085 u78 78),Z908,Z908⟩,⟨Z1994,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1994,Z1994⟩,⟨(R Z2783 u86 86),(R (R Z7531 u30 30) u31 31),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3759⟩,⟨⟨Z1114,Z5274,Z1114,Z1114⟩,⟨(R u43 Z2210 43),(R Z6951 u31 31),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2959,(R Z7708 u31 31),Z2959,Z2959⟩,(R (R Z4025 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4728,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5766,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2495 49),(R Z7253 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R Z4863 u8 8) u72 72),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1873,(R Z6236 u16 16),Z1873,Z1873⟩,⟨Z2663,Z7399,Z2663,Z2663⟩,Z3585⟩,⟨⟨Z993,(R Z5154 u78 78),Z993,Z993⟩,⟨Z2046,(R (R Z6670 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2821,(R (R Z7588 u30 30) u92 92),Z2821,Z2821⟩,Z3813⟩,⟨⟨(R u23 Z1210 23),Z5308,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2243 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2986,(R (R Z7774 u30 30) u31 31),Z2986,Z2986⟩,(R (R Z4043 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4189,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1310,(R Z5435 u86 86),Z1310,Z1310⟩,⟨(R u109 Z2322 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨Z267,(R (R Z4776 u8 8) u72 72),Z267,Z267⟩,⟨(R (R Z1676 u92 92) u128 128),Z5828,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4883 u8 8) u72 72),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1946,(R (R Z6346 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u49 Z2700 49),Z7440,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3653⟩,⟨⟨Z1021,(R Z5192 u78 78),Z1021,Z1021⟩,⟨Z2083,(R (R Z6828 u64 64) u128 128),Z2083,Z2083⟩,⟨(R Z2864 u64 64),Z7639,(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1351,(R Z5496 u86 86),Z1351,Z1351⟩,⟨(R u45 Z2338 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z344,(R (R Z4796 u8 8) u72 72),Z344,Z344⟩,⟨Z1778,Z6022,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z7338 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3420⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4899 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1980,Z6520,Z1980,Z1980⟩,⟨Z2755,(R (R (R Z7467 u31 31) u64 64) u128 128),Z2755,Z2755⟩,Z3707⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5238,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2155,(R Z6928 u16 16),Z2155,Z2155⟩,⟨(R Z2892 u128 128),(R (R (R Z7666 u31 31) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1431,Z5639,Z1431,Z1431⟩,⟨Z2435,Z7227,Z2435,Z2435⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z480 u12 12),(R (R Z4830 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1853,(R Z6140 u31 31),Z1853,Z1853⟩,⟨Z2646,(R (R Z7367 u16 16) u30 30),Z2646,Z2646⟩,Z3495⟩,⟨⟨(R Z931 u86 86),(R (R Z5093 u78 78) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z2017,(R (R (R Z6625 u31 31) u64 64) u128 128),Z2017,Z2017⟩,⟨Z2787,(R Z7568 u92 92),Z2787,Z2787⟩,Z3763⟩,⟨⟨(R u23 Z1154 23),Z5280,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2217 43),(R Z6962 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2965,(R (R Z7732 u64 64) u128 128),Z2965,Z2965⟩,(R (R Z4029 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4755 u8 8) u72 72) u78 78),Z194,Z194⟩,⟨Z1608,Z5776,Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R Z7261 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3211⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z4867 u8 8) u72 72),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1882,(R Z6270 u16 16),Z1882,Z1882⟩,⟨Z2669,Z7412,Z2669,Z2669⟩,Z3596⟩,⟨⟨Z997,(R Z5166 u78 78),Z997,Z997⟩,⟨Z2050,(R (R Z6686 u64 64) u128 128),Z2050,Z2050⟩,⟨(R Z2835 u87 87),(R (R Z7597 u30 30) u31 31),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3823⟩,⟨⟨Z1219,Z5312,Z1219,Z1219⟩,⟨(R u43 Z2248 43),(R Z6997 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2990,(R Z7783 u30 30),Z2990,Z2990⟩,(R (R Z4047 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4157 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5378,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2309 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2995,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z5786,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),Z7288,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3248⟩,⟨⟨(R u109 Z657 109),(R (R Z4872 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1889 u108 108),Z6302,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2675,Z7421,Z2675,Z2675⟩,Z3617⟩,⟨⟨Z1002,(R Z5178 u78 78),Z1002,Z1002⟩,⟨Z2057,Z6702,Z2057,Z2057⟩,⟨Z2840,(R Z7603 u30 30),Z2840,Z2840⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4308,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,(R Z5442 u86 86),Z1321,Z1321⟩,⟨(R u109 Z2327 109),(R Z7109 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R Z273 u8 8),(R (R Z4781 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5857,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7320 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩,⟨⟨Z764,(R (R Z4888 u8 8) u72 72),Z764,Z764⟩,⟨Z1955,Z6428,Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z7449 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩,⟨⟨Z1031,Z5203,Z1031,Z1031⟩,⟨Z2096,Z6905,Z2096,Z2096⟩,⟨Z2872,(R Z7647 u92 92),Z2872,Z2872⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4592,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1357 u92 92),(R Z5503 u86 86),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2360 109),(R Z7192 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z4804 u8 8) u72 72) u86 86),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1784,Z6074,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7349 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5057 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1987,(R Z6554 u92 92),Z1987,Z1987⟩,⟨Z2768,(R (R Z7488 u64 64) u128 128),Z2768,Z2768⟩,Z3715⟩,⟨⟨Z1099,Z5244,Z1099,Z1099⟩,⟨Z2180,(R Z6936 u92 92),Z2180,Z2180⟩,⟨(R u113 Z2937 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4704,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),Z5652,(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7236,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3191⟩,⟨⟨(R u76 Z499 76),(R (R Z4835 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1862,(R Z6194 u92 92),Z1862,Z1862⟩,⟨Z2651,(R Z7379 u16 16),Z2651,Z2651⟩,Z3547⟩,⟨⟨(R u91 Z970 91),(R (R Z5098 u78 78) u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2025,Z6638,Z2025,Z2025⟩,⟨(R u23 Z2805 23),(R (R Z7577 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3793⟩,⟨⟨(R u23 Z1164 23),Z5291,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2224 43),Z6967,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2975,(R (R Z7744 u31 31) u92 92),Z2975,Z2975⟩,(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4168 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,Z5404,Z1254,Z1254⟩,⟨(R u109 Z2313 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R (R (R Z7814 u31 31) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5792,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7295 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4876 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 Z1918 109),(R Z6318 u31 31),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2679,(R Z7425 u30 30),Z2679,Z2679⟩,Z3632⟩,⟨⟨Z1006,(R Z5184 u78 78),Z1006,Z1006⟩,⟨Z2066,(R (R Z6712 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2846,Z7619,Z2846,Z2846⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4359 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1330 u30 30),(R Z5482 u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z7137 u30 30) u31 31),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4789 u8 8) u72 72),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1754,Z5869,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z7324 u16 16) u31 31),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3373⟩,⟨⟨(R Z776 u75 75),(R (R Z4892 u8 8) u72 72),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1964,(R Z6456 u92 92),Z1964,Z1964⟩,⟨Z2731,(R Z7454 u30 30),Z2731,Z2731⟩,Z3682⟩,⟨⟨(R Z1041 u92 92),(R Z5214 u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2100 u72 72),(R Z6917 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2879,(R (R Z7652 u30 30) u31 31),Z2879,Z2879⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),Z5611,(R (R u91 (R Z1409 u75 75) 91) u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7215,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4808 u8 8) u72 72) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1819 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩,⟨⟨Z905,(R Z5071 u78 78),Z905,Z905⟩,⟨Z1991,(R Z6586 u30 30),Z1991,Z1991⟩,⟨Z2777,Z7507,Z2777,Z2777⟩,Z3741⟩,⟨⟨Z1107,Z5271,Z1107,Z1107⟩,⟨(R Z2204 u108 108),Z6942,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2949,(R (R Z7697 u30 30) u31 31),Z2949,Z2949⟩,(R (R Z4019 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4716,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5763,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2486 u108 108) u128 128),Z7246,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3204⟩,⟨⟨(R u43 Z525 43),(R (R Z4860 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1867,Z6222,Z1867,Z1867⟩,⟨Z2659,(R Z7393 u16 16),Z2659,Z2659⟩,Z3561⟩,⟨⟨Z990,(R Z5148 u78 78),Z990,Z990⟩,⟨Z2041,(R (R Z6650 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2816,Z7584,Z2816,Z2816⟩,Z3800⟩,⟨⟨(R u23 Z1205 23),Z5304,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2236 107),(R Z6973 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2983,Z2983⟩,(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4182 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1305 u93 93),Z5413,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2317 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),(R (R Z7839 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4771 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1665,Z5807,Z1665,Z1665⟩,⟨Z2522,(R Z7301 u16 16),Z2522,Z2522⟩,Z3323⟩,⟨⟨Z724,(R (R Z4880 u8 8) u72 72),Z724,Z724⟩,⟨(R u109 Z1936 109),Z6334,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2686 49),Z7432,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3639⟩,⟨⟨Z1016,(R Z5188 u78 78),Z1016,Z1016⟩,⟨Z2078,(R Z6775 u16 16),Z2078,Z2078⟩,⟨Z2853,(R Z7633 u92 92),Z2853,Z2853⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1342,(R Z5489 u86 86),Z1342,Z1342⟩,⟨(R u45 Z2335 45),(R Z7175 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3080⟩,⟨⟨(R u23 Z317 23),(R (R Z4793 u8 8) u72 72),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1771,(R Z5990 u92 92),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z7330 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩,⟨⟨(R u76 Z822 76),(R (R Z4896 u8 8) u72 72),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1969,(R (R Z6492 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2749,(R Z7459 u30 30),Z2749,Z2749⟩,Z3688⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z5219 u86 86),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6923 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2888 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R (R (R Z3978 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1424,Z5623,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7219 u31 31),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3158⟩,⟨⟨Z466,(R (R (R Z4812 u8 8) u72 72) u86 86),Z466,Z466⟩,⟨Z1837,Z6122,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩,⟨⟨Z923,(R Z5086 u78 78),Z923,Z923⟩,⟨Z1995,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1995,Z1995⟩,⟨(R Z2784 u86 86),(R Z7536 u30 30),(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3760⟩,⟨⟨(R u23 Z1149 23),Z5275,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2212 43),Z6959,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,(R (R (R Z7711 u31 31) u64 64) u128 128),Z2960,Z2960⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5769,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u49 Z2496 49),(R Z7255 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R Z4864 u8 8) u72 72),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1875,(R Z6244 u16 16),Z1875,Z1875⟩,⟨Z2665,(R Z7401 u92 92),Z2665,Z2665⟩,Z3589⟩,⟨⟨Z994,(R Z5155 u78 78),Z994,Z994⟩,⟨Z2047,Z6674,Z2047,Z2047⟩,⟨Z2827,(R Z7593 u92 92),Z2827,Z2827⟩,Z3816⟩,⟨⟨Z1212,Z5309,Z1212,Z1212⟩,⟨(R u43 Z2244 43),(R Z6984 u31 31),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2987,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),Z2987,Z2987⟩,(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4191,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1311,(R Z5438 u86 86),Z1311,Z1311⟩,⟨(R u109 Z2323 109),(R Z7073 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z268 u8 8),(R (R Z4777 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5832,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R Z7307 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4884 u8 8) u72 72),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1947,(R (R Z6348 u64 64) u128 128),Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z7442,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3654⟩,⟨⟨Z1022,Z5195,Z1022,Z1022⟩,⟨Z2086,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2086,Z2086⟩,⟨(R Z2865 u64 64),Z7641,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,(R Z5498 u86 86),Z1352,Z1352⟩,⟨(R u45 Z2339 45),(R Z7184 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4797 u8 8) u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1779,Z6042,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z7339 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4900 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1981,(R (R Z6530 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2756,Z7475,Z2756,Z2756⟩,Z3708⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z5239,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2175,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1434 u12 12) u27 27),Z5647,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R Z2456 u64 64),(R Z7228 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z483 u12 12),(R (R Z4831 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,⟨Z2647,(R (R Z7368 u16 16) u30 30),Z2647,Z2647⟩,Z3496⟩,⟨⟨(R Z932 u86 86),(R (R Z5094 u78 78) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2018,(R (R (R Z6626 u31 31) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2795,(R Z7569 u30 30),Z2795,Z2795⟩,Z3764⟩,⟨⟨(R u23 Z1155 23),Z5282,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2218 43),(R Z6963 u31 31),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2970,(R (R (R Z7733 u30 30) u31 31) u92 92),Z2970,Z2970⟩,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1617 91),Z5777,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2508 113),(R Z7263 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z618,(R (R Z4868 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1884 u108 108),(R Z6282 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2671,(R Z7414 u30 30),Z2671,Z2671⟩,Z3613⟩,⟨⟨Z998,(R Z5167 u78 78),Z998,Z998⟩,⟨Z2051,(R (R Z6688 u64 64) u128 128),Z2051,Z2051⟩,⟨(R Z2836 u87 87),(R Z7598 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3826⟩,⟨⟨(R Z1227 u8 8),(R Z5324 u86 86),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2250 43),(R Z6999 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2991,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2991,Z2991⟩,(R (R Z4048 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4158 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5381,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2310 45),(R Z7012 u31 31),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2996,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z5788,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3252⟩,⟨⟨(R u109 Z659 109),(R (R Z4873 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1890,Z6304,Z1890,Z1890⟩,⟨Z2676,(R (R Z7422 u64 64) u128 128),Z2676,Z2676⟩,Z3618⟩,⟨⟨Z1003,(R Z5179 u78 78),Z1003,Z1003⟩,⟨Z2060,(R (R Z6706 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2841,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2841,Z2841⟩,Z3848⟩⟩,⟨⟨⟨Z35,(R Z4340 u86 86),Z35,Z35⟩,⟨Z1322,(R Z5476 u86 86),Z1322,Z1322⟩,⟨(R u109 Z2328 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3052⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4782 u8 8) u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5858,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7321 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩,⟨⟨(R Z772 u75 75),(R (R Z4889 u8 8) u72 72),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1956,(R (R Z6446 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7451 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩,⟨⟨Z1034,Z5205,Z1034,Z1034⟩,⟨(R Z2097 u72 72),(R Z6909 u31 31),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2873,(R Z7648 u92 92),Z2873,Z2873⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4604,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1359 u92 92),(R Z5505 u86 86),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7193 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4805 u8 8) u72 72) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u43 Z1789 43),Z6078,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3458⟩,⟨⟨Z883,(R (R Z5058 u78 78) u86 86),Z883,Z883⟩,⟨Z1988,(R Z6556 u92 92),Z1988,Z1988⟩,⟨Z2771,(R Z7492 u30 30),Z2771,Z2771⟩,Z3733⟩,⟨⟨Z1101,Z5245,Z1101,Z1101⟩,⟨Z2201,(R Z6937 u30 30),Z2201,Z2201⟩,⟨Z2942,(R Z7693 u92 92),Z2942,Z2942⟩,(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4708,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),Z5753,(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3193⟩,⟨⟨(R u76 Z500 76),(R (R Z4836 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1863,Z6206,Z1863,Z1863⟩,⟨Z2652,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2652,Z2652⟩,Z3553⟩,⟨⟨(R u91 Z971 91),(R (R Z5099 u78 78) u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2028,Z6642,Z2028,Z2028⟩,⟨(R u23 Z2807 23),(R Z7578 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3794⟩,⟨⟨(R u23 Z1167 23),Z5295,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2232 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2976,(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),Z2976,Z2976⟩,(R (R Z4037 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1278 u27 27),Z5406,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2314 109),Z7023,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7817 u31 31) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1653,Z5795,Z1653,Z1653⟩,⟨(R u113 Z2517 113),(R Z7296 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4877 u8 8) u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u109 Z1924 109),(R Z6320 u31 31),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2680,(R Z7426 u31 31),Z2680,Z2680⟩,Z3633⟩,⟨⟨Z1007,(R Z5185 u78 78),Z1007,Z1007⟩,⟨(R Z2072 u8 8),(R Z6715 u16 16),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2847,Z7628,Z2847,Z2847⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4364 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1338,(R Z5483 u86 86),Z1338,Z1338⟩,⟨(R u45 Z2332 45),(R Z7142 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R Z4790 u8 8) u72 72),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1755,Z5872,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7325 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3375⟩,⟨⟨(R u76 Z809 76),(R (R Z4893 u8 8) u72 72),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1965,(R Z6458 u30 30),Z1965,Z1965⟩,⟨Z2734,(R Z7455 u30 30),Z2734,Z2734⟩,Z3683⟩,⟨⟨Z1042,(R Z5216 u86 86),Z1042,Z1042⟩,⟨(R Z2101 u72 72),(R Z6918 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2882,(R Z7656 u30 30),Z2882,Z2882⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4628,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),Z5612,(R (R u91 (R Z1410 u75 75) 91) u92 92),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7216,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4809 u8 8) u72 72) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1827 107),(R (R Z6099 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩,⟨⟨Z906,(R Z5080 u78 78),Z906,Z906⟩,⟨Z1992,(R Z6590 u30 30),Z1992,Z1992⟩,⟨Z2781,(R (R Z7511 u64 64) u128 128),Z2781,Z2781⟩,Z3756⟩,⟨⟨Z1108,Z5272,Z1108,Z1108⟩,⟨(R Z2205 u108 108),Z6944,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2952,(R Z7702 u30 30),Z2952,Z2952⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4720,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5764,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2490 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u43 Z530 43),(R (R Z4861 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1869,Z6226,Z1869,Z1869⟩,⟨Z2661,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2661,Z2661⟩,Z3570⟩,⟨⟨Z991,(R Z5150 u78 78),Z991,Z991⟩,⟨Z2043,Z6658,Z2043,Z2043⟩,⟨Z2818,Z7586,Z2818,Z2818⟩,Z3810⟩,⟨⟨(R u23 Z1206 23),Z5306,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2238 107),(R Z6974 u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2984,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2984,Z2984⟩,(R (R Z4041 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4184 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,Z5414,Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R (R Z7847 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z244,(R (R Z4774 u8 8) u72 72),Z244,Z244⟩,⟨(R (R Z1673 u92 92) u128 128),Z5818,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),(R Z7303 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩,⟨⟨(R Z746 u16 16),(R (R Z4881 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1939,Z6336,Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3641⟩,⟨⟨Z1018,(R Z5190 u78 78),Z1018,Z1018⟩,⟨Z2080,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2080,Z2080⟩,⟨Z2856,(R Z7634 u30 30),Z2856,Z2856⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1343,(R Z5491 u86 86),Z1343,Z1343⟩,⟨(R u45 Z2336 45),(R Z7177 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u23 Z320 23),(R (R Z4794 u8 8) u72 72),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1774,Z6010,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3417⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4897 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1970,Z6506,Z1970,Z1970⟩,⟨Z2750,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2750,Z2750⟩,Z3691⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5221 u86 86),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2890 u128 128),(R Z7663 u31 31),(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R (R (R Z3979 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1426,Z5630,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7223,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z477,(R (R Z4828 u8 8) u72 72),Z477,Z477⟩,⟨Z1849,(R Z6133 u30 30),Z1849,Z1849⟩,⟨Z2628,(R (R Z7365 u16 16) u30 30),Z2628,Z2628⟩,Z3491⟩,⟨⟨Z924,(R Z5087 u78 78),Z924,Z924⟩,⟨Z1996,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2785 u86 86),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3761⟩,⟨⟨(R u23 Z1151 23),Z5277,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2213 43),Z6960,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2962,Z7728,Z2962,Z2962⟩,(R (R Z4027 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u91 Z1604 91),Z5770,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u49 Z2505 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3209⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R Z4865 u8 8) u72 72),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1876,(R Z6248 u16 16),Z1876,Z1876⟩,⟨Z2667,Z7406,Z2667,Z2667⟩,Z3591⟩,⟨⟨Z995,(R Z5157 u78 78),Z995,Z995⟩,⟨Z2048,Z6678,Z2048,Z2048⟩,⟨Z2830,(R Z7595 u92 92),Z2830,Z2830⟩,Z3817⟩,⟨⟨Z1214,Z5310,Z1214,Z1214⟩,⟨(R u43 Z2245 43),Z6988,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2988,(R Z7778 u30 30),Z2988,Z2988⟩,(R (R Z4045 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4220,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1315,(R Z5439 u86 86),Z1315,Z1315⟩,⟨(R u109 Z2324 109),(R Z7086 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R Z269 u8 8),(R (R Z4778 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5835,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩,⟨⟨Z752,(R (R Z4885 u8 8) u72 72),Z752,Z752⟩,⟨Z1949,(R Z6366 u30 30),Z1949,Z1949⟩,⟨(R u113 Z2712 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3658⟩,⟨⟨Z1025,Z5198,Z1025,Z1025⟩,⟨Z2087,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2087,Z2087⟩,⟨Z2867,(R (R Z7642 u64 64) u128 128),Z2867,Z2867⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4580,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,(R Z5499 u86 86),Z1353,Z1353⟩,⟨(R u109 Z2356 109),(R Z7186 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z348 u72 72),(R (R Z4798 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1780,Z6044,Z1780,Z1780⟩,⟨Z2575,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2575,Z2575⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4901 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1982,(R Z6542 u92 92),Z1982,Z1982⟩,⟨Z2757,(R (R Z7478 u64 64) u128 128),Z2757,Z2757⟩,Z3710⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5241,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2176,Z6933,Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7683,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5648,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R Z2457 u16 16),(R Z7229 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3183 u30 30)⟩,⟨⟨Z484,(R (R Z4832 u8 8) u72 72),Z484,Z484⟩,⟨Z1858,Z6158,Z1858,Z1858⟩,⟨Z2648,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2648,Z2648⟩,Z3498⟩,⟨⟨Z933,(R (R Z5095 u78 78) u86 86),Z933,Z933⟩,⟨Z2020,(R (R (R Z6628 u31 31) u64 64) u128 128),Z2020,Z2020⟩,⟨(R u23 Z2796 23),(R Z7570 u31 31),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3765⟩,⟨⟨(R u23 Z1158 23),Z5283,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2221 43),Z6964,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2971,(R (R Z7738 u30 30) u92 92),Z2971,Z2971⟩,(R (R Z4031 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5780,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4869 u8 8) u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1885 u108 108),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2672,(R Z7415 u31 31),Z2672,Z2672⟩,Z3614⟩,⟨⟨Z999,(R Z5168 u78 78),Z999,Z999⟩,⟨Z2052,Z6690,Z2052,Z2052⟩,⟨(R Z2837 u87 87),(R Z7599 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3829⟩,⟨⟨Z1245,Z5349,Z1245,Z1245⟩,⟨(R u45 Z2299 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R Z7787 u30 30),Z2992,Z2992⟩,(R (R Z4132 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5399,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u45 Z2311 45),(R Z7014 u31 31),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2997,(R (R (R Z7802 u31 31) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5789,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4874 u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u45 Z1892 45),(R Z6310 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,Z7423,Z2677,Z2677⟩,Z3619⟩,⟨⟨Z1004,(R Z5180 u78 78),Z1004,Z1004⟩,⟨Z2061,(R (R Z6708 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2843,(R Z7610 u31 31),Z2843,Z2843⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4352 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1323,(R Z5478 u86 86),Z1323,Z1323⟩,⟨Z2329,(R Z7119 u30 30),Z2329,Z2329⟩,Z3067⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4783 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1731,Z5864,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩,⟨⟨(R Z773 u75 75),(R (R Z4890 u8 8) u72 72),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1959,(R (R Z6448 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3677⟩,⟨⟨(R Z1037 u92 92),Z5206,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z2098 u72 72),Z6913,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2876,(R Z7650 u92 92),Z2876,Z2876⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4612,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1397 91),(R Z5507 u86 86),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2363 109),Z7200,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4806 u8 8) u72 72) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1815 107),Z6086,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩,⟨⟨Z894,(R Z5063 u78 78),Z894,Z894⟩,⟨Z1989,(R Z6562 u92 92),Z1989,Z1989⟩,⟨Z2772,(R Z7502 u92 92),Z2772,Z2772⟩,Z3735⟩,⟨⟨Z1102,Z5268,Z1102,Z1102⟩,⟨(R Z2202 u108 108),(R Z6938 u31 31),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2946,(R Z7695 u92 92),Z2946,Z2946⟩,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4709,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5755,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R Z2483 u108 108),(R Z7238 u92 92),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3202⟩,⟨⟨(R u76 Z501 76),(R (R Z4837 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1864,Z6214,Z1864,Z1864⟩,⟨Z2653,(R Z7388 u16 16),Z2653,Z2653⟩,Z3557⟩,⟨⟨(R Z985 u87 87),(R (R Z5101 u78 78) u86 86),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2029,Z6646,Z2029,Z2029⟩,⟨Z2808,(R Z7579 u30 30),Z2808,Z2808⟩,Z3795⟩,⟨⟨Z1201,Z5300,Z1201,Z1201⟩,⟨(R u107 Z2233 107),Z6971,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2978,Z2978⟩,(R (R Z4038 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4176 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1283 91),Z5411,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u109 Z2315 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),(R (R Z7822 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4768 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1654,Z5797,Z1654,Z1654⟩,⟨(R u113 Z2518 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3263⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4878 u8 8) u72 72),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u109 Z1925 109),Z6330,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7429,Z2681,Z2681⟩,Z3635⟩,⟨⟨Z1008,(R Z5186 u78 78),Z1008,Z1008⟩,⟨Z2076,Z6718,Z2076,Z2076⟩,⟨Z2850,(R (R Z7629 u64 64) u128 128),Z2850,Z2850⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1339,(R Z5485 u86 86),Z1339,Z1339⟩,⟨(R u45 Z2333 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z300,(R (R Z4791 u8 8) u72 72),Z300,Z300⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z7327 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3378⟩,⟨⟨(R u76 Z810 76),(R (R Z4894 u8 8) u72 72),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1966,Z6476,Z1966,Z1966⟩,⟨Z2743,(R Z7457 u30 30),Z2743,Z2743⟩,Z3684⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z5217 u86 86),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R Z7657 u30 30),Z2885,Z2885⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4632,Z88,Z88⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),Z5614,(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7217 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z455 u75 75),(R (R (R Z4810 u8 8) u72 72) u86 86),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u107 Z1830 107),Z6102,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩,⟨⟨Z907,(R Z5084 u78 78),Z907,Z907⟩,⟨Z1993,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1993,Z1993⟩,⟨(R Z2782 u86 86),(R Z7526 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3758⟩,⟨⟨Z1111,Z5273,Z1111,Z1111⟩,⟨Z2206,(R (R Z6945 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2958,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2958,Z2958⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4724,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5765,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2492 49),(R (R Z7248 u30 30) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z602 76),(R (R Z4862 u8 8) u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1870,(R (R Z6232 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2662,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2662,Z2662⟩,Z3581⟩,⟨⟨Z992,(R Z5152 u78 78),Z992,Z992⟩,⟨Z2044,Z6664,Z2044,Z2044⟩,⟨Z2819,(R (R Z7587 u64 64) u128 128),Z2819,Z2819⟩,Z3811⟩,⟨⟨(R u23 Z1208 23),Z5307,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u108 108),Z6978,(R (R u107 (R Z2241 u75 75) 107) u108 108),(R (R u107 (R Z2241 u75 75) 107) u108 108)⟩,⟨Z2985,(R (R Z7773 u30 30) u31 31),Z2985,Z2985⟩,(R (R Z4042 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4188 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1309,Z5415,Z1309,Z1309⟩,⟨(R u109 Z2321 109),(R Z7055 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z247,(R (R Z4775 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1674 u92 92) u128 128),Z5819,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2524 49),(R Z7305 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4882 u8 8) u72 72),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1943,Z6338,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7434 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3652⟩,⟨⟨Z1019,(R Z5191 u78 78),Z1019,Z1019⟩,⟨Z2081,(R (R Z6792 u64 64) u128 128),Z2081,Z2081⟩,⟨(R Z2862 u64 64),(R Z7635 u31 31),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4558,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1350,(R Z5495 u86 86),Z1350,Z1350⟩,⟨(R u45 Z2337 45),(R (R Z7178 u16 16) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z341,(R (R Z4795 u8 8) u72 72),Z341,Z341⟩,⟨Z1775,Z6018,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4898 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1973,Z6518,Z1973,Z1973⟩,⟨Z2754,(R Z7464 u31 31),Z2754,Z2754⟩,Z3694⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5237,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u128 128),(R Z7665 u31 31),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (R (R Z3980 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4676,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1428,Z5636,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7225,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z478,(R (R Z4829 u8 8) u72 72),Z478,Z478⟩,⟨Z1850,(R Z6134 u30 30),Z1850,Z1850⟩,⟨Z2645,(R (R Z7366 u16 16) u30 30),Z2645,Z2645⟩,Z3493⟩,⟨⟨(R Z930 u86 86),(R (R Z5089 u78 78) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z2006,(R Z6616 u31 31),Z2006,Z2006⟩,⟨(R Z2786 u86 86),Z7567,(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3762⟩,⟨⟨(R u23 Z1152 23),Z5278,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2214 43),(R Z6961 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,(R (R Z7729 u64 64) u128 128),Z2963,Z2963⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R (R Z4753 u8 8) u72 72) u78 78) u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1605 91),Z5774,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2506 113),(R (R Z7257 u30 30) u31 31),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R Z4866 u8 8) u72 72),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1879,(R (R Z6264 u16 16) u31 31),Z1879,Z1879⟩,⟨Z2668,Z7411,Z2668,Z2668⟩,Z3595⟩,⟨⟨Z996,(R Z5161 u78 78),Z996,Z996⟩,⟨Z2049,Z6682,Z2049,Z2049⟩,⟨Z2834,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2834,Z2834⟩,Z3818⟩,⟨⟨Z1216,Z5311,Z1216,Z1216⟩,⟨(R u43 Z2247 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2989,Z2989⟩,(R (R Z4046 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4276,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1316,(R Z5440 u86 86),Z1316,Z1316⟩,⟨(R u109 Z2325 109),(R Z7098 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z270 u8 8),(R (R Z4779 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5836,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7316 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨Z753,(R (R Z4886 u8 8) u72 72),Z753,Z753⟩,⟨Z1950,Z6394,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3670⟩,⟨⟨Z1027,Z5199,Z1027,Z1027⟩,⟨Z2089,(R Z6885 u16 16),Z2089,Z2089⟩,⟨Z2869,(R (R Z7643 u30 30) u92 92),Z2869,Z2869⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4584,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1354 u92 92),(R Z5500 u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2357 109),Z7190,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3105⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4800 u8 8) u72 72) u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1781,(R Z6070 u31 31),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4902 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1983,(R Z6550 u92 92),Z1983,Z1983⟩,⟨Z2760,Z7484,Z2760,Z2760⟩,Z3712⟩,⟨⟨Z1096,Z5242,Z1096,Z1096⟩,⟨Z2177,Z6934,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4696,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),Z5650,(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7230 u31 31),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u76 Z488 76),(R (R Z4833 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1859,(R (R Z6166 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2649,(R (R Z7373 u16 16) u31 31),Z2649,Z2649⟩,Z3506⟩,⟨⟨(R Z934 u86 86),(R (R Z5096 u78 78) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2021,Z6630,Z2021,Z2021⟩,⟨(R u23 Z2797 23),Z7574,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3767⟩,⟨⟨(R u23 Z1160 23),Z5288,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2222 43),Z6965,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2972,(R (R Z7739 u30 30) u92 92),Z2972,Z2972⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4760 u8 8) u72 72) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1625,Z5783,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z7268 u31 31),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4870 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1887 u108 108),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2673,Z7417,Z2673,Z2673⟩,Z3615⟩,⟨⟨Z1000,(R Z5170 u78 78),Z1000,Z1000⟩,⟨Z2054,Z6694,Z2054,Z2054⟩,⟨(R Z2838 u87 87),(R Z7601 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3830⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5350,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2300 45),(R Z7005 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2993,Z2993⟩,(R Z4150 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27983 ok27983)
