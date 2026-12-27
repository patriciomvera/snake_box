import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s10682 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1630359) (lf 79170474967056) (lf 77978150488493595035746308)) (node (lf 12080816260) (lf 7449944113) (lf 94563637493788) (lf 12080816260)) (node (lf 24741897609229) (lf 3244331) (lf 927836089560449068) (lf 24741897609229)) (node (lf 69823350956063) (lf 13086851100) (lf 7231979457584931782704) (lf 69823350956063))) (node (node (lf 13221601413) (lf 1925351) (lf 86866519113752) (lf 13221601413)) (node (lf 1279038238836817932) (lf 16443539636) (lf 109959484866588) (lf 1279038238836817932)) (node (lf 11879669903) (lf 3424597) (lf 927847081589702720) (lf 11879669903)) (node (lf 175926223028272) (lf 107215269625920) (lf 1605700) (lf 175926223028272))) (node (node (lf 42334217805837) (lf 15906676901) (lf 864793387331960856) (lf 42334217805837)) (node (lf 417827) (lf 210015244730478) (lf 9371756724247253647390) (lf 417827)) (node (lf 11879653521) (lf 3539321) (lf 81373255860236) (lf 11879653521)) (node (lf 13490512007) (lf 864770297587499024) (lf 13490512007) (lf 13490512007))) (node (node (lf 26939175854093) (lf 7315742763) (lf 139646433460248) (lf 26939175854093)) (node (lf 57727649128487) (lf 3490073) (lf 86869740781598) (lf 57727649128487)) (node (lf 170428463366166) (lf 79170474631184) (lf 96768029491236) (lf 170428463366166)) (node (lf 15973605518) (lf 711647914283483152) (lf 15973605518) (lf 15973605518)))) (node (node (node (lf 1204359) (lf 5973385241) (lf 1143993478646038544) (lf 1204359)) (node (lf 1677910023) (lf 892977) (lf 98961147199516) (lf 1677910023)) (node (lf 59926672416805) (lf 3506487) (lf 864790090139303988) (lf 59926672416805)) (node (lf 8523341855) (lf 13087244316) (lf 104465416306736) (lf 8523341855))) (node (node (lf 1122313) (lf 1925315) (lf 774711497837576216) (lf 1122313)) (node (lf 1302559) (lf 25233883240) (lf 8322121756) (lf 1302559)) (node (lf 16040419471) (lf 3424599) (lf 927847081992372288) (lf 16040419471)) (node (lf 1581233) (lf 13087244364) (lf 134156391448686) (lf 1581233))) (node (node (lf 774698310208405636) (lf 15638257863) (lf 900825483422728216) (lf 774698310208405636)) (node (lf 1466531) (lf 17114775742) (lf 9371783745845017919518) (lf 1466531)) (node (lf 3959840787) (lf 3391869) (lf 107761535320076) (lf 3959840787)) (node (lf 4899512329) (lf 1143993478645219344) (lf 4899512329) (lf 4899512329))) (node (node (lf 792713258540826760) (lf 8389501005) (lf 837756396002066460) (lf 792713258540826760)) (node (lf 128104447385737) (lf 3440925) (lf 774711500521963560) (lf 128104447385737)) (node (lf 1573032) (lf 102265520603160) (lf 1343524) (lf 1573032)) (node (lf 5302231057) (lf 774698309066784784) (lf 5302231057) (lf 5302231057)))) (node (node (node (lf 1597587) (lf 1007643) (lf 102258473926680) (lf 1597587)) (node (lf 1261021641035644936) (lf 8389566579) (lf 900822184887795740) (lf 1261021641035644936)) (node (lf 130303739125901) (lf 3408193) (lf 7379562422871689527354) (lf 130303739125901)) (node (lf 12819325087) (lf 86869740380190) (lf 8781713125362212110384) (lf 12819325087))) (node (node (lf 110512261177481) (lf 7315693605) (lf 94563637493784) (lf 110512261177481)) (node (lf 104464276177038) (lf 8523849851) (lf 8322187292) (lf 104464276177038)) (node (lf 4362477613) (lf 3514795) (lf 1144019866924777536) (lf 4362477613)) (node (lf 1613893) (lf 139651063988308) (lf 134156257230956) (lf 1613893))) (node (node (lf 1171471) (lf 860261) (lf 105561438289944) (lf 1171471)) (node (lf 125906229502117) (lf 3293443) (lf 864777995511398430) (lf 125906229502117)) (node (lf 64324987412501) (lf 3383707) (lf 1163278) (lf 64324987412501)) (node (lf 110514207752328) (lf 837748699420655632) (lf 110514207752328) (lf 110514207752328))) (node (node (lf 15944596496403) (lf 15906717868) (lf 774711497837576220) (lf 15944596496403)) (node (lf 10994736881380184383522) (lf 3440927) (lf 92364614500392) (lf 10994736881380184383522)) (node (lf 12752216242) (lf 13086851096) (lf 1392682) (lf 12752216242)) (node (lf 630801) (lf 837748701165731856) (lf 630801) (lf 630801)))) (node (node (node (lf 2483200005) (lf 1925349) (lf 139646432673816) (lf 2483200005)) (node (lf 1261056275853246472) (lf 7852433461) (lf 105558217064476) (lf 1261056275853246472)) (node (lf 1062946280693907620) (lf 3293509) (lf 927843786141843514) (lf 1062946280693907620)) (node (lf 1144019871287689374) (lf 107214866972730) (lf 1458226) (lf 1144019871287689374))) (node (node (lf 15944059559941) (lf 15638241477) (lf 927840484519739416) (lf 15944059559941)) (node (lf 12886196368) (lf 208915598884972) (lf 774706002963824670) (lf 12886196368)) (node (lf 11879686313) (lf 3408249) (lf 139646433132620) (lf 11879686313)) (node (lf 125357547602052) (lf 711647907975200784) (lf 125357547602052) (lf 125357547602052))) (node (node (lf 13892837519) (lf 128108541542568) (lf 139646433067032) (lf 13892837519)) (node (lf 10847144904496058220550) (lf 3227925) (lf 86867056361502) (lf 10847144904496058220550)) (node (lf 16443154597) (lf 107212047581200) (lf 129752305074196) (lf 16443154597)) (node (lf 5302231115) (lf 79173158928400) (lf 5302231115) (lf 5302231115))) (node (node (lf 46732801187861) (lf 17114718443) (lf 864785690750451740) (lf 46732801187861)) (node (lf 1417261) (lf 3309861) (lf 7600923344060025405484) (lf 1417261)) (node (lf 35738356244511) (lf 139651063988248) (lf 129754184122416) (lf 35738356244511)) (node (lf 1531287650886656020) (lf 864770298393133072) (lf 1531287650886656020) (lf 1531287650886656020))))) (node (node (node (node (lf 1138821) (lf 2023575) (lf 927820693713305616) (lf 1138821)) (node (lf 1237015) (lf 909361) (lf 94566321848348) (lf 1237015)) (node (lf 59926403964965) (lf 3195187) (lf 94566322176044) (lf 59926403964965)) (node (lf 4228341791) (lf 113262784528412) (lf 8560145030894435418160) (lf 4228341791))) (node (node (lf 11074183301) (lf 1990887) (lf 86867055984664) (lf 11074183301)) (node (lf 156132597514260) (lf 17114783987) (lf 1144024264971190300) (lf 156132597514260)) (node (lf 16040468651) (lf 3490133) (lf 105558754033728) (lf 16040468651)) (node (lf 175926223028272) (lf 109964249694280) (lf 134155988795496) (lf 175926223028272))) (node (node (lf 95117487743115) (lf 16443547813) (lf 102260219002904) (lf 95117487743115)) (node (lf 1351843) (lf 210015244730430) (lf 7084387480700872769566) (lf 1351843)) (node (lf 97318390276241) (lf 3187075) (lf 90169349013516) (lf 97318390276241)) (node (lf 1646665) (lf 79169937670160) (lf 1646665) (lf 1646665))) (node (node (lf 26939175854089) (lf 16040960235) (lf 756691601501437980) (lf 26939175854089)) (node (lf 57727112241161) (lf 3522841) (lf 1144001175227105310) (lf 57727112241161)) (node (lf 12953493673) (lf 79170474893328) (lf 7010555471708161441828) (lf 12953493673)) (node (lf 130855776862350) (lf 6346436645261274316816) (lf 130855776862350) (lf 130855776862350)))) (node (node (node (lf 1597575) (lf 729161) (lf 92361661317144) (lf 1597575)) (node (lf 204823) (lf 860209) (lf 98961684070428) (lf 204823)) (node (lf 59926672416781) (lf 3359035) (lf 98961684267060) (lf 59926672416781)) (node (lf 12953575611) (lf 139651063988252) (lf 8707908134668730171440) (lf 12953575611))) (node (node (lf 22541666230281) (lf 1925283) (lf 837761893560287256) (lf 22541666230281)) (node (lf 1288046537603203086) (lf 25233883224) (lf 139646433067036) (lf 1288046537603203086)) (node (lf 1071953479747289230) (lf 3359067) (lf 927847084676726848) (lf 1071953479747289230)) (node (lf 565315) (lf 113262784577614) (lf 1998964) (lf 565315))) (node (node (lf 94567664820362) (lf 15638257831) (lf 105558217064472) (lf 94567664820362)) (node (lf 88255274378863047984037892) (lf 17114710206) (lf 7379562407478526738462) (lf 88255274378863047984037892)) (node (lf 92487031319405306755432466) (lf 3416479) (lf 129751768203276) (lf 92487031319405306755432466)) (node (lf 57729259970569) (lf 711647907975233552) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 3422724115) (lf 8389500973) (lf 864777994168942620) (lf 3422724115)) (node (lf 15637815465) (lf 3522845) (lf 774711503206318120) (lf 15637815465)) (node (lf 1531963) (lf 107214866432024) (lf 96768432144426) (lf 1531963)) (node (lf 647241) (lf 810727103401459728) (lf 647241) (lf 647241)))) (node (node (node (lf 7158066364012550996100) (lf 190223699492890) (lf 109955994845208) (lf 7158066364012550996100)) (node (lf 10330573011789929414664) (lf 8389566549) (lf 102260219002908) (lf 10330573011789929414664)) (node (lf 130304007577741) (lf 3440961) (lf 864793388674187322) (lf 130304007577741)) (node (lf 17114325179) (lf 107212987924510) (lf 9003074054247129382960) (lf 17114325179))) (node (node (lf 2885787659) (lf 6778560549) (lf 94566321848344) (lf 2885787659)) (node (lf 1302673) (lf 8389615675) (lf 139646433460252) (lf 1302673)) (node (lf 3288702993) (lf 3309923) (lf 1144019866925105216) (lf 3288702993)) (node (lf 46734412161093) (lf 139646433460259) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 43432789811215) (lf 860233) (lf 1144019866924613656) (lf 43432789811215)) (node (lf 6641602578041397330052) (lf 3326211) (lf 864777998195752990) (lf 6641602578041397330052)) (node (lf 64324987297813) (lf 3441023) (lf 134149948997646) (lf 64324987297813)) (node (lf 1044945627757707400) (lf 864770297587531792) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 29139004497941) (lf 15906668716) (lf 837761893560287260) (lf 29139004497941)) (node (lf 10994736873683535806474) (lf 3490079) (lf 810742496564248620) (lf 10994736873683535806474)) (node (lf 12752216234) (lf 113262784528408) (lf 104465416306736) (lf 12752216234)) (node (lf 64327135043605) (lf 837748703850086416) (lf 64327135043605) (lf 64327135043605)))) (node (node (node (lf 4630814725) (lf 1990885) (lf 756691601501437976) (lf 4630814725)) (node (lf 2080612379) (lf 16443654372) (lf 105561438289948) (lf 2080612379)) (node (lf 1062946280693907596) (lf 3342661) (lf 7600959383852160712768) (lf 1062946280693907596)) (node (lf 1581121) (lf 900827140743299136) (lf 1556542) (lf 1581121))) (node (node (lf 24740957921293) (lf 15638241445) (lf 98961684070424) (lf 24740957921293)) (node (lf 303139) (lf 1711436586065756268) (lf 774706005648179230) (lf 303139)) (node (lf 12953460909) (lf 3424633) (lf 139646433460300) (lf 12953460909)) (node (lf 1630279) (lf 774698303697911824) (lf 1630279) (lf 1630279))) (node (node (lf 7600770206283894702214) (lf 128108541313192) (lf 113258019799064) (lf 7600770206283894702214)) (node (lf 11342766215) (lf 3375385) (lf 86869740716062) (lf 11342766215)) (node (lf 16443154581) (lf 878288798419763216) (lf 134150351650836) (lf 16443154581)) (node (lf 59928551661581) (lf 6862900443329807499280) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 83418980840614172431630340) (lf 17114718415) (lf 900814488306286620) (lf 83418980840614172431630340)) (node (lf 26941055131685) (lf 3162407) (lf 864785692092792876) (lf 26941055131685)) (node (lf 69823350956091) (lf 107214866432028) (lf 130853695766576) (lf 69823350956091)) (node (lf 729111) (lf 864770298930003984) (lf 729111) (lf 729111))))) (node (node (node (node (lf 1204357) (lf 16510402710) (lf 79173159387152) (lf 1204357)) (node (lf 1677910035) (lf 893033) (lf 1144008871808172060) (lf 1677910035)) (node (lf 59926403964941) (lf 3359031) (lf 1144008871808827436) (lf 59926403964941)) (node (lf 8523341883) (lf 10939432988) (lf 8707718983484380266544) (lf 8523341883))) (node (node (lf 13221798021) (lf 1892547) (lf 86869740339224) (lf 13221798021)) (node (lf 156132597514252) (lf 17114783975) (lf 113254932774940) (lf 156132597514252)) (node (lf 16040468623) (lf 3539285) (lf 105561438388288) (lf 16040468623)) (node (lf 21475369008) (lf 109964250021960) (lf 134156257230956) (lf 21475369008))) (node (node (lf 95117487743109) (lf 15369543845) (lf 102262903357464) (lf 95117487743109)) (node (lf 1368227) (lf 210015244632126) (lf 837756397747126302) (lf 1368227)) (node (lf 1466419) (lf 3219847) (lf 93467883945996) (lf 1466419)) (node (lf 40136939708425) (lf 79170474541072) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 9731956877) (lf 15906726059) (lf 774706000279355420) (lf 9731956877)) (node (lf 15637749927) (lf 3375389) (lf 1144001175227432990) (lf 15637749927)) (node (lf 1573044) (lf 107212048400400) (lf 127554355527716) (lf 1573044)) (node (lf 130855776862350) (lf 7084324422609508073488) (lf 130855776862350) (lf 130855776862350)))) (node (node (node (lf 1204363) (lf 5973286937) (lf 94560953008152) (lf 1204363)) (node (lf 253975) (lf 7852679219) (lf 98964368424988) (lf 253975)) (node (lf 59926403915789) (lf 3350935) (lf 927840484922605620) (lf 59926403915789)) (node (lf 140200686117051) (lf 900827138461597726) (lf 8781695110963702595632) (lf 140200686117051))) (node (node (lf 40133852274697) (lf 1990851) (lf 864785690750451736) (lf 40133852274697)) (node (lf 1288063580369010710) (lf 206715971502168) (lf 113258019799068) (lf 1288063580369010710)) (node (lf 1071961176731369614) (lf 3490139) (lf 9371873836529263165504) (lf 1071961176731369614)) (node (lf 1614019) (lf 113262784905294) (lf 8781713156148537688168) (lf 1614019))) (node (node (lf 94567463469188) (lf 1908841) (lf 927847081589604376) (lf 94567463469188)) (node (lf 88255274414894044026257412) (lf 140204243271870) (lf 864777994974527518) (lf 88255274414894044026257412)) (node (lf 1089973376418857106) (lf 3506557) (lf 134149814779916) (lf 1089973376418857106)) (node (lf 7047028745) (lf 774698303697944592) (lf 7047028745) (lf 7047028745))) (node (node (lf 97866602414227) (lf 7315497005) (lf 900806791724777500) (lf 97866602414227)) (node (lf 15637749897) (lf 3359007) (lf 9371720700947792756776) (lf 15637749897)) (node (lf 11585104751532957909018) (lf 107215269134360) (lf 127554758180906) (lf 11585104751532957909018)) (node (lf 647185) (lf 810727106085814288) (lf 647185) (lf 647185)))) (node (node (node (lf 872488965) (lf 106994141370981130044981282) (lf 5100503064) (lf 872488965)) (node (lf 1261056275853262868) (lf 8389566517) (lf 102262903357468) (lf 1261056275853262868)) (node (lf 130303739076749) (lf 3522881) (lf 864793391358541882) (lf 130303739076749)) (node (lf 140200551866527) (lf 107213927055404) (lf 130853695766576) (lf 140200551866527))) (node (node (lf 11476770955) (lf 15906709733) (lf 1144008871808172056) (lf 11476770955)) (node (lf 1581215) (lf 8523833403) (lf 6346436652957855711262) (lf 1581215)) (node (lf 3288670225) (lf 3252619) (lf 113255335444556) (lf 3288670225)) (node (lf 97926681079912863791333380) (lf 139651063988348) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 9731956871) (lf 860201) (lf 5637767192) (lf 9731956871)) (node (lf 8412526040113757855906) (lf 3547567) (lf 9371810767442782191646) (lf 8412526040113757855906)) (node (lf 16443154611) (lf 3506559) (lf 96766955749396) (lf 16443154611)) (node (lf 127556839325832) (lf 900799095143366672) (lf 127556839325832) (lf 127556839325832))) (node (node (lf 46731190542357) (lf 1957999) (lf 92367298560028) (lf 46731190542357)) (node (lf 12550774955) (lf 3522847) (lf 7379562415175108132908) (lf 12550774955)) (node (lf 1564735) (lf 10939760664) (lf 107763951239216) (lf 1564735)) (node (lf 1531287650886656068) (lf 9371783738148436525072) (lf 1531287650886656068) (lf 1531287650886656068)))) (node (node (node (lf 13221568645) (lf 1876163) (lf 810734797835190296) (lf 13221568645)) (node (lf 3959660571) (lf 134706416615604) (lf 927851479636181020) (lf 3959660571)) (node (lf 1062944631225090188) (lf 3375445) (lf 900825484228100160) (lf 1062944631225090188)) (node (lf 175926223028272) (lf 107215269232704) (lf 127556503011396) (lf 175926223028272))) (node (node (lf 42333143965709) (lf 16443613413) (lf 98964368424984) (lf 42333143965709)) (node (lf 319523) (lf 208915598835820) (lf 810734799982854174) (lf 319523)) (node (lf 11879686289) (lf 3449251) (lf 107761266884616) (lf 11879686289)) (node (lf 5302198343) (lf 810727101253746704) (lf 5302198343) (lf 5302198343))) (node (node (lf 1187857) (lf 128108407095464) (lf 8322187288) (lf 1187857)) (node (lf 1035920284480454790) (lf 3408153) (lf 927828390294700062) (lf 1035920284480454790)) (node (lf 1098977826827436180) (lf 900827137522073616) (lf 1212436) (lf 1098977826827436180)) (node (lf 15973605574) (lf 7084261372214724771856) (lf 15973605574) (lf 15973605574))) (node (node (lf 10000416900) (lf 909421) (lf 94563100622876) (lf 10000416900)) (node (lf 26941055131661) (lf 3211559) (lf 864785694777147436) (lf 26941055131661)) (node (lf 4362592287) (lf 107215269134364) (lf 134152230699056) (lf 4362592287)) (node (lf 188022394503190) (lf 864770301614358544) (lf 188022394503190) (lf 188022394503190))))) (node (node (node (node (lf 1597573) (lf 729173) (lf 1143993478645710864) (lf 1597573)) (node (lf 2080579607) (lf 7315726385) (lf 864790088797028380) (lf 2080579607)) (node (lf 26941055082509) (lf 3424567) (lf 864790089602433076) (lf 26941055082509)) (node (lf 69823216705567) (lf 13086916636) (lf 9002866888664269963312) (lf 69823216705567))) (node (node (lf 2617319431) (lf 1990891) (lf 1144001175226662936) (lf 2617319431)) (node (lf 156132597465100) (lf 139654554599654) (lf 5637767196) (lf 156132597465100)) (node (lf 16040419495) (lf 3359063) (lf 1144019866924712000) (lf 16040419495)) (node (lf 1581247) (lf 13086916684) (lf 1933420) (lf 1581247))) (node (node (lf 79174300680324) (lf 7047274535) (lf 1144016568389681176) (lf 79174300680324)) (node (lf 1400995) (lf 17114775790) (lf 837756400431480862) (lf 1400995)) (node (lf 3959857203) (lf 3375485) (lf 96766418878476) (lf 3959857203)) (node (lf 7047028805) (lf 79173158895632) (lf 7047028805) (lf 7047028805))) (node (node (lf 9731940489) (lf 16040943787) (lf 810734797835190300) (lf 9731940489)) (node (lf 15637749925) (lf 3391773) (lf 7600833269868454576168) (lf 15637749925)) (node (lf 1474728) (lf 13086457880) (lf 129753378816036) (lf 1474728)) (node (lf 647245) (lf 774698306382430224) (lf 647245) (lf 647245)))) (node (node (node (lf 1597579) (lf 729113) (lf 98959536390168) (lf 1597579)) (node (lf 86871553228934) (lf 2007157) (lf 864793387331960860) (lf 86871553228934)) (node (lf 130304007577771) (lf 3375425) (lf 1144013269855010868) (lf 130304007577771)) (node (lf 17114341567) (lf 107212987596830) (lf 127555160834096) (lf 17114341567))) (node (node (lf 79791760605864921497911300) (lf 8929278100447367282850) (lf 94563100622872) (lf 79791760605864921497911300)) (node (lf 12819095703) (lf 25233784920) (lf 1144027563506122780) (lf 12819095703)) (node (lf 35737416605713) (lf 3318163) (lf 105561438453824) (lf 35737416605713)) (node (lf 1630403) (lf 13087244372) (lf 130857453863016) (lf 1630403))) (node (node (lf 94567664820356) (lf 860263) (lf 105558753935384) (lf 94567664820356)) (node (lf 99517413531813) (lf 140204243271870) (lf 7600923336363444011038) (lf 99517413531813)) (node (lf 29140480991253) (lf 3359103) (lf 129751768203276) (lf 29140480991253)) (node (lf 127556839325892) (lf 810727101253779472) (lf 127556839325892) (lf 127556839325892))) (node (node (lf 1220629) (lf 15906717924) (lf 86869740339228) (lf 1220629)) (node (lf 8560081976655523119240) (lf 3408159) (lf 837761897989619752) (lf 8560081976655523119240)) (node (lf 11585104751532957843482) (lf 109964249595928) (lf 129753781469226) (lf 11585104751532957843482)) (node (lf 630857) (lf 7084387473004291375120) (lf 630857) (lf 630857)))) (node (node (node (lf 1409392645) (lf 1892581) (lf 8321728536) (lf 1409392645)) (node (lf 1261056275853262856) (lf 7852564565) (lf 900825483422728220) (lf 1261056275853262856)) (node (lf 792728653582860428) (lf 3547567) (lf 9371810782835944980538) (lf 792728653582860428)) (node (lf 17114325151) (lf 107214866645050) (lf 134152230699056) (lf 17114325151))) (node (node (lf 15944059559947) (lf 16443580645) (lf 864790088797028376) (lf 15944059559947)) (node (lf 1581201) (lf 208915598884980) (lf 6862945487022662680606) (lf 1581201)) (node (lf 4362477585) (lf 3375481) (lf 8322187340) (lf 4362477585)) (node (lf 97926681115941660810297348) (lf 79166716444688) (lf 97926681115941660810297348) (lf 97926681115941660810297348))) (node (node (lf 13892722831) (lf 128108541542600) (lf 8322121752) (lf 13892722831)) (node (lf 8412490009117514285188) (lf 3178761) (lf 900806795214782494) (lf 8412490009117514285188)) (node (lf 12148056213) (lf 3539327) (lf 96766955749396) (lf 12148056213)) (node (lf 127556839309448) (lf 79170474573840) (lf 127556839309448) (lf 127556839309448))) (node (node (lf 46732801155093) (lf 8523735119) (lf 837764092583575580) (lf 46732801155093)) (node (lf 15772000427) (lf 3178789) (lf 864785691555921964) (lf 15772000427)) (node (lf 4362592315) (lf 13087244312) (lf 127555160834096) (lf 4362592315)) (node (lf 1531272257522401300) (lf 7379562399781945344016) (lf 1531272257522401300) (lf 1531272257522401300)))) (node (node (node (lf 10000375941) (lf 1876131) (lf 864777994168942616) (lf 10000375941)) (node (lf 3959676955) (lf 16443654324) (lf 109956800512028) (lf 3959676955)) (node (lf 1062946280693858444) (lf 3391829) (lf 900825486912454720) (lf 1062946280693858444)) (node (lf 21475369022) (lf 107215269298240) (lf 129755526299716) (lf 21475369022))) (node (node (lf 42334217707533) (lf 15906676933) (lf 1144013269854748696) (lf 42334217707533)) (node (lf 352291) (lf 2089087) (lf 810734802667208734) (lf 352291)) (node (lf 12953460905) (lf 3506553) (lf 127552476479496) (lf 12953460905)) (node (lf 13893181639) (lf 837748699420622864) (lf 13893181639) (lf 13893181639))) (node (node (lf 9346855575561) (lf 1925227) (lf 139646433132568) (lf 9346855575561)) (node (lf 1384489) (lf 3424537) (lf 927828392979054622) (lf 1384489)) (node (lf 170428463464470) (lf 107212048007184) (lf 93469494558756) (lf 170428463464470)) (node (lf 13893157006) (lf 711647911599128592) (lf 13893157006) (lf 13893157006))) (node (node (lf 12080816274) (lf 909417) (lf 927836086473162780) (lf 12080816274)) (node (lf 59926672416811) (lf 3162411) (lf 900814491796176940) (lf 59926672416811)) (node (lf 8523358271) (lf 109964249595932) (lf 1441840) (lf 8523358271)) (node (lf 2023623) (lf 900799095949033488) (lf 2023623) (lf 2023623))))))
set_option maxRecDepth 524288 in
private def p10682 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x82404d80be80f301e414cc299067b081c2f6432b852a156a184c29306110c9604d860e863309a418c431b8a1600f4052431985660ae2184c5b903e9051e046814685e70bcc18442eb82c601fa0a3c183028d061e0c3834c81c70a540714215842a0c64175856a863303ec083854485d704042a342158ac208542af42d181f604242b742b7820615e210ac0fd0a8502fe04385e50c1d006e05f80fb0035062e0c585c283f3014c2a841b585320a5422e4175854617da071c4eb0969013e149804e812f0274052401d803a073a040c073012901fe040800500fd00de14982b6805b00b406c8037086202d425c80b707ce083c043809b014613cc10781750632025a01bc0d9006e00b202fc0870136082403a80e303f20c74192825d05d61764055404f840e0aaa01bc0b7006e0eec2198271067a10ba01bc075016a02dc01b805f009e052e1a885bb0c0d017e16884ba809f082404d808700be14141a882db009e097419f80ab055e014402982530a0209ec2e084fe80bf021c04d832b064e052c02f831a806f0b441f44001807a00dc0da8215000105d60b18174812f058c2d98096803b00740dc433186aa0b12016c0d9090202d405b8483081a082423283cd052616d4014802d066211ea2dac293066505d62e581748b6700ac0ba4349815608441a444fb84d211f2056c09b01590a9615281f489f301e42ad44f7852a16aa27ac2f5068113b618582aa829b07640a64245848a06e223cc183013e16ca216c2e701410f960ff81e486a3022c2fe40e381c607e219ec04b04d200f42a741d3849a074a03bc29900ee13b219dc2b1052616d419340d981b20cea106c02d041a094c170c2e106590cee1f281f109ed088e111829a866b09ec0f04333865a0c642db43318412021c2db8337067207f42e481bb0baa07d2196c08b012d036627b81ef09ea079c27c80d90062173c126842d08f10c6e18d831c865701d42e3832686370974055430d84f2051a150c2b105850a7e150821b053d0b461048602838b082414985b7066e0ce40fe85c9038a07d2109c2d1042508ce18586108297083c03a832701c70c7c04940d989f611e200dc2330035033607180d8817702ec06640c18182052a079c0bf01e503c605f80f0836b06ac0da41b7835606da0c3c331030d0b6619a82d886170cf419d414d86a20532169c35106150856186831a84270ccc10a4187865a084a0a6c32b04250006169800081bb0ad404f818681ab030c06a40d78186035a069c0c301a5031606280dc819303240a645d58362074227ec09b0ba9026604c834c89f705d412a842d89fa10b427d82ad841e0a4c19382a5854a0ab2193c20f064d0d2e170809686930d2c1a482b68c23083c157460f810e02b218bc0750bd10bae18b82ea8c1701d404885e70bd1181e04d8606869f0d441a785f7856a17da191c60b03490b7e19182de8bc30b9c18842e18bc20b82197c30702c10b46000832f05a1183601580968c0f06242d94323867a181a04cc3310645024604c81fb0121182e04a85f3062518261038079053207e2303c31303491786198833f055d0c162f083048bfb08242fe45cb84aa0aba275c2ab05f713ac1a4417982f2021c0cf82fb0b9510a62e68310814701cc05185e70129061e0c3842889db083c27645c5807a0b7c2e280a08c0b083c03a8603852617b60fc85b9854a0aaa193c075064d13b604a8319055513ae1a5833889d301d40438344896b0acc238c295056d10a62dc80ac864f0a4c0fc4321841e0a4c19042ed85da02b2065c0cb03410a962e4833884f30d44182422f84f208ba151c5db066d07f61a8832703f908be15182a5045d0ca60be83290bd90f8e0a2815e862b0c5c18a417588e205a405a84b5016e0f8c0ba842889cf01d4149834482eb023404d84eb09d2175419e84ed05e216cc055817500a6139c13d82ca8c030c4c2ff44e9841e0b7c27480948bff04dc0d245fd80ea02522eac1890ba917ee0bb819e8bf3082c12982ae89d301d427440a380e6028a2fbc1850585175615885d50b6517d61a8834f0bad0bd618b82f4860f0cf418345f3867a0b7a2d8c2690b6117561aa85d48be30d2c1a482b88ba70ac42e945ef856a174e0bf85d30bad032e065834e8bdb02342e545eb811602522f4c09d0145179e17382dc8bcb16ec04a45e3810e172a176c2ed0bc30d442efc30f03410c8603a83208bbb0acc15b434584120d122edc351069d176602f80a08baf05fc16145d583120b0a2e9c34f06a21746187819e8b9f06fc0ea45cd86960d222e5c179013e02b22dac32306620d3415b434583f2025418fc31f06960b72190c1f906420cf417480a285e70cc417942e786960b9a1a1c17d0b6a0ca60cf82fb85da032e1a8830e8037006c06542d7841e025a017c02f05f60d0c16b4319867e013e19882e08097012c001804e86070cbc18c42ff846a0962171c23704b10b5616a82e2837306b40dc42fd86860bfa139c2fd068a0c0a066c23100320332138c271043209ca12ec35105d9091e0fe82f1067a0ca206cc027048e036212dc25d042e096a2e4c34b063d171e05083210b8b0cf417445c381ea05ca2e0c1bf03c516fe0df81de8b7b025c2ddc2ed06a20b6a2dcc2c306ab0bcc198835482db02740b645b5813616d20a3c14702bd16de10782aa8b6b05f42d9c08d0159) (ReplayFast.packedGroup 6 0xebc18b823305d10b760bc860507460e3c059820d004d076616e8389070e0a4c21685dc830f0acc0ec818680a7014c2a942f585260e7a175c36d07420df404e8321073d0a861d6838306e6022c27383aa853b0d3c17240ad81360a740564299852613a2031c0630339068e09b817f05d6177a0bdc08b02fe05ec0d1407380e60a620cdc2f5033602dc15080d883370bd40cd84ba85eb02cc1f480b501b2120c3008433011617cc2fe850285d7176c18d419b815200b40cd80b8830f061c18c41a3812a068a150c2a109050b4604582cd862e08162f385fc811f002c008808f040902fe04f80be854310cc25d82310a050a46148803f00820eda148c3c300761052143c0f904e102f607c804a812b025405e424f849e14ea128c19f062617cc2f5409581160252127c4ab08b2022c2738538849704e408b423182fa0cfa096c065025907de03a81f6845f09ec16640a180ea0282109c30b009d07ee2f9822e836f07fc0e8419d832a05ca0b8c09b00a602aa0b6c23504dd038e159847101c60d1c0fd830c81f705b416880fb0ad505b62b0856701fe157a072c02b041216f4198407181ca092a013c16d004e0fec0388407031a09ec0ce4071804e0fec05a83df07ae062430382f506ae01c20b6c16d080e0fc401383fb016a0f7c1f683c482db009c1fd83f1016a0f7c0c1802708720fea0a9c2b302d9009e01383df06860f5a013c1530bf20ffc0b88027062617cc1e28611065a093401485cf033b100c0f3840082e3101c2e9840482a70cdc1a085db062a009c203817f00e30a842024027880a009c1f881950416170c1f3402782ee009c0b8819c804f05dc159836106c60c3c188831304f20b4c17385cd061617cc0a98251049e0f5c1e2809d0bba17a404b808b065a05bc15c8291002e01c40198161004e09841094171856605c40a982870bf617c4188417187d60d020a9c611078902ee0c88170803308c400c80bb05f207cc0db40bb82a602ea0c0c27b00b207820a7c5690aba053c2cc4049801e001c0244063832a0b24165820300c50436141827f0b1d041e08384ec82130a4c0c0410782120bac083854a82130434084854689db159c27682ea87d70c542fd429f853e05921f2c17d07d5071604581c4859b0f9416644ed8216150a275c17d0345135615984c984d60ae225ec1bf069501f600f807c8973033c07a81188157021c2de80aa896b0a4c0d944b1840e0bee14982ab05f61772052c1a10bc20292181c5ef08890b0e0c985c2854b00ec052420b8262069201cc207052600e20d9c1b304a6082c152428d89da0c4a139c1bf03a1095e0678168803b06fc00e85ce845f0c4c0d14181841e060416140c1846a095a05ec31300d70c2c2f983070c2216dc11782d702be0584146806b018100be05e8027005d030606082730179054618882110be10256107830f062609e418585f302be16dc0a88094836f0c0c0db448d844a08b41538204848b08741128256804b0094122432b8432088412c42c385560cdc12e85db0585036e12a802b0655015602a80db0255122e2db84f508f10ade0158255056d086e11a821b05fd11ee132826e8437088413741b5843606d2066c1890199045608a82708227044c138421b8436089c137443b847a0a6a21cc18f0b3506360c682ca885f0464024442d85f60aa21f6c08701b90fae0bf817709910d260c085d104ba176c1a443bd825e06921a4c18105870b0c108860e82f705ec06583488657083c1954205835e0812021c043008a004a1cac20705490e162ba857d03e615520dcc23903710d561c2838700250d36098819c8697015c13d81e28667083c30642e1841e0cca15bc20f05c103ee07d82b6865b083c1964349856a05ec1614345844a087412c430184d209ac1ca41df835e015c0ef42bd835a06bc112821d039e074401882588133026415e42c785e60b1a0bac20f02ea0aba010c021047e06e2066c18307e902f605e80cc85b30b641804331813e183a125c24b01890bf604e832085ef0bf417b84d48657021c1a542fd8312061426142f78306145a078c0f105ed0bce131826e85d7151c2b0810d0af10b76129837e8583070c12b42a3800a011a081c56d0aca03ec2bb410182020a8c2a281030a850a8e08282a28203152c2b381010add000e001800d00f9090e23c838e81ab090c06a42a3821a157a14fc06102cd03c617e80f0853b0bbc01e842c845f083c04a41b5847a0a720b1c1890662181a0a3c2b105560a8c1604081859208bc1654063825202c201cc2ab05f60af2000c039000101861758163016a018403180a3053e020421181b509f10206107808b010201cc16e85c90c120cac27040a381360a7c04680a3036a16aa051c20f014501de0a382f308f1018e0308163053e13dc20b84b1011601da030c163035202dc05a8061081e119c04583cf0916083c14f848d052616d42cb85b700c60cdc19c825d069101860b181a9034e02dc05a8061087610741de8345059607b413d8438868b081c21f81890c0e0bc417a830b06ae10fc15782c50502162218dc277058901860b181a7016a022c03084bd016e0fac1a282ef05ce026c18d43458136181c055850f00a60b2c13d850c80c301d40b1820f016a02541a282db05ba0a4c12e82e7097e058c17581a9016e026c05580a107da01842ab433f80ea)) (q (ReplayFast.packedGroup 6 0x360d4857e800b003400241bd8526110a0d7c533000212ca04bc2e5063a0d1c0fa82bb03b6025a0d5c3290921068e15882b50929027e04f848e834312b4000852a832f134c000846e81ff0f9417b40998962009a049c293013101d610480750125024607f8090832b00041c0419387de00041e8418d87ba00041e5416589960004236416187ee00041ea40858136130a01bc085006d026604c832682a309540ba414782fa02341358131069a054417640ff800204c409b83cc81c705ec127401782f2005a053c3bd04260c4a052c5410a9207cc2a640a3814616740e6853c8147071c0e4853e81130a4c0ab401782fa005a042c293085901fe03f819b04da12a203fc26b09f501e62a5826b04da115a039c54b00b709ac13685248077000401d804107f100e601c805b02c901ae04d804f8642055a01ec1a70b3500e601c803d014613f421e403d887e00f40b240398072013c0b2405b82ae01fc03a855c809f02d402d84bf009e130202dc07302ad013e19d8156807300e405a841d007b01e40ab4039800210dc03c844e802f022c00b4033809e009a000c343006600040c38015007210942f7820702fe051c1a8806b05aa0d4c1a082c505020aba01cc0b3002a00cc0008039057e038c0b04039802a0004071803300020f1c0ec80a48067174c000c34300b600e400a80330166016c01c8001007a005202dc343010a00e400a80890166012c21284df01160d4402d82db05aa06c40b78341037606f430884d7049a073a044c0850072000400a8207078e0f8403a80ff033604c40e940858072000420480b309c900e61a18089002a18140008085016600e41348420810b0ee404280ff007209ac1dd4089802a181400083c90166064a042c4b1077d00061a18015010a022409b80a7084a029c1c88000814f04dc0c081a5062617cc1a881ed08b50226044801481230a4c103828c8113081c14981370519021600a8193010a0ecc2308137000102160c68194800301d41038323034a0214044831106260cf417385c90be608cc14b80a7011e02440e58000832b181425884468327109c30284e4831b081c149860505560d0418a83bd03b210d20c3c07900290256045809480d7022c035416f841e07f20b0c30308c1054e0cb8080827306bc09c40cb82fe032a052c19b025e029201ec03d078d052606780f5049502960bf819b0342029418782110be9051e0bf81fb06a1038e0bf80e2820b181c046824681c701d4104825080b717f418f808e806700cc212403d85a20fca019c2d1098d005e04a819e802b00f400a80170886117401985d308bd00ce22e8343084602cc01385ff06220b9c2e6810501fe10c200bc45d02ee038c159809d031a17ec187831105a60b9c2e6815302de025c2f482b9029200cc130801700b5005601e8015032a0d0c2704015807a061c00a80b30686174c2714015802a02cc025834309ba079c07e404b832609ec1a581ff059d005602e8343002a02cc26240158116083c2fd8177061e0c44189827905ce0c2c2f98161012e17e42e58611002a0b5a01ec157034614c40ab852f09fa13440d5802701fa051c01e8513009607660c885c2835713f405984d08347055c0d181810a5202cc16e41a382ae02e407e81ef0a3a12f40f38528832b02cc0c3418d89aa10a41054187804e07c407e4147807a051a0abc0fd016e07c4013404b81fa09c402582690a9d051e14e8096814b00ec09780a4827307940294105854a084426440ff81ea067207ec0ff0a4603f426c85370ba614e4059802703da060429a40ff81fa02d426c40fd88aa03f429180ff01fa148c06d806109e103fe05b802681fb0d0c25340cb8196175a054c1af03ba014a050c09b010e0814050404d8152013407f80fd0a9503fe2b7804d821603fc2a24005800a0132079c217044503560ac80d481a708ec12c40b1801a0a8a017c0750b8a17f200ac015005d02a62bc8547020a15aa047c20903ed020e0ef8052800306ac000407b840e0c22011c02302ae034a02fc1390971016e07982d900f5014e041814700a6016c1d0837704620eba02dc083028e014c02d836d05320e7a02dc0830686051a029c22d043a0a6c02f82bd05d20a8404180b100be061c00580a9001e0af402d821d0526023c0c682f300a616c41af408f810602a41168225054e023a0c3c2bd004e07a41d3405f8106051c15081eb06de07641d1805f016e0d720a3c38103ce0a82041c0830163061c1bd836b073218141cb4083854207e404180b0815f0a4c0a340838406020c05980af032a0b240d185d30485068e1b281a30769065605a836d07420df4273839e816307e4246819501620b2c094819c83fb022c0fe424387620ed41c5860506f107660ec83a283f30a840f681eb06b60af41c641d385be17aa0c3c1870542074c007800b016a0e4c05b836500b607e20c3c18704860bbc2e68319074d090e0e980b50485061e15082eb05f20d9c04e818706e10be6116821d05d60a6c14982fd045208741c0826f0b610bae15082e9057a07ac1d242e9854207b41b240e5810e03920ecc2930749074e0ec82bd03b20a840d681af05d60be40f68359062e182c17482330052074a17cc20705f60e22146c28d03490bae15082dd83da009a0ecc2eb0542076416e81eb06dd0b7616e8253074a18141d142dd85ba) (ReplayFast.packedGroup 6 0x7c0238003009202e4003822701620074064800c803f012405c8007044e02c400e80c9003e00360a7807d0019001e1158219000d006e2bf85a10ae215a4078801a820307c40f684a480fb01240588227001610ec03e40fb850e009e01385a68097012c11e8099809611ec0244033837e008a012c02500660264080403381f6000401983d881f70d0418a819f034a043c0be80fa821f04c4046410d882a000406840e5895e0004072403981da01e2006c00d007100fe006803e804f00340134025801a009200bc00d002d042e00681ae814b00340524109801a0682083c00d032d03fe00680fe820300340c940fb801a063205cc00d017103e6006852681ef003429040f5801a141a077c00d099903a6006852881cb003429640e1801a113206dc00d099d0366006844e81af003429740d5801a1492068c00d0895031e00684508187003422940bd801a110205dc00d093102de0068436815f003420f40ad801a0662053c0ef00f1028e051809f83ae008a047c32500320bbc0e485c9011d0256006849a810b003428a405b801a016a026c04d00920904137407f812a13aa011c0230002027c0068165010a008c00084a3030201fc250409f8942008c00081ab010a008c00084a3028e022204bc145017502160068023000202141ea80b302ca0d24209408580ba00340118161026e0004209817b0047003401180850996025c0468510812f003428f8497013a1124190851c8047003404284cb016600340118496810b003422484970a3e0a6428e403d82fe022c01e407f801a01fc0b28001093e02142518277015d02160068001096212440ce800f0166029c0b0407f801a02b203cc00d02d101ce13585a680c30a142d340238002008c05e828700e5016e03180b88077087c115826f007500ae144802a807f00fc04e8084807f027c235403b8186031c005402780b6000403f4025804e00941e9402d829a025a012c3fd0c0a01e2011c03b07a600fc24c401d832205ca006c1a9001a03540308023004a00b406880b70039035606881a9016e012a03ec07d02b902a6133826300150266000809907b101e60548079001902a605483c081a30a1c00640cf84fe0a2c2bd40b7801a02dc05e402d801a01840164079850e02f41488078802f005c24340b582ae142201cc0170072121a00bc001016a119c00b840e819b06ec0f140b5800202cc1e781f10911012610a80488097041c02540ad8a36000424e40ab802a124a054c001076d01460008418809f013c028402d81f20352006c00d005902960e5802c80ff03e403f4091829200b2046c1d90059001607c8004804703e40114089858600b202fc05f0059004e009802c810f04440164083821e00b2040c0f70059014e067802c8097047c0164049822e00b2022c1430059010e022802c807b0c140bf815e803b055c1c280a5021615642cf81f30b49001e00381528027001c0214011800e004a007c0f50059002e08c80fb0059001e00380870489001e01e8001043a014c00e837f009200f400080070022003c005804b03660d52024c195007b00f41d4808303e20d9201ec03d01120bd401ec081045a087414d80070452020c1ce826f06be003401681330602012401e8592810308b410e829b045209bc0438081001a0c042d24087843a08a41378053035a001c00782bd04e616fc00e80a9024a04a41a2804d01d210ba040c39f096a0e6a025c0070022003c005838905260d5201ec04b007901d609e802c809704fc06b403d805a012c01e8106809b013408d802c80970474080802d80960004016404b809602dc040404b81b2021c23b808d08ca066c0408075081a04242428091009611fa048c1e708f902360598080810f020404380b308c9021e06c817908190206016819b012201d60ab80d900021202027c28b009d01ae0868595051616ba028c0510b1609f42c64051850a09fc2c8404f85060a242d6403d8246048409c403784ea058a00cc019064900ae14285768033021c17885f300e9003605b806100560064006808b059a055a006c0b50056003401e841a805700340c584ef0316003400c80b5096e01ac215401980c200340c5847308ea02d420581e908c5003609d800d0032062c0158037009e061409a81e4809f1184045833305b6097423c80b509c900de15b8444805710241e3815107e50036006818b03a6006401580b5034e013c0288037077101460c580cd0b35013e04e804f079100de0c285f7011605d4070857280570fd405a81cc803302d401b801907c207c426d40198316074c05a818f006e00ac06f816700a200640c180e502ad006604680df01f20dd41bb8255026a02040c18583042e034412d82e305fe08e42b181c30b0e16142c08457003202b2028c3c703060cfc0ab402b87e61114263802b0136083c055817100a208bc28c403783a600dc06d81350afd036e05a81db02ad00de06d82b3006e055a06dc18b03a6077406d818f01be0da41b58255026a02040e7821705c606f42cb41dd80d60efa0edc3b904aa0ab201bc255006d074e09d818b016a076c0e9857f03be07740f4c089091507960d3858881c30d4c070832e83bf04d41db41dd826a0f2a0edc41107a2036c23441d387b20adc20b40af840e02ba0e7c1a90b1d00f60c1803c839b13f41ed400d826a00320e5c25702b9))) (q (q (ReplayFast.packedGroup 5 0x1e40ac80fb008a003c11e8019800609ba007c15900f2001c00280fb008a013c005828f001e094c15483390b9a177402a400f804a003a00bc28700a10026145801700c20a1c0418265001215d200bc007038e09340d88013813e009403c4009847e09ba003c009002606040f8810d000e04dc071401581a600dc1248030801f049c05340018002005a003c0bb0003001c0008005030e03d41348001000e02d404980b6800f015c00381e7001e005400e800101de04340a580f8801f005410380fb000e00740008089004200fc00282b305260c8401680d0801b0084007800a800f000400680e101b2016400f8047003a02bc1038105000e058a006c05b003a000400680db01d2052c072400d80b601e40068029007a009400e80fb012200cc07f8018806700040f780ee8033006400a400d80f2010c023805b003a000400680fb00820174019802280bb07bc07780fd01f20624047405b800a016c04d83210029016e00e800101b601660238334803b007402bc01503e20434302800480ab017c010402f8006014c1954021804202ac00282930b6e0b8403d8337005207140d8816f037600c2011c023037200c2012c02f0049014603a8024808f015c0124045808a0092021c141004901060218024807b019c01240378386096a011c1d5004500c60e88022805f00c4011402b8382008a010c0bd0002104200fc051018500760598024803700ac2d3400d80d20092004c1ed03e2040400080f6800f09d40664005800a00040068007004a0024084801b00b216fc011820d018d006e05c8007801a00140858007021202cc02b8107006e0782006c00d004a02cc00d80050002041c06380a101ad006e0028001020e031c00d833f01ad006e083800500020354020818301120212009c05d017100360028001018e022c02e80d501ae00bc04e805b0109002600381ed0049001e0858277000a02cc0b18106800b03ec0028007082e083c04a849502ee022c00481070bc601dc05f848b05e2005c037828f060e0f8c05240098166060401281ed0211001e24a84170116025408581a301ba032c08380b3026e0092002c005020e02340028107082e02540598025025e018c0858097007900160b58417012a05f4002813100fd001604a84170692022408540038102000c02480670152002c0028221043201240108006800b000c054822b0092001400480550026033c081806500e204aa004c009015201aa004c22105fe002a002c04900120034002816b044202a412f801d0256031406f80490016008400d401d80920194001400d8092000c05480b3015a04b2003c2c7036e030403540038092) (ReplayFast.packedGroup 3 0x5c0018009050e00140078087013208fc003800b03de004a007c0490006003c05180070079002e14980fc80070a1c0b6800b02260454001400b82da099410d80e701d60122004c01100f2002411a80e701d60262004c00700f2004400585a3050e0114004804d04c615f414085a88023044c00580110afa0a2c2d14011822a044c143800302d9003e143823f0031002e007801f000e002c14381b5005e05b2005c00f004e08dc00580f30581002e14f801f001e01e4073804b0082002c01a80ed0076056c0aa8023040200ac0368010803f003c0758078803b01cc028400f800e01e400781b5004e011400d400f800e)) (q (ReplayFast.packedGroup 1 0x17342ee8002801700042d340038006002407380390029002600380050002007400d400380a20032000c003050e002400282950002014c03c4003800e) (ReplayFast.packedGroup 0 0x701f600241268001000a002c13480fd05260e5415481b10672))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10682 : (runProg 5 (evenMask 217) (s10682,get4 s10682 0) p10682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h76 h78 h80 h87 h91 h94 h110 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u108 := (R u112 (R u110 (R u80 Z2474 80) 110) 112)
  have u104 := (R u112 (R u110 (R u80 Z2476 80) 110) 112)
  have u128 := (R u112 (R u110 (R u80 Z2477 80) 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u41 := (R (R (R (R Z6597 u30 30) u64 64) u94 94) u128 128)
  have u47 := (R (R (R (R Z6599 u30 30) u64 64) u94 94) u128 128)
  have u92 := (R (R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94) u128 128)
  have u40 := (R (R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104) u128 128)
  have good : Claims4 f s10682 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z2239 107),(R (R Z4877 u102 102) u106 106),(R u1 Z18 1)⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R u56 Z2847 56),(R (R Z5096 u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1101,Z3521,(R Z5492 u126 126),Z1101⟩,⟨Z1582,(R (R Z4160 u78 78) u102 102),Z7660,Z1582⟩⟩,⟨⟨(R u65 Z68 65),(R u113 Z2511 113),(R (R Z4929 u76 76) u102 102),(R u65 Z68 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z5163 u78 78) u126 126),(R (R Z693 u16 16) u46 46)⟩,⟨(R u87 Z1177 87),Z3710,(R Z5761 u102 102),(R u87 Z1177 87)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z4584 u126 126),(R (R (R (R Z7781 u30 30) u64 64) u94 94) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩,⟨⟨Z267,(R u113 Z2555 113),(R Z5002 u76 76),Z267⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z3232 u47 47) u59 59) u64 64),Z5246,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1233 87),Z3864,(R (R Z6908 u30 30) u94 94),(R u87 Z1233 87)⟩,⟨(R u107 Z1819 107),(R Z4741 u76 76),(R u107 Z1819 107),(R u107 Z1819 107)⟩⟩,⟨⟨Z356,(R u49 Z2688 49),(R (R Z5056 u76 76) u126 126),Z356⟩,⟨Z996,Z3437,(R (R Z5301 u106 106) u126 126),Z996⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R Z4025 u106 106),(R (R Z7425 u30 30) u94 94),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R (R (R Z2046 u101 101) u104 104) u111 111),(R Z4782 u126 126),(R (R (R Z2046 u101 101) u104 104) u111 111),(R (R (R Z2046 u101 101) u104 104) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u43 Z2246 43),(R Z4903 u126 126),(R u65 Z25 65)⟩,⟨(R u43 Z521 43),(R u56 (R u40 Z2856 40) 56),(R (R Z5119 u78 78) u102 102),(R u43 Z521 43)⟩,⟨Z1108,Z3578,(R Z5611 u106 106),Z1108⟩,⟨(R u27 Z1591 27),(R (R Z4184 u78 78) u126 126),(R (R Z7666 u64 64) u128 128),(R u27 Z1591 27)⟩⟩,⟨⟨Z141,(R u113 Z2516 113),(R Z4937 u76 76),Z141⟩,⟨Z724,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R (R Z5170 u78 78) u102 102) u126 126),Z724⟩,⟨(R u87 Z1190 87),Z3719,(R Z5768 u106 106),(R u87 Z1190 87)⟩,⟨(R u92 (R u80 Z1668 80) 92),(R (R Z4644 u102 102) u126 126),(R (R Z7794 u30 30) u94 94),(R u92 (R u80 Z1668 80) 92)⟩⟩,⟨⟨(R Z296 u102 102),(R u113 Z2604 113),(R Z5012 u76 76),(R Z296 u102 102)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3260 u111 111) u125 125) u128 128),Z5267,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u27 Z1266 27),Z3874,(R (R Z7002 u30 30) u94 94),(R u27 Z1266 27)⟩,⟨(R u40 Z1850 40),(R Z4750 u76 76),(R u40 Z1850 40),(R u40 Z1850 40)⟩⟩,⟨⟨(R Z402 u104 104),(R u56 Z2748 56),(R Z5062 u78 78),(R Z402 u104 104)⟩,⟨Z1031,Z3454,(R Z5321 u106 106),Z1031⟩,⟨(R (R u92 (R (R Z1464 u76 76) u91 91) 92) u124 124),(R Z4078 u76 76),(R (R (R (R Z7460 u30 30) u64 64) u94 94) u128 128),(R (R u92 (R (R Z1464 u76 76) u91 91) 92) u124 124)⟩,⟨(R u40 Z2053 40),(R Z4811 u126 126),(R u40 Z2053 40),(R u40 Z2053 40)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z2311 45),(R (R Z4910 u76 76) u78 78),(R u65 Z32 65)⟩,⟨(R (R Z586 u16 16) u28 28),(R u60 Z2947 60),(R Z5139 u78 78),(R (R Z586 u16 16) u28 28)⟩,⟨Z1131,Z3615,Z5708,Z1131⟩,⟨(R u87 Z1612 87),(R Z4245 u126 126),Z7682,(R u87 Z1612 87)⟩⟩,⟨⟨Z186,(R u49 Z2529 49),(R (R Z4960 u76 76) u106 106),Z186⟩,⟨(R (R Z776 u77 77) u111 111),(R u45 Z3108 45),(R (R (R Z5181 u78 78) u106 106) u126 126),(R (R Z776 u77 77) u111 111)⟩,⟨(R u56 Z1216 56),Z3763,(R Z5778 u106 106),(R u56 Z1216 56)⟩,⟨Z1731,(R Z4692 u106 106),(R (R Z7851 u64 64) u128 128),Z1731⟩⟩,⟨⟨Z300,(R u60 (R u56 Z2639 56) 60),(R (R Z5019 u76 76) u126 126),Z300⟩,⟨Z927,Z3325,(R Z5271 u106 106),Z927⟩,⟨Z1317,Z3881,(R (R (R (R Z7144 u30 30) u64 64) u94 94) u128 128),Z1317⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z4757 u78 78),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩⟩,⟨⟨Z460,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z5073 u78 78),Z460⟩,⟨(R Z1064 u23 23),Z3463,(R (R Z5391 u102 102) u106 106),(R Z1064 u23 23)⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R Z4092 u76 76) u102 102),(R (R (R (R Z7604 u30 30) u64 64) u94 94) u128 128),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R u56 (R u40 Z2065 40) 56),(R Z4853 u106 106),(R u56 (R u40 Z2065 40) 56),(R u56 (R u40 Z2065 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2507 113),(R (R Z4920 u76 76) u78 78),(R u1 Z43 1)⟩,⟨(R (R Z591 u16 16) u28 28),(R u60 Z2962 60),(R (R Z5149 u78 78) u102 102),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1143 u94 94),Z3639,(R Z5736 u126 126),(R Z1143 u94 94)⟩,⟨(R Z1621 u91 91),(R Z4548 u126 126),(R (R (R (R Z7704 u30 30) u64 64) u94 94) u128 128),(R Z1621 u91 91)⟩⟩,⟨⟨Z258,(R u113 Z2551 113),(R Z4984 u76 76),Z258⟩,⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z5216 u106 106),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u87 Z1228 87),Z3859,(R (R Z5827 u102 102) u106 106),(R u87 Z1228 87)⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z4734 u76 76),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z2676 u120 120) u124 124),(R (R Z5035 u76 76) u102 102),(R u87 Z346 87)⟩,⟨(R Z959 u23 23),Z3415,(R (R Z5286 u102 102) u106 106),(R Z959 u23 23)⟩,⟨(R u92 Z1348 92),(R Z3976 u76 76),(R (R Z7261 u30 30) u94 94),(R u92 Z1348 92)⟩,⟨(R u45 Z1892 45),(R (R Z4766 u78 78) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z478,(R u87 Z2828 87),(R Z5092 u78 78),Z478⟩,⟨Z1095,Z3495,Z5466,Z1095⟩,⟨Z1575,(R Z4120 u76 76),(R (R Z7656 u30 30) u94 94),Z1575⟩,⟨(R (R Z2178 u41 41) u46 46),(R Z4860 u102 102),(R (R Z2178 u41 41) u46 46),(R (R Z2178 u41 41) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z2240 107),(R Z4883 u106 106),(R u65 Z20 65)⟩,⟨Z512,(R u56 (R u40 Z2850 40) 56),(R (R Z5100 u78 78) u126 126),Z512⟩,⟨Z1102,Z3555,(R (R Z5497 u106 106) u126 126),Z1102⟩,⟨(R u27 Z1584 27),(R Z4164 u78 78),Z7662,(R u27 Z1584 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u113 Z2512 113),(R (R Z4931 u76 76) u106 106),(R u65 Z69 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R u107 Z3037 107),(R Z5164 u78 78),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u87 Z1178 87),Z3713,(R (R Z5762 u102 102) u106 106),(R u87 Z1178 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z4600 u106 106),(R (R Z7789 u30 30) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩⟩,⟨⟨Z276,(R u113 Z2557 113),(R (R Z5006 u76 76) u106 106),Z276⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z3234 u47 47) u59 59) u64 64),Z5258,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1239,Z3866,(R (R Z6937 u30 30) u94 94),Z1239⟩,⟨Z1837,(R (R Z4743 u76 76) u102 102),Z1837,Z1837⟩⟩,⟨⟨Z359,(R u113 Z2708 113),(R Z5057 u78 78),Z359⟩,⟨Z999,Z3439,(R Z5302 u106 106),Z999⟩,⟨(R u92 Z1450 92),(R Z4027 u106 106),Z7426,(R u92 Z1450 92)⟩,⟨(R (R Z2047 u104 104) u111 111),Z4784,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 (R u43 Z2250 43) 60),(R (R Z4905 u76 76) u78 78),(R u65 Z27 65)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u56 (R u40 Z2859 40) 56),(R (R Z5121 u78 78) u106 106),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1111,Z3589,(R (R Z5626 u102 102) u106 106),Z1111⟩,⟨(R u87 Z1600 87),(R Z4188 u78 78),Z7678,(R u87 Z1600 87)⟩⟩,⟨⟨Z158,(R u113 Z2517 113),(R Z4941 u76 76),Z158⟩,⟨(R (R Z746 u16 16) u47 47),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z5171 u78 78) u102 102),(R (R Z746 u16 16) u47 47)⟩,⟨(R u87 Z1197 87),Z3733,(R Z5772 u126 126),(R u87 Z1197 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4652 u106 106),(R (R (R (R Z7796 u30 30) u64 64) u94 94) u128 128),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R u113 Z2605 113),(R (R Z5013 u76 76) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z906,(R (R (R Z3261 u111 111) u125 125) u128 128),Z5268,Z906⟩,⟨Z1279,Z3875,(R (R Z7005 u30 30) u94 94),Z1279⟩,⟨Z1853,(R Z4751 u78 78),Z1853,Z1853⟩⟩,⟨⟨(R u1 Z414 1),(R u56 Z2749 56),(R Z5063 u78 78),(R u1 Z414 1)⟩,⟨(R u92 Z1033 92),Z3458,(R Z5325 u126 126),(R u92 Z1033 92)⟩,⟨Z1466,(R Z4080 u76 76),(R (R Z7569 u30 30) u94 94),Z1466⟩,⟨(R u56 (R u40 Z2055 40) 56),(R Z4832 u106 106),(R u56 (R u40 Z2055 40) 56),(R u56 (R u40 Z2055 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R Z4912 u76 76) u78 78),(R u65 Z34 65)⟩,⟨(R Z587 u16 16),(R u60 Z2958 60),(R (R Z5142 u78 78) u106 106),(R Z587 u16 16)⟩,⟨Z1137,Z3616,(R Z5711 u106 106),Z1137⟩,⟨(R u87 Z1613 87),(R Z4248 u126 126),Z7683,(R u87 Z1613 87)⟩⟩,⟨⟨(R u1 Z200 1),(R u49 Z2532 49),(R (R Z4964 u76 76) u126 126),(R u1 Z200 1)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u45 Z3115 45),(R (R Z5192 u78 78) u126 126),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u56 Z1217 56),Z3773,(R Z5788 u126 126),(R u56 Z1217 56)⟩,⟨Z1742,(R Z4729 u126 126),Z1742,Z1742⟩⟩,⟨⟨Z309,(R u60 (R u56 Z2645 56) 60),(R Z5020 u76 76),Z309⟩,⟨Z930,Z3327,(R Z5275 u126 126),Z930⟩,⟨Z1327,Z3883,(R (R Z7172 u64 64) u128 128),Z1327⟩,⟨(R Z1887 u108 108),(R Z4758 u78 78),(R Z1887 u108 108),(R Z1887 u108 108)⟩⟩,⟨⟨Z471,(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z5077 u78 78),Z471⟩,⟨(R Z1065 u23 23),Z3465,(R Z5437 u106 106),(R Z1065 u23 23)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),(R Z4096 u76 76),(R (R Z7652 u30 30) u94 94),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨Z2175,(R Z4857 u126 126),Z2175,Z2175⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2508 113),(R Z4921 u76 76),(R u1 Z45 1)⟩,⟨(R u45 Z622 45),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z5155 u78 78) u126 126),(R u45 Z622 45)⟩,⟨(R Z1145 u94 94),Z3641,Z5754,(R Z1145 u94 94)⟩,⟨Z1625,Z4556,(R (R (R (R Z7775 u30 30) u64 64) u94 94) u128 128),Z1625⟩⟩,⟨⟨Z261,(R u113 Z2552 113),(R (R Z4985 u76 76) u106 106),Z261⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z3183 u30 30) u46 46),(R Z5220 u126 126),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1229 87),Z3860,(R (R Z5837 u102 102) u126 126),(R u87 Z1229 87)⟩,⟨Z1784,(R Z4736 u76 76),Z1784,Z1784⟩⟩,⟨⟨Z348,(R (R Z2679 u120 120) u124 124),(R (R Z5040 u76 76) u126 126),Z348⟩,⟨(R u87 Z968 87),Z3432,(R (R Z5290 u102 102) u126 126),(R u87 Z968 87)⟩,⟨(R u92 Z1349 92),Z3984,(R (R Z7263 u30 30) u94 94),(R u92 Z1349 92)⟩,⟨Z1962,Z4773,Z1962,Z1962⟩⟩,⟨⟨Z483,(R u87 Z2833 87),(R Z5093 u78 78),Z483⟩,⟨Z1096,Z3498,(R Z5467 u106 106),Z1096⟩,⟨Z1576,(R Z4148 u78 78),(R (R Z7657 u30 30) u94 94),Z1576⟩,⟨(R u43 Z2214 43),(R Z4862 u106 106),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R Z4892 u106 106) u126 126),(R u65 Z21 65)⟩,⟨(R u43 Z516 43),(R u56 (R u40 Z2852 40) 56),(R Z5101 u78 78),(R u43 Z516 43)⟩,⟨Z1105,Z3572,(R Z5508 u126 126),Z1105⟩,⟨(R u27 Z1585 27),(R (R Z4166 u78 78) u106 106),Z7663,(R u27 Z1585 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 Z2513 113),(R (R Z4935 u76 76) u126 126),(R u65 Z71 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R u107 Z3042 107),(R (R Z5165 u78 78) u102 102),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u87 Z1184 87),Z3715,(R (R Z5766 u102 102) u126 126),(R u87 Z1184 87)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z4616 u126 126),(R (R Z7792 u30 30) u94 94),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z285,(R u113 Z2558 113),(R (R Z5010 u76 76) u126 126),Z285⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z5262 u106 106),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1254,Z3868,(R (R Z6962 u30 30) u94 94),Z1254⟩,⟨Z1841,(R (R Z4745 u76 76) u106 106),Z1841,Z1841⟩⟩,⟨⟨(R u80 Z381 80),(R u113 Z2714 113),(R Z5058 u78 78),(R u80 Z381 80)⟩,⟨(R u92 Z1024 92),Z3451,(R Z5312 u126 126),(R u92 Z1024 92)⟩,⟨(R (R u92 (R (R Z1462 u76 76) u91 91) 92) u124 124),(R Z4044 u126 126),(R (R Z7456 u30 30) u94 94),(R (R u92 (R (R Z1462 u76 76) u91 91) 92) u124 124)⟩,⟨(R (R Z2048 u101 101) u111 111),Z4803,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z2251 43),(R (R Z4906 u76 76) u78 78),(R u65 Z28 65)⟩,⟨(R u43 (R u27 Z531 27) 43),(R u49 Z2902 49),(R (R Z5125 u78 78) u126 126),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1114,Z3613,(R Z5632 u106 106),Z1114⟩,⟨Z1602,Z4220,Z7679,Z1602⟩⟩,⟨⟨Z159,(R u113 Z2518 113),(R Z4956 u76 76),Z159⟩,⟨(R (R Z747 u16 16) u47 47),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R (R Z5176 u78 78) u126 126),(R (R Z747 u16 16) u47 47)⟩,⟨(R u87 Z1198 87),Z3739,Z5773,(R u87 Z1198 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4668 u126 126),Z7843,(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z2628,(R Z5014 u76 76),(R (R Z298 u78 78) u102 102)⟩,⟨Z908,(R (R Z3262 u111 111) u128 128),(R Z5269 u102 102),Z908⟩,⟨(R Z1306 u91 91),Z3878,(R (R Z7007 u30 30) u94 94),(R Z1306 u91 91)⟩,⟨(R u40 Z1856 40),(R Z4753 u78 78),(R u40 Z1856 40),(R u40 Z1856 40)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R u56 Z2750 56),(R Z5064 u78 78),(R (R Z455 u77 77) u105 105)⟩,⟨(R u92 Z1035 92),Z3460,Z5326,(R u92 Z1035 92)⟩,⟨(R Z1489 u30 30),(R Z4084 u76 76),(R (R Z7600 u30 30) u94 94),(R Z1489 u30 30)⟩,⟨(R u56 (R u40 Z2059 40) 56),(R Z4836 u126 126),(R u56 (R u40 Z2059 40) 56),(R u56 (R u40 Z2059 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 Z2505 49),(R (R (R Z4913 u76 76) u78 78) u102 102),(R u1 Z36 1)⟩,⟨(R (R Z588 u16 16) u28 28),(R u60 Z2959 60),(R (R Z5146 u78 78) u126 126),(R (R Z588 u16 16) u28 28)⟩,⟨Z1140,Z3619,(R Z5715 u126 126),Z1140⟩,⟨Z1614,(R Z4340 u102 102),(R (R Z7686 u64 64) u128 128),Z1614⟩⟩,⟨⟨(R u65 Z226 65),(R u113 Z2549 113),(R Z4965 u76 76),(R u65 Z226 65)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u45 Z3121 45),Z5193,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u56 Z1220 56),Z3854,(R (R Z5817 u102 102) u106 106),(R u56 Z1220 56)⟩,⟨Z1754,(R Z4732 u126 126),Z1754,Z1754⟩⟩,⟨⟨(R u87 Z332 87),(R u60 (R u56 Z2646 56) 60),(R (R (R Z5030 u76 76) u102 102) u106 106),(R u87 Z332 87)⟩,⟨Z931,Z3339,Z5276,Z931⟩,⟨(R u92 Z1337 92),Z3885,(R (R Z7229 u30 30) u94 94),(R u92 Z1337 92)⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z4759 u78 78),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩⟩,⟨⟨Z472,Z2787,(R (R Z5086 u78 78) u126 126),Z472⟩,⟨(R u87 Z1070 87),Z3467,Z5464,(R u87 Z1070 87)⟩,⟨Z1572,(R (R Z4114 u76 76) u126 126),(R (R Z7653 u30 30) u94 94),Z1572⟩,⟨(R (R Z2176 u41 41) u46 46),Z4858,(R (R Z2176 u41 41) u46 46),(R (R Z2176 u41 41) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2509 113),(R Z4924 u76 76),(R u65 Z65 65)⟩,⟨(R u45 Z628 45),(R (R Z2994 u124 124) u126 126),(R Z5158 u78 78),(R u45 Z628 45)⟩,⟨(R Z1146 u94 94),Z3707,(R Z5755 u106 106),(R Z1146 u94 94)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z4560 u102 102),(R (R Z7777 u30 30) u94 94),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z262,(R u113 Z2553 113),(R (R Z4989 u76 76) u126 126),Z262⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z5241 u106 106),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1230 87),Z3861,(R (R Z6849 u30 30) u94 94),(R u87 Z1230 87)⟩,⟨(R u43 Z1789 43),(R Z4738 u76 76),(R u43 Z1789 43),(R u43 Z1789 43)⟩⟩,⟨⟨Z353,(R (R Z2680 u120 120) u124 124),(R (R (R Z5045 u76 76) u106 106) u126 126),Z353⟩,⟨(R Z986 u91 91),Z3433,(R Z5292 u106 106),(R Z986 u91 91)⟩,⟨(R Z1358 u94 94),Z4016,(R (R (R (R Z7264 u30 30) u64 64) u94 94) u128 128),(R Z1358 u94 94)⟩,⟨(R (R (R Z2043 u101 101) u104 104) u111 111),Z4774,(R (R (R Z2043 u101 101) u104 104) u111 111),(R (R (R Z2043 u101 101) u104 104) u111 111)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R u56 (R u40 Z2843 40) 56),(R (R Z5094 u78 78) u102 102),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1098,Z3500,(R Z5471 u126 126),Z1098⟩,⟨(R u27 Z1578 27),(R Z4152 u78 78),(R (R Z7658 u30 30) u94 94),(R u27 Z1578 27)⟩,⟨(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59),(R Z4866 u126 126),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 (R u43 Z2245 43) 60),(R Z4893 u106 106),(R u65 Z23 65)⟩,⟨(R u43 Z519 43),(R u56 Z2853 56),(R Z5117 u78 78),(R u43 Z519 43)⟩,⟨Z1107,Z3575,(R Z5609 u102 102),Z1107⟩,⟨Z1588,(R (R Z4168 u78 78) u106 106),Z7665,Z1588⟩⟩,⟨⟨(R u1 Z91 1),(R u113 Z2515 113),(R Z4936 u76 76),(R u1 Z91 1)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R Z3047 u91 91) u124 124),(R (R (R Z5166 u78 78) u102 102) u106 106),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u87 Z1187 87),Z3716,(R Z5767 u102 102),(R u87 Z1187 87)⟩,⟨(R u92 (R u80 Z1657 80) 92),(R (R Z4628 u102 102) u106 106),(R (R (R (R Z7793 u30 30) u64 64) u94 94) u128 128),(R u92 (R u80 Z1657 80) 92)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R u49 Z2579 49),(R Z5011 u76 76),(R (R Z295 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z5266 u126 126),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u27 Z1255 27),Z3873,(R (R Z6973 u30 30) u94 94),(R u27 Z1255 27)⟩,⟨(R u40 Z1849 40),(R (R Z4749 u76 76) u126 126),(R u40 Z1849 40),(R u40 Z1849 40)⟩⟩,⟨⟨(R u80 Z390 80),(R u113 Z2720 113),(R Z5060 u78 78),(R u80 Z390 80)⟩,⟨(R u92 Z1030 92),Z3452,Z5320,(R u92 Z1030 92)⟩,⟨(R (R u92 (R (R Z1463 u76 76) u91 91) 92) u124 124),(R (R Z4052 u76 76) u78 78),(R (R Z7457 u30 30) u94 94),(R (R u92 (R (R Z1463 u76 76) u91 91) 92) u124 124)⟩,⟨(R u56 (R u40 Z2052 40) 56),(R Z4807 u106 106),(R u56 (R u40 Z2052 40) 56),(R u56 (R u40 Z2052 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u60 (R u43 Z2252 43) 60),(R (R Z4908 u76 76) u78 78),(R u65 Z30 65)⟩,⟨(R (R Z559 u76 76) u91 91),Z2946,(R Z5138 u78 78),(R (R Z559 u76 76) u91 91)⟩,⟨Z1125,Z3614,(R Z5642 u106 106),Z1125⟩,⟨(R u87 Z1607 87),(R Z4232 u106 106),(R (R Z7681 u64 64) u128 128),(R u87 Z1607 87)⟩⟩,⟨⟨Z164,(R u113 Z2521 113),(R (R Z4958 u76 76) u102 102),Z164⟩,⟨(R u80 Z756 80),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z5177 u78 78),(R u80 Z756 80)⟩,⟨Z1215,Z3756,(R (R Z5777 u106 106) u126 126),Z1215⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4688 u106 106) u126 126),(R (R Z7847 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R u60 (R u56 Z2633 56) 60),(R (R Z5015 u76 76) u106 106),(R (R Z299 u78 78) u102 102)⟩,⟨Z920,(R (R Z3263 u111 111) u125 125),Z5270,Z920⟩,⟨Z1315,Z3880,(R (R Z7033 u64 64) u128 128),Z1315⟩,⟨(R (R Z1884 u104 104) u108 108),(R Z4755 u78 78),(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩⟩,⟨⟨Z459,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z5071 u78 78) u126 126),Z459⟩,⟨Z1038,Z3462,(R Z5371 u126 126),Z1038⟩,⟨(R Z1490 u30 30),(R Z4088 u76 76),(R (R Z7601 u30 30) u94 94),(R Z1490 u30 30)⟩,⟨(R u56 (R u40 Z2061 40) 56),Z4849,(R u56 (R u40 Z2061 40) 56),(R u56 (R u40 Z2061 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2506 113),(R (R (R Z4919 u76 76) u78 78) u126 126),(R u1 Z40 1)⟩,⟨(R (R Z590 u16 16) u28 28),(R u60 Z2960 60),(R Z5148 u78 78),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1142 u94 94),Z3620,Z5716,(R Z1142 u94 94)⟩,⟨(R u87 Z1618 87),(R Z4532 u106 106),(R (R Z7687 u64 64) u128 128),(R u87 Z1618 87)⟩⟩,⟨⟨Z249,(R u113 Z2550 113),(R Z4981 u76 76),Z249⟩,⟨(R u112 (R u80 Z823 80) 112),(R (R (R Z3181 u30 30) u46 46) u64 64),Z5197,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u56 Z1221 56),Z3858,(R (R (R Z5826 u102 102) u106 106) u126 126),(R u56 Z1221 56)⟩,⟨Z1755,(R (R Z4733 u76 76) u78 78),Z1755,Z1755⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z2675 u120 120) u124 124),(R (R (R Z5034 u76 76) u102 102) u126 126),(R u87 Z336 87)⟩,⟨Z932,Z3351,(R Z5283 u126 126),Z932⟩,⟨(R u92 Z1347 92),Z3886,(R (R Z7237 u64 64) u128 128),(R u92 Z1347 92)⟩,⟨(R (R Z1889 u104 104) u108 108),(R (R Z4762 u78 78) u106 106),(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩⟩,⟨⟨Z475,(R u56 Z2795 56),(R Z5091 u78 78),Z475⟩,⟨(R u87 Z1072 87),Z3488,(R Z5465 u102 102),(R u87 Z1072 87)⟩,⟨(R u27 Z1573 27),(R (R Z4116 u76 76) u126 126),(R (R Z7655 u30 30) u94 94),(R u27 Z1573 27)⟩,⟨(R (R Z2177 u41 41) u46 46),Z4859,(R (R Z2177 u41 41) u46 46),(R (R Z2177 u41 41) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2510 113),(R Z4927 u76 76),(R u65 Z66 65)⟩,⟨(R u45 Z634 45),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z5159 u78 78) u106 106),(R u45 Z634 45)⟩,⟨(R Z1147 u94 94),Z3708,(R Z5759 u126 126),(R Z1147 u94 94)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z4568 u106 106),(R (R Z7778 u30 30) u94 94),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z263,(R u113 Z2554 113),(R Z4990 u76 76),Z263⟩,⟨(R u49 (R u1 Z849 1) 49),Z3211,(R Z5245 u126 126),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1232 87),Z3863,(R (R Z6851 u30 30) u94 94),(R u87 Z1232 87)⟩,⟨(R u107 Z1815 107),(R Z4740 u76 76),(R u107 Z1815 107),(R u107 Z1815 107)⟩⟩,⟨⟨Z354,Z2681,(R (R Z5046 u76 76) u106 106),Z354⟩,⟨Z989,Z3434,(R Z5296 u126 126),Z989⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R Z4020 u102 102),(R (R Z7414 u30 30) u94 94),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R (R (R Z2044 u101 101) u104 104) u111 111),(R Z4778 u106 106),(R (R (R Z2044 u101 101) u104 104) u111 111),(R (R (R Z2044 u101 101) u104 104) u111 111)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R u56 (R u40 Z2846 40) 56),(R Z5095 u78 78),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1099,Z3517,(R Z5479 u126 126),Z1099⟩,⟨(R u27 Z1579 27),(R Z4156 u78 78),(R (R (R (R Z7659 u30 30) u64 64) u94 94) u128 128),(R u27 Z1579 27)⟩,⟨(R u107 Z2238 107),(R Z4870 u106 106),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10682 ok10682)
