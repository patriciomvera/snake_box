import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s39139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 57349) (lf 57349)) (node (lf 10671579275) (lf 10603446300) (lf 10671579275) (lf 10671579275)) (node (lf 1098981675319574692) (lf 8560136001704948105224) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728659) (lf 7674728330355460833316) (lf 1728659) (lf 1728659))) (node (node (lf 79791760533807327459983364) (lf 3277113) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819747502366670982) (lf 12080382004) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11658617006051033448476) (lf 7231979437793722482700) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1728667) (lf 9002947953457562779696) (lf 1728667) (lf 1728667))) (node (node (lf 918828891447050372) (lf 3506545) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350181) (lf 950362884998135822) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 6567833605142233874452) (lf 57729796874249) (lf 57729796874249)) (lf 16040927463)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 950373882530496562) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 134152230699056) (lf 121509793800333) (lf 121509793800333)) (lf 7315726385))) (node (node (node (lf 1335443) (lf 3358995) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 12482723868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 135802505322663) (lf 91268860657676) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 7674692302657953431590) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 92919001391241) (lf 3408201) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670245) (lf 7600977394952135344186) (lf 3288670245) (lf 3288670245)) (node (lf 105015844192414) (lf 96766553096206) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738600517712) (lf 9003074055346641010738) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577771) (lf 1071972719723921428) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013001) (lf 8560226080294565445652) (lf 119311039013001) (lf 119311039013001)) (lf 128108608430249)) (node (node (lf 117110136283283) (lf 100065222246416) (lf 117110136283283) (lf 117110136283283)) (node (lf 92484965266054652776169490) (lf 950373883738456132) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858300559) (lf 114361960628286) (lf 114912858300559) (lf 114912858300559)) (lf 7852564565))) (node (node (node (lf 11074084997) (lf 3473695) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 10603986974) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 7674584201973245181964) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 7231979454286396899370) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 3539285) (lf 10403045515) (lf 10403045515)) (node (lf 97318121808009) (lf 14161084424) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 7231970431693979353102) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 9003074060844199149628) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898509) (lf 11275624488) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709976289488486564) (lf 950350791846445092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 127554355527716) (lf 13893214411) (lf 13893214411)) (lf 15772246187)) (node (node (lf 3691241495) (lf 918817891967795224) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 6493884492663606050824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465229) (lf 134156257230956) (lf 5436465229) (lf 5436465229)) (lf 16577781943))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 6863008545114027376684) (lf 99517145063557) (lf 99517145063557)) (node (lf 103916399648923) (lf 9002776796880513089548) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 7231970450385677025328) (lf 14564368585) (lf 14564368585))) (node (node (lf 42334217805837) (lf 3228003) (lf 42334217805837) (lf 42334217805837)) (node (lf 837764100167843978) (lf 950349690724188172) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 4899528711) (lf 129752305074196) (lf 4899528711) (lf 4899528711)) (lf 6778560549)) (node (node (lf 114910844559503) (lf 12483584058) (lf 114910844559503) (lf 114910844559503)) (node (lf 2886000655) (lf 950373881725190182) (lf 2886000655) (lf 2886000655)) (node (lf 100344827885064449117683724) (lf 103365502009386) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1957999)) (node (node (lf 84122774184073) (lf 810731502253277208) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852171285) (lf 129751499767816) (lf 7852171285) (lf 7852171285)) (node (lf 5436416017) (lf 7674638258362913259556) (lf 5436416017) (lf 5436416017)) (lf 2023615)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 837756402512576650) (lf 11274616860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1098981675319459988) (lf 6272532573176966791180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 8707908128071660404772) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 79791760605869320014209028) (lf 3244349) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 7822257256844736544822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685107373) (lf 7674728317161321299980) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 9003074054247129382960) (lf 6510321749) (lf 6510321749))) (node (node (lf 1140973575) (lf 3252619) (lf 1140973575) (lf 1140973575)) (node (lf 59927477755949) (lf 1098994317085540366) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614661) (lf 8707655917696434176020) (lf 114912455614661) (lf 114912455614661)) (lf 16040911047)) (node (node (lf 7748434236364146507923) (lf 1335392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401425) (lf 1098994319501459506) (lf 401425) (lf 401425)) (node (lf 8117504253868195217548) (lf 127555295051826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657385143260282928))) (node (node (node (lf 872488965) (lf 3293461) (lf 872488965) (lf 872488965)) (node (lf 87421577519247) (lf 14227767324) (lf 87421577519247) (lf 87421577519247)) (node (lf 1107986125593821334) (lf 103363488743436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729111) (lf 8560081977201117233194) (lf 729111) (lf 729111))) (node (node (lf 6198790635083801870468) (lf 3391821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766629) (lf 13422559304) (lf 7046766629) (lf 7046766629)) (node (lf 1630403) (lf 114358739402766) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 9002866895261339729980) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 113810124972175) (lf 10939990040) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460059277) (lf 14161362986) (lf 103915460059277) (lf 103915460059277)) (node (lf 7969930299079227113608) (lf 8781695095570539806740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1049465172316979368)) (node (node (lf 117110136283269) (lf 113259361976336) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816619602099) (lf 1098994320709419076) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 114362363281476) (lf 131405532717255) (lf 131405532717255)) (lf 16443662517))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 100066832859176) (lf 1466531) (lf 1466531)) (node (lf 33539064487979) (lf 9002749775282748817420) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 8560226092389193351210) (lf 2023575) (lf 2023575))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 792726454291169416) (lf 950357387037261832) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111478853765) (lf 8560226076996030562318) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 8781695118660283990078) (lf 1925283) (lf 1925283))) (node (node (lf 26939175837705) (lf 11543273516) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707709976289488437388) (lf 950362886474530852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 93469628776486) (lf 13893197963) (lf 13893197963)) (lf 7315693645)) (node (node (lf 10268893319) (lf 6641584554839210524696) (lf 10268893319) (lf 10268893319)) (node (lf 3557187605) (lf 78074452492296) (lf 3557187605) (lf 3557187605)) (node (lf 44535523123217) (lf 9002758795676143108132) (lf 44535523123217) (lf 44535523123217)) (lf 8255332411))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 112161729380396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911211163) (lf 8560081960708442816524) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 8781496952580097933360) (lf 761931) (lf 761931))) (node (node (lf 81000834017453136398098436) (lf 3391845) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1053944578863022218) (lf 950362884863918092) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503794375) (lf 6567779561946705330196) (lf 15503794375) (lf 15503794375)) (lf 15638241477)) (node (node (lf 114910844559497) (lf 13422362659) (lf 114910844559497) (lf 114910844559497)) (node (lf 7449436175) (lf 1098994318696153126) (lf 7449436175) (lf 7449436175)) (node (lf 130306155323595) (lf 127554758180906) (lf 130306155323595) (lf 130306155323595)) (lf 909415)) (node (node (lf 118757524684948) (lf 102264782405656) (lf 118757524684948) (lf 118757524684948)) (node (lf 64324987297813) (lf 6493992579054663139336) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 9002803831672416895012) (lf 114912858284177) (lf 114912858284177)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 10478020865789331144716) (lf 837764092583575580) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7986405427) (lf 81373255860236) (lf 7986405427) (lf 7986405427)) (node (lf 119311307415701) (lf 9003083054849314373668) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 116560447045686) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341815) (lf 8707908114877520871436) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 8560145031993947045938) (lf 6241820701) (lf 6241820701))) (node (node (lf 2080497675) (lf 3449251) (lf 2080497675) (lf 2080497675)) (node (lf 59926403915789) (lf 950356288330924052) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 7674647256766074994708) (lf 114912455614601) (lf 114912455614601)) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390276241) (lf 1044951124644003900) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898083468) (lf 104466221613116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679219))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1409392645) (lf 1409392645)) (node (lf 87421510402190) (lf 94568603549726) (lf 87421510402190) (lf 87421510402190)) (node (lf 450613) (lf 129751768203276) (lf 450613) (lf 450613)) (node (lf 581655) (lf 8707664936990316838954) (lf 581655) (lf 581655))) (node (node (lf 7379454317793767399556) (lf 3408207) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 116562057658446) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336097181701) (lf 7674584203072756809742) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 8781532987974186729532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600770206283894702214) (lf 286748) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 12751364158) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 91270471270436) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976939)) (node (node (lf 954862087049461892) (lf 900799096754339856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133603213615283) (lf 1098994321514725456) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071971074416656582) (lf 127557308317776) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1103514964915290292))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576115755) (lf 6567806579146423091212) (lf 34638576115755) (lf 34638576115755)) (node (lf 729173) (lf 9003074050948594499626) (lf 729173) (lf 729173))) (node (node (lf 24740957888523) (lf 3408225) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044931881915957384) (lf 950373879711924232) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412670172896167502018) (lf 91269397528596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 8707908152260916215888) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605750796) (lf 12080144436) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449485355) (lf 1062965521542905892) (lf 7449485355) (lf 7449485355)) (node (lf 59928551710789) (lf 107763280150566) (lf 59928551710789) (lf 59928551710789)) (lf 15906726093)) (node (node (lf 10671546503) (lf 7822176175558769311768) (lf 10671546503) (lf 10671546503)) (node (lf 29140480991253) (lf 91268592222216) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 7010528450110397169700) (lf 53331750395977) (lf 53331750395977)) (lf 2007229))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295844155546) (lf 9002812825677532119052) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1007691) (lf 8707718983484380266544) (lf 1007691) (lf 1007691))) (node (node (lf 95117487743109) (lf 3309933) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 1071972719187050508) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 8707601874500905631764) (lf 15503777927) (lf 15503777927)) (lf 15906676901)) (node (node (lf 936845489248256140) (lf 13690830883) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7449600015) (lf 950367285326413872) (lf 7449600015) (lf 7449600015)) (node (lf 130305886871693) (lf 97868346441776) (lf 130305886871693) (lf 130305886871693)) (lf 131407344877774)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 8560036922513145774088) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791167120) (lf 8781451909986754379812) (lf 114912791167120) (lf 114912791167120)) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1597575) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 954857684640038940) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015642841239) (lf 6936642381429482881036) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 8781442903887011250214) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92918464454789) (lf 3260741) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128487) (lf 112162668904506) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309471) (lf 7674512145478718750734) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 8707908135768241799218) (lf 1810637) (lf 1810637))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 90673421238059478307602444) (lf 950367283447365652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906181) (lf 8560136008302017871892) (lf 128107668906181) (lf 128107668906181)) (lf 860233)) (node (node (lf 83418980840614172431630340) (lf 86871082516496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318323159184) (lf 950373883335802942) (lf 97318323159184) (lf 97318323159184)) (node (lf 100948774286038799349235726) (lf 129754989428796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 109961766567966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 434217) (lf 6493992581253686394892) (lf 434217) (lf 434217)) (node (lf 1777863) (lf 8560136020396645777450) (lf 1777863) (lf 1777863))) (node (node (lf 9597722763) (lf 3375445) (lf 9597722763) (lf 9597722763)) (node (lf 128104447402149) (lf 116010288668720) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412128261) (lf 8560054940210190172174) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 8707908141265799938108) (lf 1876163) (lf 1876163))) (node (node (lf 927828394254614662) (lf 116559171977244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915460010125) (lf 15570985064) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 103365099356196) (lf 5167996939) (lf 5167996939)) (lf 15906726091)) (node (node (lf 3691192343) (lf 774702701744455704) (lf 3691192343) (lf 3691192343)) (node (lf 6863008549520194945170) (lf 1071986467847127148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071970524325265550) (lf 129757942218856) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023667))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 11275075624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105016045559987) (lf 7674611223571009454092) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 8707664940288851722288) (lf 6510288921) (lf 6510288921))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 7181131819) (lf 1098994316682887176) (lf 7181131819) (lf 7181131819)) (node (lf 8412670172895966150788) (lf 103364025614356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8781713156148537688168) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015053) (lf 12214362166) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228259855) (lf 950357389050527782) (lf 4228259855) (lf 4228259855)) (node (lf 59928820162573) (lf 130853024677926) (lf 59928820162573) (lf 59928820162573)) (lf 15906676909)) (node (node (lf 1253401) (lf 7822194189957278826520) (lf 1253401) (lf 1253401)) (node (lf 4094074901) (lf 104462731952136) (lf 4094074901) (lf 4094074901)) (node (lf 53331750395921) (lf 8781415881189735350308) (lf 53331750395921) (lf 53331750395921)) (lf 16443613373))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 109963242962996) (lf 100616656707719) (lf 100616656707719)) (node (lf 33539064504365) (lf 8560136003903971360780) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810643) (lf 8781532981377116962864) (lf 1810643) (lf 1810643))) (node (node (lf 774698310208405636) (lf 3408241) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 950349690858405902) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 6567806583544469602324) (lf 40136939708425) (lf 40136939708425)) (lf 1892455)) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (node (lf 11142328850567661961230) (lf 1071972721602969648) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130306960662733) (lf 114361021104176) (lf 130306960662733) (lf 130306960662733)) (lf 7449944145)) (node (node (lf 3959660571) (lf 10201333784) (lf 3959660571) (lf 3959660571)) (node (lf 134702859460773) (lf 8560081958509419560968) (lf 134702859460773) (lf 134702859460773)) (node (lf 679955) (lf 8560136017098110894116) (lf 679955) (lf 679955)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 90117) (lf 90117)) (node (lf 12550660251) (lf 927828389891653660) (lf 12550660251) (lf 12550660251)) (node (lf 1098981675319574676) (lf 8560226073697495678984) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 8560226089090658467876) (lf 1744981) (lf 1744981))) (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981128999074) (lf 102266795671606) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1423171021246464044) (lf 8560145011103226118156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1663131) (lf 8707908134668730171440) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401540) (lf 3539313) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 950363984509779982) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 6936768486617095995412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577798375)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 1044951123972915250) (lf 401453) (lf 401453)) (node (lf 130305886822541) (lf 103366038880306) (lf 130305886822541) (lf 130305886822541)) (lf 7315529777))) (node (node (node (lf 1597587) (lf 3424531) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399822) (lf 13422362652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855784546461073558) (lf 93467883945996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 8560226090190170095654) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110511187435657) (lf 3424585) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786647049) (lf 112163608428616) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 103363622961166) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 7231979464182001549372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113809185431691) (lf 13087408144) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915460059301) (lf 1098994317488193556) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035209) (lf 8781587009179482718228) (lf 128107132035209) (lf 128107132035209)) (lf 128108474212521)) (node (node (lf 99516071190661) (lf 102264245534736) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031319406406334308386) (lf 1044951125180874820) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967751) (lf 127556100358206) (lf 131405666967751) (lf 131405666967751)) (lf 7852433461))) (node (node (node (lf 13221568645) (lf 3522847) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 94569274638376) (lf 1351843) (lf 1351843)) (node (lf 34638710399027) (lf 8560027917512914272268) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 8560145027595900534826) (lf 1728663) (lf 1728663))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289445) (lf 950349690455752712) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840344261) (lf 8560136005003482988558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 8560172060188781084734) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854089) (lf 13087604776) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707655931444491223180) (lf 950352990869733412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 129753378816036) (lf 15772262603) (lf 15772262603)) (lf 1071986469458493610)) (node (node (lf 3691175943) (lf 954846689523630104) (lf 3691175943) (lf 3691175943)) (node (lf 1482805) (lf 6936606350433440595976) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 134156391448686) (lf 44535523155985) (lf 44535523155985)) (lf 974965))) (node (node (node (lf 11208302727) (lf 3506477) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 100067101294636) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399583387) (lf 6936768482219049484300) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 7674692308155511570480) (lf 14564368537) (lf 14564368537))) (node (node (lf 80999653353768227677749252) (lf 3260771) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 950350790235832332) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6912860231) (lf 134150351650836) (lf 6912860231) (lf 6912860231)) (lf 107598678076773038304034852)) (node (node (lf 97316510998665) (lf 12482797626) (lf 97316510998665) (lf 97316510998665)) (node (lf 7449436199) (lf 1044951123167608870) (lf 7449436199) (lf 7449436199)) (node (lf 100344827939109294114947084) (lf 104465013653546) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449960527)) (node (node (lf 119307280490633) (lf 100065759117336) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661720085) (lf 130851011411976) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223377) (lf 8560081973902582349860) (lf 6510223377) (lf 6510223377)) (lf 1958079)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 33537051025429) (lf 900812289282998300) (lf 33537051025429) (lf 33537051025429)) (node (lf 1499191) (lf 6493893502061884063756) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9003056033251550101540) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 84122371432583) (lf 3277117) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (node (lf 12685058221) (lf 8707745985290935238668) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 7231970451485188653106) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080514063) (lf 3375481) (lf 2080514063) (lf 2080514063)) (node (lf 59926672416781) (lf 14161182740) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 8781442893991406600212) (lf 128106595147973) (lf 128106595147973)) (lf 16040911015)) (node (node (lf 1220629) (lf 786499) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 950363987596787772) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 129754318340146) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657385142991847472))) (node (node (node (lf 1409359877) (lf 3408153) (lf 1409359877) (lf 1409359877)) (node (lf 105014032031895) (lf 786460) (lf 105014032031895) (lf 105014032031895)) (node (lf 1107989974220062870) (lf 107761535320076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680007) (lf 8707655929791062081578) (lf 680007) (lf 680007))) (node (node (lf 7379454313395251101828) (lf 3457357) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 113263388508236) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 127552879132686) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 7674728343549600366652) (lf 942183) (lf 942183))) (node (node (lf 113810124955787) (lf 10201096216) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812884139) (lf 14161412144) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560226109437932765320) (lf 9003056024455457079316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541313192)) (node (node (lf 810731505810817156) (lf 116557896908816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617462112403) (lf 1044951125986181200) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 127556503011396) (lf 113813078204559) (lf 113813078204559)) (lf 16443547861))) (node (node (node (lf 11074183301) (lf 3260709) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 7527091329569755938856) (lf 1351717) (lf 1351717)) (node (lf 33539064487963) (lf 6936723446222775697420) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108004269683425430) (lf 8707800044979138199594) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044931881915957412) (lf 950362884595482632) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125908377247941) (lf 8707800029585975410702) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 8781713133058793504830) (lf 1990851) (lf 1990851))) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288686631) (lf 950363985986175012) (lf 3288686631) (lf 3288686631)) (node (lf 15772246155) (lf 96768163708966) (lf 15772246155) (lf 15772246155)) (lf 7315693613)) (node (node (lf 12282175639) (lf 6862945483724127797272) (lf 12282175639) (lf 12282175639)) (node (lf 7852171315) (lf 6493893499862860808200) (lf 7852171315) (lf 7852171315)) (node (lf 6510223439) (lf 6494019616045590200356) (lf 6510223439) (lf 6510223439)) (lf 8255266875))) (node (node (node (lf 13355835527) (lf 3506479) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 113261241024556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 102816351084699) (lf 8707655913298387664908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 9002857881465015205936) (lf 1007709) (lf 1007709))) (node (node (lf 95117487743115) (lf 3178861) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 950367282910494732) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 6936714443421567451156) (lf 13490512007) (lf 13490512007)) (lf 15638241445)) (node (node (lf 792713258540826760) (lf 13423108168) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4228177935) (lf 1062965521945559082) (lf 4228177935) (lf 4228177935)) (node (lf 114912724082829) (lf 129753781469226) (lf 114912724082829) (lf 114912724082829)) (lf 909391)) (node (node (lf 972861642219094152) (lf 7379535382582227583000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103915996995749) (lf 6936714436824497684488) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912724066449) (lf 6936777502612443775012) (lf 114912724066449) (lf 114912724066449)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 1138823) (lf 1138823)) (node (lf 10478164980977407000588) (lf 11543085084) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309031) (lf 6272559594774731063308) (lf 4228309031) (lf 4228309031)) (node (lf 134704738771093) (lf 6936741474914936373286) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 12214599734) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 8781713105571002810380) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241755165) (lf 8707718984583891894322) (lf 6241755165) (lf 6241755165))) (node (node (lf 43432789794827) (lf 3473785) (lf 43432789794827) (lf 43432789794827)) (node (lf 59927477723149) (lf 950357387842568212) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311039013061) (lf 8707664924895688933396) (lf 119311039013061) (lf 119311039013061)) (lf 1908841)) (node (node (lf 46732801155093) (lf 7526956208386795044880) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879678120) (lf 1062965523153518652) (lf 11879678120) (lf 11879678120)) (node (lf 1695823) (lf 107764756545596) (lf 1695823) (lf 1695823)) (lf 8255332403))) (node (node (node (lf 2483134469) (lf 3391773) (lf 2483134469) (lf 2483134469)) (node (lf 104464276209814) (lf 98966650126366) (lf 104464276209814) (lf 104464276209814)) (node (lf 3691323417) (lf 130851279847436) (lf 3691323417) (lf 3691323417)) (node (lf 974871) (lf 9002812842170206535722) (lf 974871) (lf 974871))) (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 7046766601) (lf 13825212494) (lf 7046766601) (lf 7046766601)) (node (lf 55531042054213) (lf 6936723447322287325198) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 8560226102284798001212) (lf 1892581) (lf 1892581))) (node (node (lf 927820697673220230) (lf 1335324) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 130304007577765) (lf 14161526846) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 93469494558756) (lf 1663051) (lf 1663051)) (lf 7315742763)) (node (node (lf 954862087250813060) (lf 918813495263854608) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816619585683) (lf 1062977069569114216) (lf 102816619585683) (lf 102816619585683)) (node (lf 936862535504150670) (lf 129756331606096) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023543))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 112161460944936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94902964506261946789871642) (lf 6936741460621285212172) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385241) (lf 6936777509209513541680) (lf 5973385241) (lf 5973385241))) (node (node (lf 42333143932939) (lf 3440993) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044931881915941000) (lf 1044951121154342920) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7822338331541218279556) (lf 93468420816916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 8781695128555888640080) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228259879) (lf 1071972720797663268) (lf 4228259879) (lf 4228259879)) (node (lf 42336231399437) (lf 114360350015526) (lf 42336231399437) (lf 42336231399437)) (lf 15906726061)) (node (node (lf 12282224791) (lf 6715389545532692463640) (lf 12282224791) (lf 12282224791)) (node (lf 64324987412517) (lf 93467615510536) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 7674611236765148987428) (lf 5436448841) (lf 5436448841)) (lf 1941725))) (node (node (node (lf 1122313) (lf 3277107) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (node (lf 846779546229620890) (lf 7010609501709550452748) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 614427) (lf 8781505959779352690736) (lf 614427) (lf 614427))) (node (node (lf 112709673787525) (lf 3342701) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 1098994316951322636) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 9002749779680795328532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443547845)) (node (node (lf 936845489248256136) (lf 13690830915) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11142112670088564097038) (lf 950373882396278832) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 121510062301381) (lf 103365904662576) (lf 121510062301381) (lf 121510062301381)) (lf 7449976937)) (node (node (lf 2080612379) (lf 112160387203096) (lf 2080612379) (lf 2080612379)) (node (lf 134702322573477) (lf 6936741458422261956616) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912656949392) (lf 9002812838871671652388) (lf 114912656949392) (lf 114912656949392)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038557708) (lf 12080021532) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 135802505322675) (lf 8707529812508821061644) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 9002812839971183280166) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751782921) (lf 113262180548666) (lf 2751782921) (lf 2751782921)) (node (lf 12819325111) (lf 90169483231246) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 8781695112063214223410) (lf 794719) (lf 794719))) (node (node (lf 5301723143) (lf 3416479) (lf 5301723143) (lf 5301723143)) (node (lf 97318390292645) (lf 950373880517230612) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 8707709960891962720276) (lf 119310502109321) (lf 119310502109321)) (lf 860201)) (node (node (lf 83418980840616371454885892) (lf 92368640737296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 1062965523287736382) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 130854501072956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1108019665060905138))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 112160789856286) (lf 303139) (lf 303139)) (node (lf 434201) (lf 6567779557548658819084) (lf 434201) (lf 434201)) (node (lf 2023641) (lf 8707709972986590625834) (lf 2023641) (lf 2023641))) (node (node (lf 10403029131) (lf 3391829) (lf 10403029131) (lf 10403029131)) (node (lf 97318121824393) (lf 950336496316022792) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681079912863791333380) (lf 6936768483318561112078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 8781695117560772362300) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 116561319460892) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 15839420524) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181295691) (lf 104464611000356) (lf 7181295691) (lf 7181295691)) (lf 15906726059)) (node (node (lf 2080563219) (lf 819738698689249304) (lf 2080563219) (lf 2080563219)) (node (lf 8929061901273753084066) (lf 1099008065611399276) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1712209) (lf 130857453863016) (lf 1712209) (lf 1712209)) (lf 16577880247))) (node (node (node (lf 1543626759) (lf 3326251) (lf 1543626759) (lf 1543626759)) (node (lf 99517413531813) (lf 7527172394363048755240) (lf 99517413531813) (lf 99517413531813)) (node (lf 105016045559979) (lf 8560054939110678544396) (lf 105016045559979) (lf 105016045559979)) (node (lf 729161) (lf 8781451916583824146480) (lf 729161) (lf 729161))) (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 950337596096102412) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 104463537258516) (lf 1630279) (lf 1630279)) (lf 7315693605)) (node (node (lf 114908697059469) (lf 13087719478) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449600049) (lf 950362886608748582) (lf 7449600049) (lf 7449600049)) (node (lf 59928551661581) (lf 134151559610406) (lf 59928551661581) (lf 59928551661581)) (lf 130307497500845)) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 7852236853) (lf 107761266884616) (lf 7852236853) (lf 7852236853)) (node (lf 5436448785) (lf 9002776810074652622884) (lf 5436448785) (lf 5436448785)) (lf 15906611389))) (node (node (node (lf 40134926016521) (lf 3424567) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 112162266251316) (lf 127005875314855) (lf 127005875314855)) (node (lf 33539064504349) (lf 8707709956493916209164) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810635) (lf 8560226095687728234544) (lf 1810635) (lf 1810635))) (node (node (lf 918813498284261508) (lf 3441009) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538124898317) (lf 950350790370050062) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 6936741465019331723284) (lf 57729796874309) (lf 57729796874309)) (lf 7047274567)) (node (node (lf 82814444134824463330082835) (lf 13825065027) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11142328850567661928462) (lf 1098994319367241776) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 121510062301325) (lf 127555160834096) (lf 121510062301325) (lf 121510062301325)) (lf 7449944113)) (node (node (lf 3959676955) (lf 7527172385566955733016) (lf 3959676955) (lf 3959676955)) (node (lf 134702859460757) (lf 9002812823478508863496) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745107) (lf 8707709969688055742500) (lf 1745107) (lf 1745107)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3293449) (lf 155659) (lf 155659)) (node (lf 12550627475) (lf 819747494782369820) (lf 12550627475) (lf 12550627475)) (node (lf 1098977826827436180) (lf 78074720927756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 8707800041680603316260) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035920284480454790) (lf 7379535399074901999670) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1423171020843745308) (lf 8707718963693170966540) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 120960373571738) (lf 8781695110963702595632) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1044951121556996110) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 7674638249566820237332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257863)) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (node (lf 3288670225) (lf 1062965522482430002) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 104465550524466) (lf 130306960629901) (lf 130306960629901)) (lf 7047094321))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777367054) (lf 13690830876) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1107989974220161190) (lf 96766418878476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729159) (lf 6936768498711723900970) (lf 729159) (lf 729159))) (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128485) (lf 113263120072776) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 104463134605326) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 8560145037491505184828) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87420906365063) (lf 756688304778575896) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 14161313828) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 9002947938064399990804) (lf 128107668906121) (lf 128107668906121)) (lf 128108541542600)) (node (node (lf 117108257235077) (lf 109960827043856) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 1062965523690389572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858267791) (lf 129755123646526) (lf 114912858267791) (lf 114912858267791)) (lf 13724904574675183108148))) (node (node (node (lf 10000375941) (lf 3178789) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 98967321215016) (lf 1368227) (lf 1368227)) (node (lf 34638710399019) (lf 8707601870102859120652) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 8707718980185845383210) (lf 2023623) (lf 2023623))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 950350789967396872) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 8781496933888400261134) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 8560226103384309628990) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 11543085091) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488486540) (lf 950356289404665892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 130852890460196) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 10268893331) (lf 83569326391320) (lf 10268893331) (lf 10268893331)) (node (lf 4094074931) (lf 7010393326728413020168) (lf 4094074931) (lf 4094074931)) (node (lf 53331750412361) (lf 6494001601647080685604) (lf 53331750412361) (lf 53331750412361)) (lf 958569))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 102266124582956) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911276715) (lf 7231916387398939181068) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 8560136023695180660784) (lf 14564270233) (lf 14564270233))) (node (node (lf 81000834017446539126980612) (lf 3309923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 950356287794053132) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302181895) (lf 6272631656766815633428) (lf 5302181895) (lf 5302181895)) (lf 15906709733)) (node (node (lf 114908697043081) (lf 13087752250) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228210703) (lf 1062965521677123622) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114897932) (lf 107763548586026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 909419)) (node (node (lf 84122707067016) (lf 7379517368183718068248) (lf 84122707067016) (lf 84122707067016)) (node (lf 64325524299813) (lf 134149546344456) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 8707655926492527198244) (lf 114912858317001) (lf 114912858317001)) (lf 16510730430)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 33537050976269) (lf 918826688060915740) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309043) (lf 6936615359831718608908) (lf 4228309043) (lf 4228309043)) (node (lf 102762089264516544363790356) (lf 8781713118765142343716) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 92918464454791) (lf 3309885) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663461) (lf 112162400469046) (lf 26940786663461) (lf 26940786663461)) (node (lf 103916332548268) (lf 8560226075896518934540) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321693) (lf 7674692309255023198258) (lf 6510321693) (lf 6510321693))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538124849165) (lf 950349691261059092) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 9002803822876323872788) (lf 110514274869385) (lf 110514274869385)) (lf 16577781927)) (node (node (lf 46731190509587) (lf 1597536) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288702993) (lf 950367286131720252) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 130853829984306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657384043480219696))) (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 105014032031887) (lf 954875276826345500) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653868811560468630) (lf 114358605185036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778311) (lf 9002803834970951778346) (lf 778311) (lf 778311))) (node (node (lf 7379454317793297612932) (lf 3490125) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670217) (lf 116561923440716) (lf 3288670217) (lf 3288670217)) (node (lf 1613893) (lf 130851414065166) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 8560172059089269456956) (lf 942187) (lf 942187))) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (node (lf 130303739125901) (lf 14161428530) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 8781713109969049321492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108407095464)) (node (node (lf 954846693886673028) (lf 9664462864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133602945179827) (lf 1062965524495695952) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 129755526299716) (lf 131405532717199) (lf 131405532717199)) (lf 16443547829))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 7822239234749645635624) (lf 29140078370853) (lf 29140078370853)) (node (lf 67624059232307) (lf 8560036924712169029644) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288981) (lf 8781587021274110623786) (lf 6510288981) (lf 6510288981))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 8560081976655523119240) (lf 950363984107126792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111747289221) (lf 8781587005880947834894) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 8560226106682844512324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398541) (lf 12080021539) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228259883) (lf 950373881590972452) (lf 4228259883) (lf 4228259883)) (node (lf 8634004080183119200394) (lf 103365233573926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315497005)) (node (node (lf 10671546515) (lf 92369177608216) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834789) (lf 9002677715489687502856) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412305) (lf 6567806592340562624548) (lf 53331750412305) (lf 53331750412305)) (lf 2007277))) (node (node (node (lf 11208417415) (lf 3522863) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 116559775957036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295844221098) (lf 9002803818478277361676) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 761883) (lf 7674701315354766327856) (lf 761883) (lf 761883))) (node (node (lf 112709673787531) (lf 3244397) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131685) (lf 1044951121422778380) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 7674584206371291693076) (lf 15503843527) (lf 15503843527)) (lf 16443613413)) (node (node (lf 936828446616682632) (lf 13422362691) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7449600039) (lf 950357389721616432) (lf 7449600039) (lf 7449600039)) (node (lf 130305886871749) (lf 130853293113386) (lf 130305886871749) (lf 130305886871749)) (lf 16040943823)) (node (node (lf 118757524684936) (lf 7527109335172172431384) (lf 118757524684936) (lf 118757524684936)) (node (lf 103915996995733) (lf 8560027915313891016712) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912791199944) (lf 7674647265562168016932) (lf 114912791199944) (lf 114912791199944)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 10478164998020038606868) (lf 900814488306286620) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 93696104730988573316399126) (lf 6493920523659648335884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 6936768496512700645414) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288670247) (lf 7527172402059630149686) (lf 3288670247) (lf 3288670247)) (node (lf 4228341791) (lf 9003074034455920082956) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 9002893911361545863218) (lf 14832804045) (lf 14832804045))) (node (node (lf 5301723147) (lf 3506553) (lf 5301723147) (lf 5301723147)) (node (lf 90671650296583557193433100) (lf 950362885400789012) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 9002812830075578630164) (lf 128107132035269) (lf 128107132035269)) (lf 860263)) (node (node (lf 46731190509573) (lf 684626314640162832) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879678096) (lf 1071972722408276028) (lf 11879678096) (lf 11879678096)) (node (lf 61028197556295) (lf 114361826410556) (lf 61028197556295) (lf 61028197556295)) (lf 16577896691))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 104464276209806) (lf 100066161770526) (lf 104464276209806) (lf 104464276209806)) (node (lf 450601) (lf 134149814779916) (lf 450601) (lf 450601)) (node (lf 103367511432038938879508502) (lf 7010609518202224869418) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 2885787659) (lf 3490127) (lf 2885787659) (lf 2885787659)) (node (lf 97318121824421) (lf 14227865684) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734143692805) (lf 6936741461720796839950) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 8707800054874742849596) (lf 1925349) (lf 1925349))) (node (node (lf 927828394321764490) (lf 548892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103915728511117) (lf 14161576004) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 96768029491236) (lf 5302231115) (lf 5302231115)) (lf 7449960491)) (node (node (lf 1237015) (lf 711652306021744664) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 1071984268823871592) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656526) (lf 130855843250256) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 974951))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 113260972589096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665770) (lf 7010528436916257636364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 7674647272159237783600) (lf 6510288969) (lf 6510288969))) (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 1062965519663857672) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 96766955749396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 9003056057440805912656) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389090457605734408) (lf 12214255651) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288653839) (lf 1098994318561935396) (lf 3288653839) (lf 3288653839)) (node (lf 59928820162629) (lf 127554489745446) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 12282159239) (lf 94568200896536) (lf 12282159239) (lf 12282159239)) (node (lf 64324987412501) (lf 96766150443016) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 8560054952304818077732) (lf 44535388905489) (lf 44535388905489)) (lf 1941693))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 13745036271621) (lf 13745036271621)) (node (lf 3691323431) (lf 7379517383576880857140) (lf 3691323431) (lf 3691323431)) (node (lf 855786745484361882) (lf 7231970430594467725324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 8560172052492199690288) (lf 1007643) (lf 1007643))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 950340894765252622) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 6567788569145960087572) (lf 1646665) (lf 1646665)) (lf 16443547813)) (node (node (lf 936845489248239752) (lf 13691805772) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11142328850567661961254) (lf 1044951123838697520) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 130306155323589) (lf 104465416306736) (lf 130306155323589) (lf 130306155323589)) (lf 7449976913)) (node (node (lf 1946378259) (lf 113259898847256) (lf 1946378259) (lf 1946378259)) (node (lf 134702322573461) (lf 7010528434717234380808) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 7010609514903689986084) (lf 1728595) (lf 1728595)) (lf 3293443)))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 12214255644) (lf 1302559) (lf 1302559)) (node (lf 100617327796375) (lf 9002677717688710758412) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 7010609516003201613862) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766631) (lf 116560715481146) (lf 7046766631) (lf 7046766631)) (node (lf 12819325087) (lf 91268994875406) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 9003056040948131495986) (lf 778319) (lf 778319))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 103915728511147) (lf 1044951121959649300) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595131529) (lf 9002857866071852417044) (lf 128106595131529) (lf 128106595131529)) (lf 7047028777)) (node (node (lf 99516071190675) (lf 94567664025616) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439284441139) (lf 1071972722542493758) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 134153036005436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 113260301500446) (lf 319523) (lf 319523)) (node (lf 335897) (lf 6936714439023520940044) (lf 335897) (lf 335897)) (node (lf 1777815) (lf 8781496949281563050026) (lf 1777815) (lf 1777815))) (node (node (lf 11476770955) (lf 3424597) (lf 11476770955) (lf 11476770955)) (node (lf 128104984289447) (lf 950337595827666952) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115941660810297348) (lf 7674638246268285353998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 9003056046445689634876) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 15973638254) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 107763145932836) (lf 5302214667) (lf 5302214667)) (lf 16040943819)) (node (node (lf 3691175955) (lf 837753097467166744) (lf 3691175955) (lf 3691175955)) (node (lf 8929043885775664726162) (lf 5239505895649074839560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 134155988795496) (lf 44535523156041) (lf 44535523156041)) (lf 2023655))) (node (node (node (lf 4764852231) (lf 3375405) (lf 4764852231) (lf 4764852231)) (node (lf 95119098552453) (lf 7822338313941447966760) (lf 95119098552453) (lf 95119098552453)) (node (lf 105016045559963) (lf 8707628891700623392780) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973286937) (lf 9002812845468741419056) (lf 5973286937) (lf 5973286937))) (node (node (lf 24740957888517) (lf 3162467) (lf 24740957888517) (lf 24740957888517)) (node (lf 102815948431499) (lf 950340894631034892) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302198343) (lf 114359142055956) (lf 5302198343) (lf 5302198343)) (lf 7852564549)) (node (node (lf 97316511015049) (lf 107214598307894) (lf 97316511015049) (lf 97316511015049)) (node (lf 7449485327) (lf 950363986120392742) (lf 7449485327) (lf 7449485327)) (node (lf 100344827939109294114947140) (lf 96768432144426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906480301)) (node (node (lf 1677893641) (lf 7379508360984463310872) (lf 1677893641) (lf 1677893641)) (node (lf 3557072917) (lf 114358336749576) (lf 3557072917) (lf 3557072917)) (node (lf 6510223433) (lf 6936768495413189017636) (lf 6510223433) (lf 6510223433)) (lf 134156258083004))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774343) (lf 113261777895476) (lf 127004935774343) (lf 127004935774343)) (node (lf 33539064438813) (lf 8781496932788888633356) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810587) (lf 8707800048277673082928) (lf 1810587) (lf 1810587))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59927477723179) (lf 950356287928270862) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 8707628896098669903892) (lf 44535120437257) (lf 44535120437257)) (lf 7047274535)) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567259275278) (lf 950362887414054962) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 130306155323533) (lf 129754184122416) (lf 130306155323533) (lf 130306155323533)) (lf 7449747505)) (node (node (lf 3959644179) (lf 7822338305145354944536) (lf 3959644179) (lf 3959644179)) (node (lf 134702322458773) (lf 7231970428395444469768) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 8781496945983028166692) (lf 1728707) (lf 1728707)) (lf 3547567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 837761893560287260) (lf 12550627467) (lf 12550627467)) (node (lf 9002857884217955877012) (lf 6051171644292049518604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 8781587017975575740452) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 79791760605869320014209030) (lf 3178813) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 7527109351664846848054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685107381) (lf 8781505939988143390732) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8781713125362212110384) (lf 1810525) (lf 1810525))) (node (node (lf 1140973579) (lf 3309941) (lf 1140973579) (lf 1140973579)) (node (lf 33538393350157) (lf 1071972719321268238) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485861384) (lf 8560081965106489327636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257831)) (node (node (lf 12013756563) (lf 786467) (lf 12013756563) (lf 12013756563)) (node (lf 401449) (lf 1071972721737187378) (lf 401449) (lf 401449)) (node (lf 8707854109071898132676) (lf 114361155321906) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657385143260479568))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 13825064988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107989974220161174) (lf 97865930522636) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974937) (lf 7231916403891613597738) (lf 974937) (lf 974937))) (node (node (lf 110512261243017) (lf 3162443) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751766537) (lf 116561655005256) (lf 2751766537) (lf 2751766537)) (node (lf 1614019) (lf 107761669537806) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 8707718990081450033212) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113809185431687) (lf 10200834072) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739125925) (lf 14161330214) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 8707908119275567382548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542568)) (node (node (lf 117110136316053) (lf 112159850332176) (lf 117110136316053) (lf 117110136316053)) (node (lf 92487031319405306755432466) (lf 1071972722945146948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967695) (lf 134153170223166) (lf 131405666967695) (lf 131405666967695)) (lf 16443662549))) (node (node (node (lf 11074117765) (lf 3195173) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 6863008542915004121128) (lf 1400995) (lf 1400995)) (node (lf 67624193466427) (lf 8781388846397831544844) (lf 67624193466427) (lf 67624193466427)) (node (lf 1630359) (lf 7674728333653995716650) (lf 1630359) (lf 1630359))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 128104984289417) (lf 950356287525617672) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377215173) (lf 8560145012202737745934) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 8707908142365311565886) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398543) (lf 11544059948) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707709974640019669132) (lf 950357388916310052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772278987) (lf 134151425392676) (lf 15772278987) (lf 15772278987)) (lf 7315742797)) (node (node (lf 10671562903) (lf 86871619387416) (lf 10671562903) (lf 10671562903)) (node (lf 3557187621) (lf 7674476113383164837896) (lf 3557187621) (lf 3557187621)) (node (lf 5436465225) (lf 8560036937906308562980) (lf 5436465225) (lf 5436465225)) (lf 1693418338862825560))) (node (node (node (lf 10134610055) (lf 3408175) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 109962706092076) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911276699) (lf 7674638245168773726220) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311240331416) (lf 8707709976285125509168) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 81000834017453136196747268) (lf 3342691) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 950357387305697292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 6493992585651732906004) (lf 13893181639) (lf 13893181639)) (lf 16443580645)) (node (node (lf 114910844559501) (lf 107214866743354) (lf 114910844559501) (lf 114910844559501)) (node (lf 7449600043) (lf 1071972720931880998) (lf 7449600043) (lf 7449600043)) (node (lf 114912724082885) (lf 114360618450986) (lf 114912724082885) (lf 114912724082885)) (lf 7449927759)) (node (node (lf 972861642219094152) (lf 7527091320773662916632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64325524299797) (lf 6125057697579801018376) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858316945) (lf 8781442902787499622436) (lf 114912858316945) (lf 114912858316945)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 51131384569869) (lf 954855485616750620) (lf 51131384569869) (lf 51131384569869)) (node (lf 3691405351) (lf 7674485122781442850828) (lf 3691405351) (lf 3691405351)) (node (lf 102762974726248130400632852) (lf 9003074047650059616292) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110510650499207) (lf 3350935) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782949) (lf 113261912113206) (lf 2751782949) (lf 2751782949)) (node (lf 1564735) (lf 8707800028486463782924) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8781496953679609561138) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 59927477723173) (lf 950350790772703252) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035271) (lf 7231925398996240449556) (lf 128107132035271) (lf 128107132035271)) (lf 15503777959)) (node (node (lf 29139004497941) (lf 684626310076760080) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288670225) (lf 950373883201585212) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 134152364916786) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1990771))) (node (node (node (lf 4630585349) (lf 3522841) (lf 4630585349) (lf 4630585349)) (node (lf 105014031999119) (lf 92369580261406) (lf 105014031999119) (lf 105014031999119)) (node (lf 3691421721) (lf 127552744914956) (lf 3691421721) (lf 3691421721)) (node (lf 974919) (lf 6936777505910978658346) (lf 974919) (lf 974919))) (node (node (lf 7379454317793767399558) (lf 3359055) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7046832169) (lf 13690994764) (lf 7046832169) (lf 7046832169)) (node (lf 46734412161093) (lf 6936714440123032567822) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 8707746011679214305340) (lf 942147) (lf 942147))) (node (node (lf 711647915559436422) (lf 107212585041944) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915728511141) (lf 14161510460) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769480) (lf 9003074038853966594068) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1925227)) (node (node (lf 954862087250813074) (lf 7527172381168909221904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816485367955) (lf 1071972723750453328) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532684431) (lf 134153572876356) (lf 131405532684431) (lf 131405532684431)) (lf 16443416757))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 102265856147496) (lf 55528357404677) (lf 55528357404677)) (node (lf 67624059232299) (lf 6494019602851450667020) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385289) (lf 8707908131370195288106) (lf 5973385289) (lf 5973385289))) (node (node (lf 15944059559947) (lf 3375457) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044928033423917192) (lf 950367282642059272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125907840311429) (lf 90169885884436) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 8707800059272789360708) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398537) (lf 12080930868) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288686607) (lf 1044951123033391140) (lf 3288686607) (lf 3288686607)) (node (lf 1679437) (lf 104464745218086) (lf 1679437) (lf 1679437)) (lf 13429720636300764741676)) (node (node (lf 12282159251) (lf 7379454317788934766616) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834773) (lf 90169080578056) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465169) (lf 6936741473815424745508) (lf 5436465169) (lf 5436465169)) (lf 2007261))) (node (node (node (lf 13356032135) (lf 3162419) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 11543511084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295844221082) (lf 8707664920497642422284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1007699) (lf 8560145030894435418160) (lf 1007699) (lf 1007699))) (node (node (lf 112711552835723) (lf 3260781) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350187) (lf 1062965519932293132) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 8560027921910960783380) (lf 13893165191) (lf 13893165191)) (lf 15906676933)) (node (node (lf 7674638247921714299016) (lf 13423370312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7449403407) (lf 950362887279837232) (lf 7449403407) (lf 7449403407)) (node (lf 112713566560397) (lf 134151828045866) (lf 112713566560397) (lf 112713566560397)) (lf 16040911055)) (node (node (lf 118757524668552) (lf 7822257240352062128152) (lf 118757524668552) (lf 118757524668552)) (node (lf 134702859460787) (lf 6494001586253917896712) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912791199888) (lf 8707664933691781955620) (lf 114912791199888) (lf 114912791199888)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1335431) (lf 1335431)) (node (lf 10478164998020038606860) (lf 918828887084204060) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015642841255) (lf 6567707499954620760076) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206549) (lf 8560081975002093977638) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309023) (lf 81373390077966) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 9002947954557074407474) (lf 1810645) (lf 1810645))) (node (node (lf 2080497671) (lf 3187075) (lf 2080497671) (lf 2080497671)) (node (lf 90673421238059478307651596) (lf 950363984912433172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 7674692292762348781588) (lf 114912455598217) (lf 114912455598217)) (lf 860261)) (node (node (lf 46732801187861) (lf 9663905808) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879645328) (lf 1098994320172548156) (lf 11879645328) (lf 11879645328)) (node (lf 100949364644900102929465414) (lf 127555966140476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515))) (node (node (node (lf 2483200005) (lf 3473693) (lf 2483200005) (lf 2483200005)) (node (lf 104464276177038) (lf 102265185058846) (lf 104464276177038) (lf 104464276177038)) (node (lf 450585) (lf 6272631652368769122316) (lf 450585) (lf 450585)) (node (lf 1777875) (lf 7674692304856976687146) (lf 1777875) (lf 1777875))) (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 918844281589432392) (lf 92919941079177) (lf 92919941079177)) (node (lf 55531042086981) (lf 7674611224670521081870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 8781587031169715273788) (lf 1990885) (lf 1990885))) (node (node (lf 927828394321764486) (lf 1597468) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304007577741) (lf 14161674320) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181279307) (lf 97867541135396) (lf 7181279307) (lf 7181279307)) (lf 16040960235)) (node (node (lf 2080579607) (lf 756688302966538264) (lf 2080579607) (lf 2080579607)) (node (lf 133602945163411) (lf 1099005866588143720) (lf 133602945163411) (lf 133602945163411)) (node (lf 1071971074416623758) (lf 134154378182736) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 974903))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 116559507521576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94905178124558541550600218) (lf 7231889365801174908940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794713) (lf 8560090987698906873904) (lf 794713) (lf 794713))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959791659) (lf 1071972718918615048) (lf 3959791659) (lf 3959791659)) (node (lf 8412670170696942895236) (lf 97866467393556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 8781713142954398154832) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 12215148598) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449485351) (lf 950356289538883622) (lf 7449485351) (lf 7449485351)) (node (lf 44535388872717) (lf 129753513033766) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941)) (node (node (lf 6715326495144419672198) (lf 7527046284777389129752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074917) (lf 103363220307976) (lf 4094074917) (lf 4094074917)) (node (lf 6510223437) (lf 8707628904894762926116) (lf 6510223437) (lf 6510223437)) (lf 1810621))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 102266661453876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 7674692288364302270476) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 8707746005082144538672) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112711552835717) (lf 3375473) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 14161133582) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 6494019607249497178132) (lf 44535120453701) (lf 44535120453701)) (lf 15369543845)) (node (node (lf 1204243) (lf 13825064995) (lf 1204243) (lf 1204243)) (node (lf 11142328842870677880846) (lf 1062965522348212272) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 114912724033677) (lf 107763951239216) (lf 114912724033677) (lf 114912724033677)) (lf 7449976881)) (node (node (lf 1946378251) (lf 116558433779736) (lf 1946378251) (lf 1946378251)) (node (lf 103915996881045) (lf 7674611221371986198536) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 7674692301558441803812) (lf 696403) (lf 696403)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 10551960965571011592206) (lf 954863182198259740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015642742935) (lf 90169349013516) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 7231970444888118886438) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241161) (lf 12483035194) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292319) (lf 93468018163726) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 8781713126461723738162) (lf 778271) (lf 778271))) (node (node (lf 81605370651179753903570950) (lf 9663963152) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390292621) (lf 1062965520469164052) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668971721) (lf 9002893894868871446548) (lf 128107668971721) (lf 128107668971721)) (lf 7047028777)) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (node (lf 32439284424723) (lf 1098994320306765886) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405666967755) (lf 107764890763326) (lf 131405666967755) (lf 131405666967755)) (lf 7852679253))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 116558836432926) (lf 352291) (lf 352291)) (node (lf 1405152774043533336) (lf 7010501415318493364236) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1728711) (lf 9002857878166480322602) (lf 1728711) (lf 1728711))) (node (node (lf 13624254603) (lf 3473749) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 950340894362599432) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115943859833552900) (lf 7010609502809062080526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 8781713131959281877052) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 6936768500368374268044) (lf 16376291444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291179273090748661770) (lf 114360215797796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943787)) (node (node (lf 2080563207) (lf 10200776728) (lf 2080563207) (lf 2080563207)) (node (lf 8929061900174174208146) (lf 76974940848136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412365) (lf 130857722298476) (lf 53331750412365) (lf 53331750412365)) (lf 2023607))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9597689991) (lf 9597689991)) (node (lf 125905692598437) (lf 98967589650476) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399648939) (lf 8781415867995595816972) (lf 103916399648939) (lf 103916399648939)) (node (lf 729113) (lf 7010609521500759752752) (lf 729113) (lf 729113))) (node (node (lf 42333143932933) (lf 3195235) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 14161117196) (lf 129205167038635) (lf 129205167038635)) (node (lf 6912811079) (lf 127553281785876) (lf 6912811079) (lf 6912811079)) (lf 7852564517)) (node (node (lf 114908697059465) (lf 12482723875) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228210727) (lf 950367284655325222) (lf 4228210727) (lf 4228210727)) (node (lf 100344237589254090412032012) (lf 97867943788586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1067481769849749676)) (node (node (lf 10330573011789929414664) (lf 7822230218754297856024) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852171301) (lf 127552476479496) (lf 7852171301) (lf 7852171301)) (node (lf 53331750363153) (lf 7231916400593078714404) (lf 53331750363153) (lf 53331750363153)) (lf 2023663))) (node (node (node (lf 79790579942186610048679940) (lf 3211577) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 116560312827956) (lf 127005875298439) (lf 127005875298439)) (node (lf 33538661785629) (lf 9002857861673805905932) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728715) (lf 8781587024572645507120) (lf 1728715) (lf 1728715))) (node (node (lf 918828891648401546) (lf 3482023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964941) (lf 950357387439915022) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 9002776801278559600660) (lf 57729259970569) (lf 57729259970569)) (lf 7449927719)) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 950367285460631602) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 130853695766576) (lf 130306960629957) (lf 130306960629957)) (lf 7315726417)) (node (node (lf 10671579283) (lf 918817893310365720) (lf 10671579283) (lf 10671579283)) (node (lf 846776247694688404) (lf 7674692286165279014920) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990867) (lf 9002857874867945439268) (lf 1990867) (lf 1990867)) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p39139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x674813486d912221b2434c8ff10d1414e21e89d4a0a31a643ee504f83220852826c1a903420092825c1d32093080c11c50478e321412822c1f908f6063c10a50438d2e1f72820c0d9042540fe2a08684a07b1a0c2c7503b833e009281cc7450fb910960cb86910f4622f2211c4230c921092471c8e30f8d40de0e590358cc607a2819c5410be540c61d4849b1f793f5e33e8fd69fa7126c7e9502f8f7e1f92816c0a31e2540ae24f8232a0533c3c4865027812e022c01248859236221243cc91d10f1230e48e88c30c6940963dc87bd0d99187e331861e916723fc459501f83e61a7c80f502383e6408634f8657203f1a3435288cf123a20ec772c4971dc9407632b868d0d49406e24e8eeca033069c30f50178752100a350c6550bba1a8280ac1291df5404e770802491c718bc282488191021ac447a88e2a0231bac135500f8caa177c3514fcb8d1a3f2a806c19d0049402e7e581b711b60884421c891108540266ce83df1a7121ee488887a905b24444164fd98d3607ec35188cf123a06dc24a8fd89fb73f6c41d50078b4e1dc2802c0450356006c080479b8bfe1e6a801c3691cd1400624e87e49fff04a42d94ffb8bf63fea7fec4db0c953fee34a861e9ff317ec30f4ff78982186a7fac5e70a8216227f9cd7f1aba0d8c6a54ff18a66163a7f7c5fb0c353fb646c88d69fd706041dc4fbb83e606dc7dd822081630744275864a815f02bc00480b09fd31a7c08582249fcf1f947f2c7610f153f8e0fd8fe18d3e12541104fdf832222f62fb88bc9fbb0ea42374fdb923a233a7ecc83b04413f5e0e982329fab080409082309fa70ea42134fd1827a084a7e7c2031dda11bc0e681d307793f3624c81d31dd93f2e32c86a49f93139c29748bb91a23b9a450c8bb123622827e3c5f70c9a183c7e2cf111dcd20ae45d891b105522f630788bd122220d410a4fc3839607a27e0cf03042920ce48d88329f7f235c46c89149f7b072c3df84269f7708547dcc83b123a20c27dbc1c71dd93ed6103854b0d093ece100823284ab00ec12a4fb18d2a130430e470f817a3cba386c70f0e1a192a7d7c6c50d92061c1df4fad808a04027d5c6e50e4d3ea637387269f4f091c05e832905cd3da60ac80f89ecb1c1c7b44103818e1a1207fc0ff0016040a424cf6510911646385873f0b220a227d2c73b05c53e8e3728707057a1c9a7cdc6e91f353e8612484170e0e0af41414f9d84923e727cfc707057a3cc2445c8f511153e760c083f51e753e6e28c87249f33030c1724f978946156c25f4f958d0a3b842b781009137233444d4f938dca214a7c8c88909053e3e42888449f1b04047c5c5710b0a1a127c4c4e90a5d3e1e0c08f85808a06aa7c1c56f0d093e06399874e9eff1c0c3664f7d863e0b9a7bdc4eb00493de605a80e69eef1afc35b87269eeb128c30484bc9ee708347b8c0b3027e038a7b7c6610c953db6026861903613c660268f189ed7081c10280249ed301a4144480b9232202a3f3c7e7000d3d9e11e840f07451fae3f580069ecb242444444d9894e160c26c4f6389461b7430484be9ec3090c02583f704e13d7e330861e90df15fc2b68684833705e43c884a30dba18243f484bf01c2066a417c91710dd1ff63fe882e83371e940cd89078fee241a035c06b0c953d7625384d8920b01bc32547f391ea24123f4c1790f22090444988990fd21fcc4378827074a10dc0cc4f5b8486011c19c82689e6301a414248f384863cc23fcc7f911e5214648b88509eb3090c02786f704dd3d5e36b855b0e9d214e38087268fdf1fbc4294f5590b6239e35887f911cd3d4e254806b0b5e1c242794f518e721a1213fc6cd004a09fc36680250f823d3e0ea842a9e9b006c16e83be9e97090c37a879704e200341de4f3f856a090c7a4826d0d661ad479f4f498012002c14286bd05c93d1e38387269e8b1cec1724f4382f20e82439c7f310e53d06253804f0dee1352414c4a7009e1bdc26b47f78fee20a242ac91710a93cfe142859180260b922c5c5910cf6162a408c8cd10213cf640688979212225a79dc797077d3ce6121804f0dee09b2476c8ed1e6f24244244f358db600dc12c4f338e8203241734f318dea1e5c1df800d04e12026404889301ce065c25f48e18fde23843584f2f8e7e0b92796c8171e57247441d4f298e023bca793c7010e493c963748724826f18d441f8911118904d609a8013026d3c8e3cb8d1987e61ec2677c435087a278a1f3cd1919de0f9c6fc4d1987ca0fa468c4f218dd61c9278fc0c90d092296061873b05d11cb647f88a48e571cb4359872a851b0a641468bec8a331464285864a9e3b1cfc3b84f1b9dea08e4298c201004914ae29886390a553c6625386190de6136278bc73d0d093c5633281ea9e2719940f64f1191a23c3e48d88ba9e1b08040654f0b8d221834784c2131e0f22f448888349e0b1a3410986a31e0720cc48d88d09e0314d42af4eff8a9216e245ac243048a0b3a3fdc7fb11693bf60d381ea9df7139c2a085e50b653be627385b69def1cfc17441ef8e821a120f2c1ef0c7a079277ac1cd03fe08e2779c6e70e493bc63a887570d993bbe3a987590d993bb610182329dd7029c2964ee98ef21dd475c4ee78d36193434486a49dcb07041104ee38d36178c32c86a89dc302ec05f86849dbf06041de4edd8476095276dc04501f5) (ReplayFast.packedGroup 6 0x3e962a085b29f2f1f9c43e4f7d8ad21a127a6c6e909a13d2613b880c8fd71fac4004f4391ae284a79ac4e70a4d3c2e01f80430c393c160ea8efd80ca192a48ec1230049246e0e7802492331a747f8419b8796066a404c4a31011245e33190b492231a44844490f8d3e3eea484c6911fbd1fa61e587e891ff17dc78548f58d363c12474c6591fb123963448fc691bf1a6c80742558dc2095246ec69b203923661238fa4919b091c7be45918db23e5a14bc2470b210a3614b828c919700747a6424184823d0a464c2471e91231e11d8f34918b198c77e42238d3e088a354c69b0d510e9612083a4874709041d143a784820e9a1d0c24107410b6e11f82da8977128c25d44bd894612f225fc4a3097d094e11d825284b308ec12c45998d3a1662307c5f70c1d182e2fb860a8d4f1a6c35342278d3e089a10fc69f043d089634f82248b3b1a742ce45978d3a165a2cdc69d0b35095e11d825684a308ec128481d91b2207213bc90904ed200e48488029047246441147eb92321faa44ac9191129211e48c8846915723fc455486191fe218240dc8ff103518d6488863482f724440bd48a99222243a371c91b0dc51fc648d87f0913b246c454485f9236217a410c91d10411fb648e87ec910724744414865923a2192447c88f113920164668804904f23d441346b1922e1ac229fc9170a7d1f9e48b87e68dc723a437146b191ba1ac2453c8e50d61208e46f86b08cef232c33b4821918e19da3f8c8c90ced18d646286348a7f229c29f417b904605ea3f6c82102f5001e3f8800684ef1fb4003423d847a09da350c69b0d41435e0e082218d3e088286ac6590d471a6c35150d388ca0b8c36282e121a3006c1df4ff78cc21a547fb50cf838e08ca263c697098d3fae1248fea9ec700e47b14f65848a3d927ccc2471f313cc61228f308e1f091c38748a5848e2292791c6f51e453cee1248f3a91e70fcc4794f4b87e63d2a866c70b1e393bde1238ef684e3090c138426f848609ba268c4a709a1135e25384d6831318040c4426b848609aa136c24304d909a61218268850f09141434289848a0a22170c24705c10a161228284850709141414281848a0a02311c5fb0c4518762fd861c8c4317ec310454d89561532269c4a709a5135625384d489e712a427942e9848e0ba2171c24705c50b9e12382e685cb091c17243bf84920efa1e0c24907810ef612483bc877309241dc43bb84920eea76fc2491dbd412e24c904aa1971ee43cd4f9f848a3e7a799c2471e653cfe18d8f3ea19307140f350c789d2192a862c4e70bd214ba84dc5cb21364202861c5350ab943062a0858ca17f3f5401250bd807a02a27ebc49f1fad42ee2f58528898f17ec3d584c6a173139c32550b7910a20f285ac1e903da067c81350b38a6603342c650b18c122dea846c38f0f15228e3c5908d114522b646c88aca15f1bac39448a19142140a7e5c69b1f9542b60908125004942ae29585290dce1c14393483b923a20ec77246a58d361a92854ca31214f07cc77250a587520ffa851c1a7206d41c634f81b7044141be2ee878aa0a739946ee901184864042448c911114520e6448883890e324244384fe7a0e2267270cc0d91859235e521905314de290c38d843514c6072c3df88d7133a0e642f1838f1af235ec595872b0a1e199432548d79c3228c43468a430cae1a7c35288d711b21c6c4808fe714d6172c3b590749fe31e1c2cb87451fe13f9e521843514c61efc0e58fe70cca028c27385e90a5e192c29486e90cfe1c9c3b785b09fcf41bc53281f91c3228c43468a430cae1a7c35288d711b21c6c21a8a630f7e234c48888a31202233c48e883b14ce1cac2ee8fe71b6210e42f38a5f14d212bc80c8a6c9fcf1c6c34f85030a0e18c4110848f055a3f9a70cca6f14861a6c34686570e3638644ce85e3071e1a9446b88d9120210d43c58a6321431d8484fc49f205d386652181c7128e252c70c81ff0402409c84f8f1314cd3ffe27385e91ffd427e38d869b0d42177446b88d9120210d4531849f0f7e1f9484ec76120e938664a38a43046608c424f87e3024a04a45318393050229ac1c3876b04ea386284dc12914d540663319018a13303342b1509781e60092306c5f70c19425606c8216a1271d8477c509189ba1412847c8af102d41063499040a11b244447d48bd8d2222f2845c7cd0b1542260cb88bca10f12bc2815085809606b2841c6990d2e29a42578a6ca103175c2ee85cb14d2299c77d8a6aa0ff19f43ee506d880241b420147f5800e23343fa500b8d1a07cc34f900aa0331ebc80c507d88da081c797c2471e5d41ee37286cc8c3f17ec34b861ea0f3081c2a28684a0ef062c10a5075870e1e2a839c5f70316183a838ca6901fe03642ec8c2ca0df290c21e89d5087210d452f903114c541b6025826ca0d71ecc3db864b20d3072c5314ee58d3e3b92833c64703cd207e448881e915f24744575065890e3f72831c03d01f13d161238f44a0c319d43358214a0bf1734346869b0a6a416c40b881b123a23fc45788d50b321894351505d8bee19440cb87a30d22183a7fbc5fb1fed416e06c85c302a13ec62fd8fb08b931c7c32d807b09ba172428248fd809203e230dc8ff11f9131e263861a9ebf17ec34b87af1ebd416624e8fb6a0af07c410a50198bf61a5c80c5055838e08c40f681e90242)) (q (ReplayFast.packedGroup 6 0xdfc833c7450f19044e32686890d422344787860d095e29a484184ad027620cc0f982130226419a7a1c05903ca02847a151619fb61a8a8afc0a103c945760c5915b80e607928acc0a103d9419e53580cd1fe925261da879a928b18e483341138e3207cc2ee864d0d121a8c4698891119e22bc02c81d91292251426e85030a0a441c25a8055022601fc3ff88010fce202c0c680e511e93f9608281431fca16e28abc5410b7145560da821ea2a7042c883c4dd220d454637b8f5ca29f36c46a982931a7d451632481eca27722cc46a512b838e07b2893c6310b3143be2df900ea15301643328a6f14da1a243268a1311ae029c35288cf1e5607b40e581c72152298a86dc76b0f0d41ae323906b21b543b624981fb21ad436e29687130f8d40763ee874507121e327f3c673043d3f7e27385ee93ab1cdc3af40599fce29b44ea8a6f0cb201644ce8a130bc63f7c46988a9112220b434b90db14de3f9c536869713aa284c02c899d0bc63f7c46888330d1a19644a3866121de43b453480d9203a23d410d84ad03e607e423b8fef146229943d387af093a3f3a876c9d51fce29b47fb843b21d9407606c91389fcf284c4ea819114de1a3432c8059133a178c7ef88d111a623544198f0f11522244416861b0c1e18343ce84ad1fce19f40f8868311ea085406680d908ee29a43ee85890e8a407402c899d0bca29ac3b583890f113f9e4ea8a1300b2267453785e31fbe234c416889111523f9c80eca6700f244aa7f3c9d5142601644ce8a6f0bc63f7c21b8a63119e3cac7f3863d205628c40db81f322893f9e4ea8a1300b2267453785e31fbe234c41681910cb23f9c0ef8437036a06dc531902b14613f9e53789d50cb2284c0c8868d00b226742f18fdf11a23c3c30684ad11aa186c46788af00e6453c518901d1fce17bc893843714c5407634c901d0a5a14a489d85e514d5453e7ef88cf1e5619640db81f3043e04f447a50db94ce01e486d514d80921352415c82b0c1d452e4458006a293074c3df849f084d451e32e879d0c4612b43e28506a28b042c10f5143802a06aa8a0c8b3108144fe2be80fca27b1e748395127a24e127c3df85a70fc944ee02c899d0e261dac1c4878a91fb161c05c88fca2731a4c419889d042619cc2af5137808a03e289ac5430d9944ce77891318a86161a1d6c7bb075a1e6a897c01b0355211e0e78846a25b030c79750db8e32141c28284ad0c6218bc0ef87c70316436a895c6590e32141c28286310c5e077c30487c6a2531d143c4512783a6127c11c51259e2e16b42a6512389ce16ca666c10f1999407626d863f09ce1a145358533203944862a28588a23f010c269511d8e32238a88dc38902a544662a186849237075448d508b9fee13048455117836e07cc10f509b9e56233c35250819e22182a02cc9d514de196402c90812136041451881b71426445634686a503e6233c795821ea223183487bcf0f11a21a92879c4af0c1a157445588bea1d71a243d190fea1cb183478788d10d45228634784af11421832871c5970f0e06e63fd890080b3275453786592112233c46988af105a43dc0dc81df00e601620dcc1b50c6206e40db8a631462127c3df8237020a04a453591110fc9016687b89d514de016484488d50c36234c416889111a23c3c41988cf1e56196434d8f430516077c21b843b14c6297c509868d222a28c47e68a6503f223d410a847721d629b434b87af21ca438c53390f519c61f14879511583e623d4110821f019a123c082816b0f7e0dfc3f28761023a1e2c53587190bd2299a87bca6f13aa284c0c78a5f2112234c44881dd21ed444e0e68024a2231d842ce510f8ed62462873c7191b610166873805914da275453786591e86337421b843b14c6297c5098fdf119e234c795882d21c628c40db910f220b01cc0ef50e38352251c4a590e2a1cf016453689d514de19647a1818b03ba2f740528a670876297c5098fdf11a6224438c8507095a420c3d78622908f0eac0c444f98de6135202cc9d5220a29bc34486591e861a8c46888d31e1e2244416805903be18c4873405994de275432c9105128a3d0c09d85f70d121a8c46788d11e1e183430787c30f8a36c450984ad1e5610dc531869b051601cc0ed802f1186443c26d805909f228c4533808303a614a4400863b108e127c12a842b057234fa887c1f311ea087c886c0cd020a05b2885c5410b61442626e859ca20f1dac2ce510593aa064450951038a6a1662880c6730b3143fe3518f110c1d43f60e68188a1f71c2c14450f99e2e1dc287bc65f0316064453686970f5e43bc3118661095a437453350f58c463d0420450f3928e252c2f38a6b09ba140c25686230352438a872c7af21c943ae0fc85f70c1a183c3e1863500b213e453385e90bd643ac5358a690fda14d4878c44d104143be0c5818f1ff243b63d78a5ea1d700a409d8949128a13d42f5808314d21ffc06987e6a1d31fd445350e78c1e1f142828a67014a2f72872c697128e252c3308fef1ff21324871c1d3093e1efc7a78f1b02424132870c6611ff120ae41581de9e9f09e47a750df817a040286ad0d50f8d437638c8506a1b71e7431150d9809e1bdc13850d58c5e140a85ac8d30d51422632f86a8a03b1dac2cb500f8a6a165a7f8c3f1057210a27efc68d21a93f667f78fc7809a13527ddcf4901c9) (q (ReplayFast.packedGroup 6 0x11442218e38a4bf3a942248e42a4bb207c46d48bb8c9a22ea488c47b1221496e06c8154a4b31bd4135525798460bd460f52558622373a929d161043d22f632888bca4a33c0c10b524f9bb6383c1798de8a49b1cfc17151ab81220092822c2f919c137ce14f8dc49bdf46ac8224c51858209a261dcc5118760be417b8c6e987737bc17f8c3a98a338c46e6831118a1345600d81b099d334546f983e119d134561ef83dd1a2910963288424a4971bc41355249808a06c24cec69301c2086210dc70b13390846108866d0435491e2f185d7132549162cd86690d45490e1c08d5ca4831a2c351523f8d16175c351523d825a04ac012523b809202e407d5239817a03ea91bc24504860b3291ac04b0c4548ce025804f0c3948c635f8724a45f1ad43b8522d85121ef438587e4a457186c3c45229840e0b92912cfef244a3fe2913cff91fde0604912c04d0355488e33e8470a443139c2d3852ea43f1c34144521d8be23ec42f7521b9dea486c11c8f1b0d0613bc2d9521b8c8e07442d992198a9200927d8c6611f61485e1aa8d58a42b1af43925213808a012430e50ada3fe42b4298d1ff046e08d40e88530a42302640468024a39f011c8e7520f817204ca906c6590d49482e0f9883b1dcd48261018234a40f18f4323852ca337466c86b520589de480e09385b2a4031b143d851eba40247ac1e883cf1a71480666b8d8307c634da8ffc1ff039a08ca532c68914c947f68b984baa1fb07fc87e51fb83fe1a128fcc5a70bdd47de01e80faa3eb16fc8f9c5350b3547c608591ef87120542889c1d1222547b612e80248df71bec87451a7a34e089a8f5ccd9079a333a8f4cf371019229619f88a50691478e8f191eb23d238941868c4ea3d70bb4181830118a547a617a82f718c5478e8f18ddd18720bec6e551e3a3c630dc1838dcea3cf0bb418283011c75479617a82f91ccd478e17882ef187947860be81d6a3bf1afc3d851dd9cd631b417d8e2ca3b7012c8ecc6f504e1475e0268f5c8a3f1a3c307450f8a3e143c32551d58e0a1c0c32551d38d12183a8e8c8490909473e378833d04e14736257860ca397002c17251c9865a3d128e3c2df0d9947166028bc9029232828e1c5e30d4d470632b8a5ea37f1a340f99163060e084a8dec68d11ba3c0c8b151bb814e46e60e58f129fd307047f44f119e22417245dcfdb233906ce41988ba835f06cc00681aea36f176406c88f4a36b0e6c86551b3a27616727e8c707051120ae0db81f30ca60644348882b0c1e22e44608f2b10723f4410f51b1808e03e28d7c0c3004946b6389837f0f1920ee41d88cea3573c0c7e551a983e63b9479588cf1f95469e8a0859ca34b1e5c3d851a3817a0b9285ec063217946862558684a21322bc884519f823a087a8cec6890d45466e7ed8ee6a3330e240858152a32f15042c751958c9208e28c9c7010dce1b327f4c4971fd14646249918f83f6233c79590d6a31b1d0406482e4a31707ec8c4c4950445461e16a876106ed46161019064a10b0ea48328403080205fc84251838de246060238270a2ff1c8439186cca2fb1bb48bdc7370d9945e6453889b09753f9e0868fe70b3545de0fd849520e145d612c9173911e213a8b6c76f0eda1b32893c6ef09a941ae0f98220a0d3182c814d0290f8d29be44886350a0a06d48b54a69a24e087a533c5450b1d298e8b18a5f9e061a92509c1c90155235e05c80f882271914297405994de0164089906914261a3446b901914be198c32b86a511a622a44488a690f3a18648358a670bba1c643e384310c5e298c28281cb22d701cc0f6506b80b2198c2fd80a720d63c4a534c0590226284c537868d0cae1a9446988912032297c34b86631fde12b48b68a690bae45cc8b58a66a2e7044c02c901914be284c46b80a71e26072c2188a62a2e317a48b7c4e70b6145b602c81130cc61a5c7f784ad142629bc34686570d4a234c448901914be3fdc53385dd22d71c64283843100e6298c8b4c1cb03d942d67ea8916a0d3016408986970cc629bc30e8ff9095a1e7432b906914ce177438c9165216941a608980592032297c21c8a43014e016421890691e29459e3388562a2cb22a444890d4a2c707cc10a51538a6a208287bc63b0c92079a854c04909a5420e32481e8a0af1a0c2c6501d8de6135a7a1c4dd201d29b6344864d0ba212bc8724a6b824e0092532d0f70c1d28c626b86ef0b19267603482888a7314e429b90e89297121c3ee494789361f9203dc07b0e3e238a089ca6f14da193434490a914ce1c64089899d128e062c2ee8a130d422344787860d095a420c2578a69129628c4307879d11aa186c419805920b229940fc821508ee40724a5c6a111aa186c469889111a220cc46788af0bba07cc8a9821314d603342a0858f0e8a1e340a4813f0a0a18c488a494794de29b48548a670d121a8446988911152234441987190bba193402c81e500e6141c28284af210618bc26e8a690f8e29ac3ce86090f46150452f8a1311ae337c58582c508121a1423b9056822729bc53690a914ce1a2435088d50c36234478788330e3217743268059128e252c7a1818b21d618343078a1314be12b425790830f3a235c0ce81a314d20a2c05081131462071c7ea81ed004a18e40928231046e07c43419163019a086423b87dd0fc61d142dc87870ed629aa8b1c16b0b1e) (ReplayFast.packedGroup 6 0x18ec214934126fd4e7e27580950a594e7636282e8a7371bd419892eea73333840ee8be0a72f105c1e0536f85964dbc169441b8836106432553958dda1bbc3115393a682409a9c8c4eb0a5d4e3e2df9240a71b1bc4138538b817a03f2091c12314d54e2616e8470a70f1bd413753859e563fa29c1c4ef0b714e062738f6ea6ff09e4012537d8cae1a2c3d19080a6af09941a44e4fa6ae393a1c0c10b070205427efc52d1fbe14aa9bdc6ef23ad4de62739304a6ef139c49d50818ba212bc84086a2a6eb16d42dc84e70be54dce78f8470a6e33fe433090f4a6df018c14452018d6a48029b6c24307fd4dae3d1860ea6d30b5c22b520d8d1648329b3c6f50fb94d963a2879d0fb94d8e78581e6a6c31dac8b381b90f11459e3b591f2904719ac8b347478e921d1c41151ad859246b4167535f9bca3f74715535d96ee4d6e5d9877b17714d6612d82c8a6af1f14728535585ce1ad41385353895217f432553518e9a1e229a7c68b0d414d362fd86971dc14b8607580f100494326331819f21913eae7d586e525c14d2e1d78188a69318dc32181e6a49f493c9a4830505da39429a4ce8905f238b29a3cc6d0c1230520c4c1c503114d1631b864303d1420e31d9082a6870724038534184920914214532583964c940f64e619cc239ac3048d02a67f13ac038493b8a5e14a449cc6e91eb902262fb868f0fe1021e49c893b004900060438001011145660e59158a67b10241ff879707814cee0e4809303cd4ce605381e4a24717a489151cd8d1e473284ac693212943ae32b90ea9143193c4504e8f8e763a3a8f2c6e710a543fe34490fea2c707341184dff87c237fa7eec2ed23c91fb624d8fdc8bf31a348b1417b8bf205ea29fc5f90fd91296252853e88ab1bcc22a50bd857642f2786c5491e1948ae05e922a98a30104628518581860b82815c1d32055095624c9184847708ec12a4591806a164299bc7990d8a1afc3b887e4a1cb193434490e4a3b70ff48ed44c78cc2131a99ac3b121954c9e0cb9326a43316dc2da84ef24314cce35085dd2663235430d878ca6130ea413093089edf17ec7b745978b8a13742cb51258d0a03148924fd38f7e3f4a997c0650a1a13ca996c20325214cae1018230a23701e488d5329838e07b47ea9026a64f1a243268a62a643129c25486c10d72198499053258c7610a2991c6c10d721c9a990c5270a52029439353198bd64c6298fc0a7263d3b4e7688e7b0eee3b4a98bcce9078e33ca5f8c2c104d90a4e082807302d50a361499317051a371c1518bf0a63f129c25486650a5949b69038f12a4d749b4935531d849649541878e9288d311a4342531b8bfa12a4988c7bf26214c6625384a901461994294531785262fe46f182911c2d4c563449251233941b6161906ca6270b0c978490983f22422988c1cb0c954c3e23d81f9042922ee45d8220a61b074c2154e8f86421d7a6f8cdf1078e0f146fe4df19be20f5c747530b92ea12bc4c248cd817a2332984c42304f23dac237530784b61002982c1230a9216ca22ac61909ad114e22a867508a524263298908a607194430753018d4e3f6c11144d980921bbc26c52ff8492091c23951c9817a472297ec7430d9942f60b190bca5f7003c08052f98dea09b2930c04724c14bde35a826ca5eb0aec21552f3817a0b82978c6eb25df011c13652ed8e76116c17152eb83f641c2974c6eb058a4b9e020826ca5b70afc96d52e581064b8e402884ca5c31af43af52df841a182450c4f7380623dca962d2c504b14b7651f84af14714b6e3838063050d4b660bb882f07414b5e3858282a5ab204444652d3833a211a968c0c3067d4b3e0318284a59b018c14052cb80c64b263838284a58f015404150f189ea17b2225c44b21e14b168f480e2a5870aec03192c18e160a1295fc05704794af62be815b23f14aee09d8134a57304ec07d52b780c600923aac7550d994ad6034842aa56702e409852b181863bda957c1f30d1a084a956c6570d514676326919ca5571c2c7984dff87b20f746ff52a988b2105c1dd52a7880218641ff52a5805a3b72951c06f00d216ca950c73b06423e62803c7370e16401a94fc0331db94a767a084d500860b4a94dc5171e814a66041888f100d4a5e3b585cb0b354a563cb83bca527061420c83bc9e1b04ac78652918d321a12947c51d0dd2010c26b528d8c1e3c1c820528b82fe030401252898caa1aa2943c9f11fee27ca942c06924594a0e31286310d463f6c11052818cb61c648b2527f8cc6025c0d281e6a4fb318c6ee83111ccd49ee17182e9017a0d227b3c7911ecd49e602186e90a3a135293bc73b0de20c9c3af52759b7e35fc3c08dbaa4570c94023810097df195c5f786a89be7186c46a4befa45623525f4c6970d323d7214cc4f50e490a4e14982a505320ac45f3429397d20aac1498bee97d337cc5f45273801a03ea938cbdf1aaa0a446a0526f807e02b2936d26d1bee0bdc63b526d85f60bd4620526b9c6e31641868dd2a4d310240c083c0a4ab49a492a8c5305f230f292ac2ff24a949a663d8dfb05ee38ea749ce9305f60c346eb4e9398ba0bd46224e319d261114718526785fe3ad2932c15902ce16ca753c009002a06b2722cea724ca391417d8c84a4cb0bf41898c549d4f3a9c71a82ff18e5498e13187ad08014986378826ca1ff193487f525fa4be)))) (q (q (ReplayFast.packedGroup 6 0x1a646d887010e4a3bcc3758db7129634fc1ef8a1a9fc73f8c51051338d3217ac0528ff709821e9c2958721226645faa8ccff90c4619847a0520d944a24dc49989bf29fe28ac2eb9519241a10ec50d8487086e2874a8fc7bf2a3b3f4ca7581cf09360e44243908526123d3c3e692e10691546e9f68a26a41b175c90688d50c36234444e868b2a3610ec50d551b8d2e1ebc4a587452a161c4c38c8a23014a19848628fef144e12b4861550b886e1e1ca858a1caa33289434588e91441545e2dd85e7156652661c19498aa2b125454b55138a824812a88c68b0e9a51daa87c5dd0bae2a8a35dc6bb116954363778f5caa171d844a35509939a10d44f1550787164f22a82d503139a10e44ed5503887610f4522550185f23582677ccef139a10dc52454ff937e10f450454fd805a1b6c12b54fb830253e602581b0a9ef01cc28254f58db6094a535ca6b0b6551a6a34808ca9e74b840b550518e8a4142a78c04d08a953be77792e1068953b61888d7ca9d71efc83e54e98bba1aa2a73c6f709ad53963b0906f8e3241baa71c61d09f23fe2a0ec5d12839538634c80f50eba517aa6fc3ad13df3bc43ee49ed93de27b2a6ec5dd1b61536e24487dca69706749a554d982d605d42f48138a9af062c47a54d58cca069402854d383961efc24d94cb0fca17ec34b86632636192c7b5870909e616a434254d18ab61e1aa67c1cb299b198c0f654cb849209142164f838d2e17ec3e884611f063fba2ccc16b02ea04142dd8598a9931c6c3c554c79fb62372a62cdf30f15530e7c991e5129553060ca90e8a97f1e9c4a454bda2464332a5dc39102e552e63f18da0a67f09e499f54b78492091c23654458bd65112821c7af208548a61d487ed093648a42365371890e4dc2a5ac18b03c946e605191b8a967296421c8a80a96319442fb87c720d2242c48a88c31fda13dc35154af89ba140c256910ea95b294c21c8a7aa95710c453f54a9952210d452b54a788622a32a52c43914a5528e545843114f1528650484351439527e21a90ed149d5276522843514e545560829154a937171ca4cc4dd292f0474a2b5495808a06b2421c8b71086087a8d3c5c709ba04748d3507d89361fb41d4907d0fc9524e07a8058a923096c1c883489f4b179c7d2548f892a293aa46c5bf023a47caa45c437151952260b580e1290f0e4402c54859dca278aa41cee5151952067728a8aa8ff27cc21e8a52a727072c0f290832725469e24a876b234d51f67ac858ea8f71dac1bc54798bd613042c4547787064ccaa3ac05f004951ce41e8841110a21a42298373073609cc214534b840a4d2a518ca310b1151c604d81a303c951be3958dbd1b2e337c1068609185e36ac2bb90a8a8db1a4c0708216a5ef011c05e832525ee0b92a35c7c9074951a62f39304a8cf03b40b65407a80e088aa32c08b25c205c2a31c5df02a951862658622a8bf15042f3858ca8bb1b5412c545b8c8e07b24dcc9b904b626daa2cc55b1381515e3b581b8a8ab1b8412c545381ae085aa28c63d1fa53d0e034812e9e17484c07d405189923c2c909923300a116f62de8f42a89f0ea43f6846d048e3daaa26c5c70f15512e31f8684a89313043308f7b011e14a2a23c5670d09296e38d871914b5511607a817483731e2c0dc859ca887168c32554418ab6140a347c5d30d1d50fe06990e8a20716fc881543d94f210e4528543b8e361c645285439895e50c2a1bc81f118150d6545843514a150ce4cf90d588622682347c68f095e1c6486a54318ca21a3c305542f83924ec2a16d4190d09431e3e090c6a7170c949c549478f7e251aa15c6ef09a1435632d90d4a853072c0f5542789ce17a449d54258396508e0538f14a8433dec296541f8f5a1ea4366541d8cb61a3c257860b0f8a140a834c65120d1506e2e99086a1330d0419f87452131504e7a0941309a9435630588bf1e1e1cb448690d4a8334dcc238854d8e821532453c8a7006a1fd2a0bc4ad0a0550561bf816a9ef712a47bd54138dde0d02a08c43b086e29caa07c71914f1202e4058800a81b1c4c167540b8bb6036ca04c74d0ac5501e7968150a80b04140a854039dee0d1aa00c9851302295c54893af00494ffe24a8a9ca7fb125453b53fb8dca1c929d7c25b07224eba9fcc535011102360468024a7ef1ef43f253f58f563fe29f9c7ab0eb21f729f8c5e91df14fbe38c85d30f154fb62e093eb823a459a046c91b04f2023409384ef00e14fa678c87dca7cf170408e82272282459a9f2c0a50a5d4f8e29a88af104218ac80753e1892a2a7a9efc047270d4f7621d89f8a7b719fc2dc42878e1a0a1a9eccd0d1a5e1e0469546bb8d761b0c39253d78d721b043924f6585923d9416953d58d761b0c39353cf81724f3a9e9c2c127354f460e5842aa79f017c09753cd8e5636aa8a8c04f22a127be25789ee8cef18d433b53cb809609ba9e4c74d0f194f1e2778024a78b148c39553c383ba2f929e0c04b27194efe12d8408a4d349a420053bd817204ba9ddc181077d4ee63e087bb1ddd4ede35d86c90ebd4ed6140828300da1c329d9c0c905d14ec62758f6ea75f023413c82c8a75b090c123833e8acb09241d9827e8ac315843348564a6e31ebc9b853ab8c7618f421453a985a60b243838ef2a74f1bc413748e38cb61c642e988e2a74b1cec17453a38c7618f421353a18c7a) (q (ReplayFast.packedGroup 6 0x3f8c06984b10bd63ec47fb93210f5e3e5c8999502a14b11fc02c4f97801e00840d544b18d3207cc5548fcb201610ec4678a791e561ebca8a848712961d743a8922929010a4e21b8a9081a73f8c14989f90cae27cc34986a511aa186c4688f0f119e3cac494892d03e6034c4fb905d13b612c47cb9485213b121ca8f4f97939a175ca84871b213912c61498fe313f2195c4f986930d4a234478780d313ee41744ed88cf115e3cac0f984b1139a3e5c4f891cd2102062c3ce87192a22424e02c908589164efa7cbc9e90bae12549f6822313ea04142f494b91df112c632b8fe30d261a944f488d3112207cc25889f10ba21c7c25784c78a06125494144b18cae3f8c34986a5119e3cac4f488d50c3607cc2eb871b092a088c082811d070e27d43c585e92125034e7f1829313f2195c4f986930d4a235430d88cf115e3cac0f9908501a6131c4f894850ba21a5c4a387610e3212c4a8887870f5601643a294da898f07cc26385d7290a12c6494892d0f7e251ca5f916d27d627d2069c28b0cae1a4c35288d31122234441988cf1e56249c49581f3027627a487688e313e2174424a822104464a0c0df81bb0962276c23d821701a6037c3f387ff00fe411a258c28b124e24ac1e181110e32140c21f84b11f2d42167f1829313f227cc34989cd210a27a432b86a511aa186c2eb871b086a278c84ed09d128d421614989cd0d2e3f8c4fc865713e61a4c35288d3112222a44688833119e3cac0f988e313e2174438f849504424a0c31985030a0a1f1c25682ad210a1e74311818b042542163498fd38ab64cca471d0ed13c61efc2fd8661092a088411181b5023a42e44fa47fd9dc2040228fc18b1ebd0a4e7e9865f036e3f8c0f9851f11c642145578ab5032212bc8e688ff1172230406680e11e561ff402c821f03be0e4414950858876421453f937114f5421632f908503e606dc7e588cf1e56087c08288d3105a2344419900b091e121c21b946d214a4412842c1f3036e3f2c4678f2b043e0414469882d11a220cc8059525275d238e471947f11c6263434b84f50f5e4214243843721ea2a4c0d4944ea10b1ebc4718aaf0d2626244c686970cbe06dc0f98a9f210a10dc54983ad0ba64f84838890f107e210423b847d105a186c3ee805903be1d1412d8eef00e609ec8d650858f5e1a5c32f81f30316188c25693e120e220fc44887190ba6077428348e38cbe06dc0f98fcb0876233c46888d311aa3cac419882d0c36087c082942d210a29ec21b88e314e6077c957894700e603343b0816b06fe4fba471c5d1112222a434b818b03ba451c4715085a85a07cc0db8fcb119e3cac10f810511a620b446888330cbe121c84281df255e01cc066816b07220164a7580e1291550b60f981b71f96233c795821f020a234c41688d1106610ec805865f275e4ff47e588d3210b224484253af836e077c0399526a10b1ebc34b865f0316077431184ad0e321774283451f9fa63f8c9d7942d0a3e26344c4843b150210dc243951f1525147e32f81b71fc607cc3468fcb201610ec46788d111aa123c79588331e1e186c10f8105210a029421b946d282229fc53d89470322147c30685d70ec25344957546d890e429495780cd02d60e4402c94eb01c22a32852c18b032226144c08a9126124292842cfcb11a23c3c805848f0876197c5518aa714f2064428f8437090e1e748428a8aa85b4ebca168aa928da51fe21d8a80a8db26342438f5f035210dc549944f8f7e126ca27542da75e06dc0f98fcb2016233c468848f1e5620cc10f8105087651fc052946d14f6253c4a985d728221efc7a7942d255e0334a44542d8cc21a5c2fd818b03ba3fe430e8bdd0fa213242f48f6b285951b60f981b71f96233c795821f11a220cca36900aa8ff10ec53c896f2016123c24387af28fe06a421b8a8b0f7e513e7a7944ea8ff405c24b8a8aa75f07cc10e843b28fe54a45578a9f15522ad45408693014a06449f09071121e20f421b847708fa20cc549805904260e449d7825b019a5364968816aaa5306dc0f98fcb2016233c4688f2b1066087c0829515014a5494a93c68d03e64abc10a80cd02d60e4402c847d01c22a62a92c19127fd51fe21d869728fe26344c48aaf153e2aa45408693014a1ebc7af818b27c2243c21b847708fa2a4c3ee8059075a0e4412d875322fe0b4aa3fc43b036e07cc7e5900b119e23447958833043e54549fe946d814a0414346869703e61ebc7af818b255e0854066847702d605b43ee837f0b761d141b88beea41b11f4a364fd39fc607cca9194bd241a3f4c21e947f14ae4dc60c88a6c9fa71a5c7e993712a0552f6a918fe329fe123c90681b703e63f2ca8e88cf1e56087c0828cef2a06251c83283a9090e1a0c23694bd08453f4e7e588d110661a340c5821519de540c21e84771fa61fb40d489431282081c48d5523a91e3f8aa90c553011153463e294d0aa3b10f4528548fa41a402c21e948ea9ff402c906c43d14b13f8e515920d137e24dc49994ff1fc628a4344843b1dce286c4679521086e28743df95231442121ca8e55238bba23a2a90cf2b1436288c8bb8a21090e5114a75950b886e2872a22c0a5072251127f1c65f036e24dc499913314461c642ee94e9119e235479588af0c363f8c21b950b143a1d144a387612a42179c51384dd023a1672a90ca230e32) (ReplayFast.packedGroup 6 0x296ca8785050a0e2ce426d86310c5e192ca5881e30c12337a7f1c65b0ba21c642828507250612bc9ff4fd381a640c4346865b0d4a234441988cf1e5607cc27a81e5031617e47e98a990e3245547f18105231145563958a5317be0a9c14d82ad1a8235546bd83f11e7e36242248d689fa71a3432d86a511a220cc06981e503164abc06685f908ee406427a81a309a6067453680e100b21c647e9828b1fc6096c1c892d128013f4e27a872b14ae2f7c6d582ad1fa522ee25888bb01a5367e21a8a089177406445d81e500e6196c27a950f0e32289492088d31122141c2578a289177062c5128a6d145112c625881f301a6406445d80a30cca45a46cf8aaf152607048aa8a5928e2509c559849727cd455606980a30cca45a421a8a929b3f367c0f986570d1a1a944678f2b1dca195c35288cf1e56034c051866522d240645469155149251c48169427036a467c54751558bae034c051866522d2255c4ad86570d4a235430d88cf1e56121c83e871b2a0e016481681e5036a07240d182211ed6009424793889b3f034c051866522d2367c54981c1153e124c80c8aaf03e610d452c9471284e4f9c559510d88fa016284ed3ed156541f60e2819d03cd367e06980a30cca45a40f986570d1a1a9446788d11e5620cc83e949f1b3e2a0a83ec1f31fc63f868aa902c9b3f195c35288cf1e56034c81681b51fc1238e31987b70c6a088245dc4b103e6034c80c8aa9154e3b9c4678f2b11c62aa455180d3096207cc80c8aa71dce233c79585d711a622a446888330cae545445d82230c6604147f18a510e361f1c3ce8d9e9fc702848af818b2a4d367e2eb8aa71dce235430d88d11e1e20cc3498a510e56541c6d88059091651bc1c3818b0f1a4abc2ad860c91c740c4a4044b181a612c43288a251456288c2eb9241119e22bc06980a30cca45a450e8a25203210d45049471284e546a258d0191451034e25888e31b3e276c0698fe303e627e432b868d0d4a233c46888d311aa3cac4198f0f1152186c82e89f720fa1c642ee90750c661edc110821f13c627a44a390718ec241c283ec929125a27c48998439139941d63e38f9787b60f8410a48e39fc612c46cf89db08f607cc4fc86570d1a1a9499388cf11a2234c4fb8f2b106622a4471821513e21c641f087c70c663f826cfcfe30962367c4fb86910ca2034c0f989f90d4a233c46a8f2b0c363e5c4f4907d13e21c642ee9485125224b44a3909d0ec241d44e6507da90a17ac494892d0d32126c4a39065213a081c10289cd29861c6c6d885cb13ea3bec09384e7004a514426285269f2f3f8c2588d9f13ee194434889f90d4a234c44888a911a220cc069869920fa27c438c85dd1f2e18c431985030f8e1e7430485f908ee11f43ee91058eba016283ec4b101a63f8c6cf89f70ca21a444fc86a5119e3cac0f984950446041477d811d13e93e5e328869113f21a944678f2b03e63f826cfc4b101a63f8c2a787af250e1c6432d8927125624a4496869913f21a3435288d50c3617747cb848f092a27a44a587450ea21d5c6cf87869f2f196c34686a511a6224445488d11066233c795860303e6088411192830c6606fc0dd85050a061f1c256802f0dba188c25f818b11264abc05987e689ef064430744b181a61a647f184b109ee3e5c0d7922908762a0483e87bf282141f60c8869109ea197c0f98fcb2016234424788331e1e1f9438c82150c1e337c23b879d0e024fec3ee4f979f2e4dc40698fe3096213dc7cb8cef166201643468fcb11a220cc38c8437152206442fc92af237e0c4c9994f9789ee12c47f180d30d321efc7cb8b3100b24ebc83e8ab5153e1a440c891aca0fb07cc3468fcb2016234446a848f1066186c3f287610e3217743c3878b06160c2410b4f978f7e13d433381f329fe123c3f287610e561c6459c8f9714b22ad403e819117be337c782926e9f2f1c6432f868d1f9610f42ee88d111aa295c4198f0f0c36064410a860f0f0e11dc9b244f789ee504427b8fe309623e5ca3f89470ec206dc0f98fcb2016233c46a8f2b0c361c642ee821f20e30d643c54f9789ee51fc27b8fe3201610ec9fe44f79fc6034c2588f970d321ebc59884f7275e252c9b887570ea21d147e5900b11aa123c30d87190bba10dc3c3895b12ae367e3b090250fc913de27b937109ee3f8c80584370c6b125454144f781a63f8c2588f97166201643d7907d0e324f84a8b81f320e220fc38c8a9f0f7e016432f81b70d3e13dc3f1863496631d7407a87c38916524231ac83d110a20cc0f9847d07060b5c22b906103163fec31c863d221651cc08e8ab289ef13d46d187e5166236846d387010f861c9431a84cb09ee367a83ec7bf0f5e1a640f9868d1f96402c46888d5091e20cc30d87e50ec21c642ee878b0f0e1d143ee84770916085c18580589f2f540c34c87af19de1efca47848712961d7483e44b181a63f8c2588f970bd64414a5e80a5288a46a49d79229221a3f2ca3f53af890e53aa8d4c0a5235244347e59371886e2a4a8d4cab523522a42990c43d14ad44160698fe309623e5c2f59523288a441402c5229887629fa882c0a5220a1a440c8910d1f962a7c8d6c47d27c2243a886c1910d2206dc0f988cf11a23cac419821f221a084a882cab5153a43d624a900a9f2f2aa44b7896b201610eca8e8a79086e2a2c84e95148963))) (q (ReplayFast.packedGroup 6 0x28c41bf854129362aca814c1e5033a45a431b80f501da016434c821d2062082434285411566300e2e394988a6f14dc0f980d303ca068c0ce818b22d218dc43f81cb044e406408c865b09ea1a6410e868d14be1a9406688cf11a2234c46a8f2b115e20cc78788910c3617e460185bb0bce3f84307879d205246a65988059062646fc855c719266540a623b869920621f743ae87570ad20164136868505f60c3410480c71a653f8632d869915621c64a574c03a68205b45188105095615141118025091e4ad252fc68d14be4aba29bc0d303ca068c0ce818b039621fc8b48639044e406408c865b0d3228ac51486890e32177435088cf11a223544578f0f0c36183430784ad0f3a300c29b85e7144e137488785e7144e28ac2ee80f51f77526402c4c03926e4d04598946900b2526451345379456177427a872b1412300c15382ad1c064ccc1fb90388a0f40a430741198a6e089c08c85eb01a6141c8554d9f8872282229bc227023217ac06993190cca028c83e85371312367c06980a303c914de29b81f301a6046405182270bd6195c34686a5119e234479588331f76062c95780cd1fc205b27ddc0a30cca41f42f5931922be4cec0f38945036a14bc294821f27aa13140829467004914de06981190146199483e82270bd64c6449985371b3f068c8168643039200942a280ed252203040b64537814619948b48a1d22be367a08cc11915162aa42838aa72416288a08cc507154e2aa408c853692db172c55241198a0e2a9c069822715521a6451191a9031606340ca915f03ca294439580970e3604647e18639240d04664b689690a9e04ec2f3815f02d205945528cab1af630bc059811907163eea903cdb10b962a948d6c5411462055c2d951a995523b9c4688f0f10661a2432b85f90c1e1e7423b869920621f7454b875d221942ae33280a303ca40b432381c50a5213140d8501fa2d23f0c04b808b033a2286012854501da28c229bca791e22288a283c0d3044e406433185070a6e028c98c85eb1fee13048559133129e10c44ab45378a0e2aa45458657203e288a283c0d30cc6456480c82270a0e17aca1e450781a6198c8ac82270a0e028c7fb84c12155141e069866322b24064a1e42278a0e2abc29b88a10a0e089c5408ab521e71e8c34748e38c86072480948a18a0e22840698fd311c541c6276864a9143034c33191590a0e2284471d0191501141e2839071294e41c428388e30a6e1744345937d1522195c35188cf1e56429c51450718a0e238c29b822701a629ec53f8a6d0316457ca4e450791c614dc11380d30a0e41c45568a251e233c44773507181a6089c29b88e30a0e4df451481f30cae1a2c2e886a311aa186c46988a911a220cc4678f2b0f7e1c6483a86330442087c24790710fc9141e32b8a7b14fe17443458a6d095e1a8c0c588d322be22442838a4491c7089c87988e322d7529c53d48e38cae1a2c29b85d10d4645ac06982270d2e43cc8aa80a12192234c45488d11066233c79586630bf613d48cf81f30e3241d4218863311c6457c0f686bb12b608840c581a50392123c2fc80251ed611dc9b9519f886228728b5c22721e6233c7958a73214e286a8aad49d228b10e42188a48a1e7034c29b8663039617ec32b87bf0c96136c38c90f3144a1a3435288d30bba3f8a879c6570ba21a2c35188d31fc72244331916b0a091c9e8ea87269d8701342944537844e14dc5548a811d863f4e2188a929d8746e406948a18872296229bc0d30a6e028c11380a1287914de32b822701a614dca5688a1151a407c512459994e643ac548453781a6089c29b88a10d16195ca5188bb03163b0c0f986a5119e234479588af10664abc06680e100b20e440ba816b0bd2041410f863103822a3c29a85989d87089c4a5ca1d0862286a45dd15f01a522868dd915922be29e4331818b2a1e43ac5534537844e1a2c32b80d30a6e079443f88a1287a40b40da81c5294207cc0d886a5008a013446788d5240e175c795861b0e26088410f848f020a1f940b5876106fe1e2a450c0d30a6e07940c5887f0d16195c34b866303da06d4a1a94a103e61a9446788d111aa3cac419861b0442087c2fc92af091e041423b80cd0fca05ac0b6876106fe16ec3c587890e261d149f492068a6f089c06981cb205a50f2258d4c914ad089e25880d3117628ac29b822701421d1e21a8a58844f034c80c88bb156a12c4557868f0f3a174c38c8a2b0a6e07040f984af0d2626244c6865b09ea10d452c915f28e2062c0ce84d3239a228445c88bf09b6137479588790c362acc43f8747090e4cd424b8227020a3b0c2dc867b0a66252c3a290f29d871edc3b0916d27de498c1aa8a5b873610523a3c40b155e087454f849309423b0c3a387e490ff18ec8a247478ec21dbc39287870d6e1d341e080590916498a29bcaaf20322ad425784f50a6e457c0f28a59012e1c7c26993cc8a6f2abc80c8ab5095e1a4c4c589870cb613d41e181d90316068c26987190ba61a3c45087a10f3e137c9e6828b087e21f443f86b10e8e14dc87948bb8962196c45d81f30d1a1a944678f2b1dca22ec34684b10cb61a94469889101a6406452d8a91151a29b425785d10316457c52485078e3e456c2834a5b91761a34258865b0d4a234c44881f309ea034c80c869f03961efc8188fd300e602843958fe3155a) (q (ReplayFast.packedGroup 6 0x210e35386a90cd2210a9d9c017003a04ba8b3c5c122cd474e32691d2831308140c450a58c9a42924a4c7bb1291473632791cca677199499d516383fe458a3a0c741276529be32d8a6e9fcb05147f2419b806a066a984c24326114a36348928c80f7196c03d4809806a20228b2c65b22c93f3ea5b8fcea793150c3a15101819a3eea421c629108519b633686a690870434421859a94d704342e691010d4e123c46787e51e5622bc3b08a6aa77f177c94451018b9a1a9c88088ce987b0c2c61e5393a3b64f043ee538b88b210aa9c2d1d928c209c265ec4ab094e163a2b2c3b50ac9303e607814919794e0e30085ff07794df627685b2a6f315049c1536d823a29524b6c5dd12d944064578f2b021a089411186312201432632b90c8896326ac52b838f09614daea0889db0862278a9b2c6f104b61d7a993c5e926f1437625790dca633011c9c5509b8d16426c22a5305870a054a97cc54501954b463ab916ca4df537c3d4926ea56b199485c526f8d9a1eb4a6f51a18bfa4682931cf390dee509426b52458bc61aa2914c5dd0bc62692905c7090ee1481e38c8786a407163c2c585410be11ae635c86cb0f6146fe0489428a35b17fc3d84189876606228d4d41712314626124936ca2ab40644d551298bce44762a085b4a2371d743ee4eeb8cca3baa864c68926d522662c586190fb9209e4138898a14b1a2430550298c0217fc1e04a698a82512c2dc4675915e3cac33a867114d1407e266861c9ffb3bec3924fe78c8a01c2535ca6b0b9a3f9a601c10d18053f8e1c693c89fc301e488e4fbb8a8217944a5858d0ec244a2601cfe714d718c42ce4a638216446a22ac1fb08a9252e2a085e522dd24763d1943891774e14467484784460de443488408e3f19b4351459990823cac45988cf24891156085918883c7136c7b7409781a6025c22a80a103c652ca113c68d14c5078e0f1859901a611540508073012e046432d84f5044e1cac38c85dd0e3e367c3468f110d42537446788d311aa179c45788910c363f8238fca7f1dce537446985e71122424453e41e388aa059406980a103c5166606984550142025c8aa85fb01a6025c08c865b03961c6438f859901a611540508d9e8e3f1c640e585fb0cb6286c2ccc5dd0d1a1a8c46987bf1805115642380d3044e025c2cc8a810e3e2ad43d181190e32196c27a869922be062c51581f30d22417428388b9117e230431788af0c3620e445d891d009a135c0d884550dd21bdc0c08e0b078e3a7248ec91d1fea2aca48ec5c7221d22ee06680f5214a0862423c0970b3252ca38fc0d30b32025c54086630e3e45647e9471f81a6025c0f281a50b32089c52c811909ea1cac4c4898d21921c64540871f108e2acc2f3854102da481448e48478b32046438c8a5909ba171c8df471f81ea0164134824d07160e4c6f14599812e046432d8a6b12961c7c0c588470bba07cc3468599107720ec351471f91761c7a4a5ca6b012e252c08c865b01a61c7c8af818b0bba198c0f9868d14be1a8c06688cf11a23cac41985f90e3207b40da821f020a05ac1bf839126660c4c02c4a6b8e3e025c08c865b09ea089c34c80d322b2457c31c86630316211c52f80cd0e32177453585e70a82442c6d8858d0e024fea535c5dd0e321a3432d86a511aa186c4698891119e22bc52f80cd0d323f8478890e514fa12b426e910e908f286c51485dd21d51c7e04b915502321c6427a872b012e196c11380d30396078c2dd85e70e3e1a343518b39119e234c46a87bf115e224430d8c0314d607940c58a5f019a3f8478888469807196c3318ffd1fc51c7e11381e30bce16ec38f811894d7295c52294b521d5211e7dd8a7c8e3f1c645048fbb144d078e08c871909ea1caca6e409781a6025c38f80a103c61d1c54941e381a61c7c0508073012e089c08c865b09ea078c39587190d1a1a9446988910bba36c484885e7151e10d452a471f812e034c113901902321a6438f8a930e3210d452c915f28e22cc40ce80592a2e211a450c47d153d211e4c4898d09ea22840e481ed0c72300c559854124051c7e04b80d32032046432d822703c607cc34686a511a220cc0f2818b255e08548d484770d1a196c35288d11e1e1a64a54860f0f3a1f743a2875d215614de183805883c7025c06982272032046432d869f126e2874514893303821edc2fb86890d42233c46184db09ba5284513915f28e2179c2a09305033a29aa04bc0d3044e406408c84f50d3214dc05080971312296438f872b108e078c2dd85e715663eee26e91be908f028452c8989131a13d407a80ed02ca058c0ab8059204e407c1c5819d108e18e473d86830b8e16cc559409781a614dc050809700e6072c80c81190cb613d411386991f761a3435288d311221cac3df9031268240a40f185bb0bce05a438c90911af60e1c52a41e3812e28c425586830a8a078a814c68d0d4a234441981f3019a03d4814821700b211f44b241e3a03e409c0f18846a0531a3435288d1106607cc06680f501da297c10b818b08ee4e4c1d583ff25f2100a7ddc0d30a6e028404b8073044e406408c865b09ea1a645148a090d121c7c2ee86a111a622448488505144e136c2f391ac8a6f034c08c82270a6e1c6481485bb0bce2acc9038b311f75481e08c84dd0e3229648dfc387292d40a60f281a3203213d434c902902ea) (ReplayFast.packedGroup 6 0x1f146d5498f8fb627f4abd82fb131e1f5466c499385863eaa4c7c07303ca07744c980db01c2263a4c9c99301ae27024fed57322a201ccabe958d2b060fdc0f2958f05fe37049cc8dad19c218244d580db13f9563e03981e51ad6334c6b78d6503ba156c30489fcab071f6cac682eb2a62560aab9d5730f9a56363e8957cab1336e427f8dacaae71f6cab9957b85d6012cabd95892afa1bc413682c32b161f146b782fb1b39562e6b482fb1b2d56267b086eb0de255faabdc2eb05fe55ec6b795879ec2561637590e0ab0755fc17f9581a1c235baabfcdc10f8a36e2abed57b1ad60bec6cc557b86260bfc6b055738d2e54623edd5750fb655ccabb83072af30bc46b0557798520bbc61155738faa55ca870c7c51ad11f6eaba95731aba309417d8d730fb6309417b8d3505f635cc3ec82eb0de23d8466a9579271a0fac6b895771eba43847a055779b0233540188d770c4655daabccd81246a013c6bb86091356035c06d8a2caaef18243f489ab01b63d8aabac2eb01fd55ce175956f01fe55aaab8c3f923b155beab7830b05fe3572ab7cd6b05e235f2ab6c98f01b62702ab5cc2518620bcc61155698ee636d2928c68d03f211f406b92510d4d45ce8b9823aaacf352c69a829117a955960348132a46b013c91a5563a226192aab0c7bf0855557e30090b8aabb2db42078b56aab71ddc3c08bb4aab30644306555788d61a1227bc69109ed451e34881910425076e8a3818b03be1f140ed55558d2e1a12aa9c69914d140ce81985b88137026c0f5555188da11c41029294aa9f062c820554da4fa1a9aa3cc45728d6114aa31c07928c55126aa586830cfa17ac7d89479224205fc31580ed28924132aa5c6830cfa17ac26280f30b11446e34c911aa47715dc91d47278dd61c9a9e5c6f5279555261f88feaaa8f09241228422a7ff1b4c9ff4e47840612742384bf79c8e13fc5fb53f785064b5c9fb5545814e3c4aaa1c3870ed60dea846c71b2119550609e81deaa7f17fc1df553d88922e1aa9dc72b058e0792a9cc1c70461515e0879456aa6f0e3c4d3553580b20e2c1c6899a9ce7254c218895a9ce3309409e8bd49cdf39bc73987731ce14b16447880701013cf679e80e6a4170c4436d92c48a230bfc6e540658a2201942794fdd8c963c5c90548e3838a238a774c5e10e3239ea75dcebb1dd23acc3b98eb49d773adc75d877f1d7d37ee0ac82309b9f373c8f38fdd1c49373e6ee8dfb05e6373aa99c201046145d601d9175097554c61619010a71300947b593889f1f00b495f8f8f1db954be1978c50aa5b117c1df529f8db60c4494f4e01aa5a381436c8e00aa5b1b8436d8eceaa570af496450b7892a45dc85b93689f83063c7e08fcaa6d307e423e9368a23344643665529868a0fdc1a1406f80de0a12a93c1c901263c4a8cad1950fc9490607780f70049210e2df92411086233aa92d4b70f7e11c47a78f6aa2f3128c8bc5395a72a188c7fc85830cc24532a91c7071e61152e2a58742a5fb17f42ff867f25f9547ea8f8cd907c23672a8fc3d907b6338aa8ec6e909ad546e2aa84fd0975545e28a84d08ebf0bac3af5515993634ec1b28d32aa23059c07f4451a9fe364422184511ac1541e1758392aa070c3c46354ff888611246b154eb8e660b6a90bc6eb1e8d327664e8d7f242e32b264ecc9d06ba0dbc6a54c9d99420d5c64e54dd9822241c61354db8026002c05554d9864e4ba292ac14118493a4e92a8e9306260bf461b54d18f2a1e6420354c982f20662a61c791074952f636f83e9006e095aa59c40f0d55089608e81c1044952c63328f7b004a024c29454af83fe08c2a56c1c9024a08c2890c0a30cca1a542608fb10bd65354294819f1ef603b48904a1383d2284c0f254a986724bc2a4fc2f91f01241e0bc86090f22066448387a4904f066441384bea93713a4296549987ea3b7aa4bc015003604caa48c17f0411523e34692af10662344353525383e6195c3469252a60307cc9805489980649f692e8150a11f423c93e46ab90a220bc95f86ab074952169d3834504d13efe32b87190d423efc3e3548183da07a402f803f251551fe02094738dd609baa36c6010bf606c29b1c663034a4d8aa34c7970775519e3f18d7ea7970ff49e5546180aa00a409e8082a50b030c1745153a0ba065c4608839042130f68a98c3c8a0b080c800912d08e10746916928503a208e20edc65d0c62076c28240518cc20142717c47905ae38baa28c27506f5513e2d885b509de04baa25c013050951161f5832308be50041df801b26a950b6018820d01c5505e05980e4a823018c15b80aca4fb34d41578d40a2a7454c93e8301060631ea93ed15318d60c3493e5153861e0c441828c62987b454c61e8c39062649f261ec3091879454e6f28c45060e37ea847c2a1055235ea82dc35d19553cd62f28f3498071a2c2ec86a690871a7434591528b8714d42e1810f0b36423c82d462b82fe06aa2cac62b0b2a1fc2336c5cd1806233c3368842a8030034005845f06460b9c36283be90131b642ad88088da300a4368855b27ff13fc25d53fd882e086a994c13b24521784554491183f2244282ad05503fe4ca29f5c73b1f314fa603182bb05094f8634686a4a7ab062c0ee9146a79b0754213490f8322243a38fc225044618a438f4c03915e3cac60145999082166445986250b39))))) (q (q (q (ReplayFast.packedGroup 6 0x16041fb803919a51b462068d3305d61bdc3688bd325d22fc46b487811ab91b462068d33009e0bac37b827107863ce414582b109ea1b446b791db2ae20fcc6698d611abe00ac0ee830902f2357415a8d4900ae273a368c40d1a660bac79c94db081a34cc02782eb0dee09c41e18f3905160ac427a80570dae334c01581dd010a1ffc94c8d5f07d61b4294cc17929651b5e2068d3305d63ce437b8f610da335841848d5d05864382158c40d1a660bac94c8bd305621b4414582c3056a35a46a486d71aca1bdc02782712ae60f0c02786f709ae180ca7883f319a6357c01581dd02f25324a5988248daf0ac42068d330da20b0c6b482b51a924a645e9805705160bac01784ff0dae0f0c3e28d6f23b60fcc4eeccd31abe07740bc89cf810a52cc3ff46d78e8a103469982b10da20b0c6b488012ae516061fb83f919a635bc2c08f748da30ac494c8bd3081a34cc3a282eb1e72359401786d11ad21baca9892f104da55f4611804b07f2156c6698d6f0b023d8a368c40d1a660bac36891db2ae51b4694c8bd3081a34cc1758f391aca13fc01782b10e8a334c36b957d18461b442c092591ade334c5e981e503ba0f844ee458187f235bc30485808daf4e6cab9458187d61fa46af42b1a5322f4c2068d330e8a0bacab78d5d2ad60c240238d610b0252a479c82691ad235941fb84ff0562334c0f281dd139d1606175840d1a661d14ab7956b008e35741848d612ae235bcac3828b05d6103469987452ade55ac0238d5d06123584ab88d6f25322f4c669802b0dae35947a094e70b02180c9c283c307d6357c0bc81dd03322094a5994db9a920ae487046d780560a2c175840d1a661d14ab7956b008e35741848d612ae235bc30486d7111e201c0ee87e92af6357c27f83eb1ad21bac8c046d780560bac2068d330e8a55bcab580471aba0c246b095711ade1b5c7ba84ff1ad21bac13883c307d607744838d5ea533103469992991aba0c24a6d8d60a9fb055c46b54db85d60104ab88d6f25d2438294cc40d1a660bac020874518a22fc416086f50dee35bc6b289e12afa308c1f583f72b1d27860b189e0993f004c07c49e1a9b603e2206c74505f20c146ae8311184610345e989e102c600f4ac882eb01fe03e464f8f4b8b023b8264fc2f90622308c17583051aba10345e9816301fe00f407c85450e8a1a642c349e182c600f4ac882eb01fe03e42bd8ee08c2f1a54770440d85f20c4461183051aba1b6c3a2824b05d601cc016840d1e960a9c94c89e119a60114a7e8d672a3613f444d8c9f109a03fc07c8257003615141ef81b10b0e185c6b754fd808a059c07f80f90a9e15ec00d81b10356180c33184bf03da3fbc44d81cb109a4a5412b83c71abd4a6612582a70e8a10347a5802d05f20c4461183051aba1b6c17583c329fa213444d951b2b12359a822c54f01fd327e09d815902ce327c6b380552532546a206c74505f2560ca88840d03ba4112ac4c1670729103617587452a020c1417c83111846560ca888049005a01cc6ae86db2b26095c422884b0fe610346b783fb2b19103641781d92b120fb46af87912b2e180c0d6801b02ee05fc0be80f929860e9c6fd840b081a11042508d62ab2f1e443d2558983b206ac0bb81811abe10dca61558385160aac1488d691a921ba47a3551185f20c446118049005a01cc1828d5d0db61d14175958919a6560cac98257109a2014a88807eab270f0cac683df2b255636024861929e206c40d781c51e25562617c831118460c146ae86db2b120f0c4f05589809200b41758257109a2014a88807f2b0704ec02480ff11ae15dc64f81451acd544602a8c9f1ed302e47b449e1854e0f74a7e884d100a226c0c5807303ca077401b82f90622308c1828d5d0db61d1417595892b265444ac1804913c255ee042800100aa04ec46b8c9e93c30be41888c230e8a0bac36d83051aba00dc1ee81dd054e53f4426889b2b265444ac189c9100a13d4abd85771ace14046b482bd1a92015c4f085df00fd55ee17c8311184601243a284d50dd21f14abd5511aa363d8c6b3854f2a2156263a287d12a013d2eac18d3c90030bac92c91db0dea47648c0828b004e013c02088012ade5634a9882b52b2e35ac6708dad2b1236e49cc8d57047e02d425186fd00ae02143ff88510fce4afc0bc840b1e96362aacbc2ff19a635946b48d4909fe1b440ee8057112b223c403808490030a2c1758c112ad630c46158bbf2a620ad436c8c2f184213fc02b81dd010a200444a874d097555f6abe8c2918460bf461855959a66350c17e8d38ab2735bc17c8dc0ab232ca417c8b3aab0736b417c8d64a08b4114669557b9ad20be46dc5501aaf60c3ca80557b9ad60bd46cc498f931e27f64c9957b05ee27f24c7c98f0fb60bacac1957d2b1a010497482c118a255c479c83f707d655fc17f8d6f1aca563e6698d5f0c1200d43f48590ab1b2f8417f8bd2ab07263c3ed82eb0de22fc45e982fb0faa2f5a5f8c04117e155ee4c98d3305fe55eaab6c043224d263e4c789932ada0bfc17b957b8faa350aab6c98f132634cc4fec3110faa35aa230c4611f5d264e4c98d33061a35824c9c2fb05ee34e24c7c0730fb60bac4fe898f2af635844c98d6f23b6334c0f2820d03ba55b24c9c2eb0fb627f44c7899321c155ee4c98d690fb255ce3e28d6e931f27f43e6898e9b57) (ReplayFast.packedGroup 6 0x1ea41d64f958d06161a7bad2ab08553d2e3dd83b5084d27864f08c029e0703646018f03042136f60e394cc9b5f069c3104dab87ae34fa6c4c10b222935c606c91f0998f071c8164cb999720d3c1ac8e429973331c1a68cb89ab748cc8ec4d3d8d22413a66fd43724b51abe0f9810b0d5d2f960f985f91f7208825edc60123f529d6079951c93c33c0c84a41ef83de11d24efc797293127761fc9258939f41b4200490f81723b6a41dc68d03e620ea3fbc7b907751abe1c480d9280d089624b82248d5718a4351445d8bd61632206c575224d0ac61c38d7a84d7007c0118209234105de348890e81fb0f2ca6140818102103413582ff0562307c07e8d3d05e634d43a2959505d601245928f69091a05dc3eb819980923e520bbc45d2a290206206826b05fe0ac460f80fd1a7a01241798d350e8a565417586ab0276058c0ac8bcf19360b5c0408d4706c234c40bb87c51a8105de15e8392810301541e183ef07f634dc667817903ba00ac1b483611a8a34c40bb8875100a1fdc03f808103320acc27a86032a3a35020bbc05507420e9c20586af25ae05dc14587ff00fd1aae206826b05fe0ac460f80fd1a7a012459282eb01fe3d2c07c42b181fa09ac17f82f305d61aac1588d771856011cab88daf262636aa483c1dd17b50ac6355826b05e60bac37b804f1e723d84138957105160f0c1f582b11b0233546b881790f8a35ec16282b917aa352c0ee802b2532015c3ff8825010a066427a860329cd1bf63e28d7a8563013c1758f392ae20bfc16186fd112a0ac461787c5186922566d887c51b6d1bf61758f39056a0b0c37b8bf1009e09c41f583c305163d843bf8cdf1b122f7c6aa81dd00564a6402b87ff00fe178404246ab81fa09ac17982fd0e8a0bacabe8d931ae63ce41618d9705621dfc6ca42b182ce15dc07f40fd8dfa0ac413582ff05e6103417580fd1a6a307c6a086ab199e077444a8d31057a3e7c64d89071a7e059c1cc490780aa00bc36c84fd2a3605149624895999e077417f8c1f05e634d401786d900ae0a6c43f8d3f09fa2254a8d487f82ce214617583948d570ac420680fd1a8209ac37e82eb05e634d417f8c1f008a3da464d80550d560e6415e83611a611aae01786d90276059c69f84fd2a36223c4038081087a020a0bbc23f016e01543f340fd8dfa00bc03982b101fa1b6413582ff05e60bac4288d7b185e011cab88dbd120e3d841fb86b71eb60a2c15a8d5510fe36241e5840f139e06bc80281ab0c06153c0bb84bf0d56224a4e7cd551b12103c6de83cb00e612b4936932514ea13f46d8816701fe03e42bd801b0da206c243fc1811dbe4eec0d5845910fe4f42483c2eb008e55c46de802f00e612b466f81e503ba0f8430489071b120fac4ef89c98d2e188a483c6d9120d214637e802f01fa1b6413582ff05e61d1417586eb1ec22144ab58c112a6207741e183f907d6537461a485185d61bac7b0802f0db2011c97891812ae20b0c1e183eb19aa36046b881dd120d1bf615880fd04d60bfc17982eb10a21bf45ea8bbf26262f7a37ec2eb25d201046bd8c2f2ae254bc0b18dbd07ee0fac66f86fd1b1121462068bcf081a0ac46a082eb04d60bcc69a82ff183e0b1c0b18398900306c40d586d18cc63fba158c40d04d6200415884fb09fe0bfc60f82eb05e634d4368839490030ac427f80fd04d60bcc3a2885110021f146c0952f17c9214615884ff09ea03f413582ff05e60bac1fc87c51b022f9461a82c10082278237ec60900721b6417587e9208a12fa368c16302ce2f72158c0fd04d60bfc179840d05d6277415895068b03354c1b08ca8856309ac17f840d05d60ac4013802f0da221442c08c1f179e058c46b836119351606368885105fe0bcc16083610b011b4617f82f31a6a2f5415b86d106c2352a158c0fd04d60bfc179840d05d6277415886fd13910ac607e826b05fe0bcc20682eb13ba0ac44e4c0fd04d60bfc17589c9081a273c13582ff05d6307c64d81590729273e07e826b05fe0bcc20683610db20bac3a684bb111e201c4e789dd9a6a309402395710f8a36024e7c28b10a20154041813b0729272615a8c210f8a011cab88d5a90a321445e882b5179d214615d82c11a611b461758d35184a328402094fc85630a2c13582ff05e61034175836106c60d7c15885810da20b0460f816307291b46a338d748b030bac5e78bd5177e2f240238f688563015c3a6858081fb09ac17982fd081a1d1417595952afa35cc02382b105160b0416182b517ae365c6a6802f09fe015c37e8361194602e40ac80fd0a9e16069ff8893111e214440392bf086e0212158c745081a5654abe826b05fa0bcc6b9939b1b3a0bac97887c51b2d09ae3688d650db20ac427a840d1a661d1417589cf13ba35bc7ba858104d209ac02580410dd6334c5e9926d1ad20f8415981dd13913dd63a2840d1a660ac427a86d11aca1b644e789dd1ade0bacabe92f121c1277617588010dea160413680472af9273e3688d65056213d42068d330e8a0bac14589cf1ac20c246ae82c1056a2f4c6a4802f00ae3dd440091db07e60f0c4ee4f75881a34cc4e78d61061235741619580939f1b446b286d9056213d42068d330e8a0bac2c089cf100254c4ac049cf881a34cc3688d650db20ac427a85810e8a0bacab7956b008e55c46b7958523011b5e01c8f748b03)) (q (ReplayFast.packedGroup 6 0xa542078a4a949b033433c84ad0cfe163c2fd8aad058a17ec32086430ab62ddc965842916ca0a542078a4ca5970b1496547e98fd23d8a530c40f14c156462fd86010359563e106958d83ba26e2ac4c6430c6e07b2ac3c5fb0c0253e2ac2c0432a19560e3728728a2f71c042ff85fd0dca45eaac0c7370ee155ee02681acaae70114a3654758cfe17ec33c8a3109a52dae01e85fd0c0202e4a3a4b4396d62d4417e8b4296d70c3c17a8b6a959b2c5c0ee8accaadf2c540ee8acaaad72b140ee8b0eaacf2c440ee8ac69ccf18dc3424c7b85de31ea631ce672ace313c17e8c62aacf0c4c17f8e249ccf31ac71582fb1ccd3116622830306160bc46eb4c45986e31141768c5c986f0bcc1828c36aacb0c0c1858b50aab3099c20055478ab22e92a8ec0b91e85006600c801f025d33ce679845919d1546e7ed8454956f2adc2ed85d713612ade4d785e3156d37fe31f85ab0d0933ce6798dff19d60f7c68e5515802a006c0974cf39bfe0f5c1ed8cf2a5c74b8c04255118ff21d3aa81c6ff1f1d54063df84a09eff00a40a580828f771eec7bf54ff830206b29a3d34718c953f635a86b30a821dc481754e9840611ba363c38d0d8d527e1c48922a3a3474412c520b8172056c2d395648c5b00cc90545958c5a1652282c49d0a0943762e990dca3fb00ec8fe4a658c9a2992329c6532ab1500636d949ea1031a2c84044bf8dc212fa962d401258948ee0ad923aa79f055c9e744f78ca613daa73c3e32a051b5e36e86d6a8230104a08540187d6500299fc1d5267d4c4e1989312a4c30cf4930454d81921532937c69924dd537e34c94de9fc3196c7f0427faa8e09faa0cc67b2831226634b8898a1bb194486e45078ca2141a9f1c69d27c54d862e09360a4c7013c9314fe38bb63f8a9b9c20726e5537632a94e8a97f1eeca5f533f812a4cfaa6dc3f7009606aa25fc03b097d37ce3c58df323392416144806d120945863469160a9131764a44471f902e206c79588d50e3d49fe0e3927f2159533601e88d6a9871ccca5dc89b11e21d3a8fec6e123fa08ea923c6db1db911862308f16a03f0c141858c1e9c2f559c14a8dc7854234c26e2c695203d27fe4ff828f052a0a746f149ff93fe0a841548e1693ff37141578dc6932b491c4ca85db13fd3a5e123800b003e030c2984d259d2e0f246924bcd979a0f245fd54b39b66156c6d44c1d84c2101260bcc1d0796305aa3fc6db25494c063218684a4eb49d498087770ef636e2980cd7d0ee635ea6e1c6651adb02740f3497d92fa35641a88d4892fb0d5c1a58d6c92cf1a34980495d836200940e4891681ab1a4406a8195042519b63b58dc280ef51fc03b897d012e263449b89230cae19b408691150ec207044a3895a925f40c408c895320ba2612363c0d702a10e2e38d838b0f1501de03b892f0d8e259a497c6c7296652ec4ae8437125d52ee7e6893ea96724fc82c86c700ee259aa54c7e1046552667f783fd0c3929960c88a648d8f24fc363947f80ee25928f9c69728fd1b1e25585fd265a25d424e82030d8e1b048f98771232947ce4be8657271e233c45785bf020a47cc3b093d7a002192480d532383e6088a98ec0811af9189e2df868b0c4e18bc351913b201d4c2e0518f14a3431954365504f8e3a4242666c68d209d008e33284a70952149c29480a7264500463308697094e00440118ccd0c3946463b58caca21f19949884ccd8b923fba365d23f227616f22e4c7af035504662fe84a90cc64c4203bc98d0cae25f436589230b9a04644a194a90d46236c40f85c900ee24b22e4c6cb124604644a1897d131a195c2e694a90d46234c44885c912de17f4254866526223332365c1190d95333621a895a8d97250c36584352932256a365c097127d1aa608e918a823325f43658923023224b44c685cb263e195c05084a70d52198c332898512de1a248ce84dd119e234446988d5115e20cc78788910c36140c9858699234207c449b905d12a6457c598818b221a0864066910e8d53195c2fe84a92622256c895893f23221aa208cc119086e256a08ccccd12fa1b1c360811909ea4f5c3b8876b1b75469e0fd91a682331b2c4919499023224fa666c6cb124625f425386c709521b04389871912de02944c6852d0b9619844c28689086e256c3b888e9213e24fa365c97d0b9e263449b931d125a3334365931f8e261c6498f896e8d97256c3db86570d1a1a8c46988a911a220cc928805903f2110436590750f8e254c3ce825b091649a2666c97d0b9e04ec36385fd0952007c360801926221994099877119994c764c6897d0b9e24dc346813b03b210dc98e54a98d1a24da98ec95b125a007c00c813311d224fc98bc49f260b074c11b407780ee043c98250818c9a42026c2cd9129fe361267acd0119f20d2c67a4ce9a62e0f2c6744e93a63a3a4a666c76b199945868b0906a999b17c466654998d8e1b043b8909ea8ff080c8d04daf8cc636baa33c47b03f21a348e08214a62f33a41e49316a8a70b14a3f5437aa0256529a9c1d326a54ffe93e86a2a7a311f4a2949dd865e27729c2c6971fdd4d56070931484d3012c1fb8268a64b0294a5d52c586460fac22f9354a57f0c6c5f8526d8bc649428fdd58b185d438609f8bbea0db069c81a504581423f461648fd105a5401634c903e8d5f176c3574fb98a5e14ac2628f7a875b) (q (ReplayFast.packedGroup 6 0x2edc5b18295141e18245d1857522a128663e28b3e924b2e5c407c7c517210fbe178805881c72e2c5ad93fd160102be07e83c3015e0fac1f780e3090a203c4928b510f062d32492c2f10e520a844268811100a24943c1834b16c20d345038b98924b0bc405a85fb163e2eb40a680e5142a174c9478a4b15a9203e4078bb30f062eaa242c03300622c32071c0fd015e0fbc1f5824914ba0f0c8bd80e3006224942428baa938717ec31f863714312496124917b05e202d42fd863f0c6e05344078b4f0e52213440880e50a9e155c50c8ba2901f0d343e28b9f140e270a071c80f163502be07e8a5d015e24940714a19aa1a50ac021852e924b2c6c124917b101f1e1458e40e396361e0c58f40af81c602bc1068b8f0f062e4a057c679019a19fc071858d05aa0dfc1a282f1142e02bc5c78559172502be17880cd0cf20b541bf80e3068a19fc2c68a1701fa0f0c2fd880f124a0fcc8a88a1517562ec40578ba0942b155caa3492580620bc405a85fb124a05342ab8559285a2d445d28bb3101a4a3c79b8ad505460942492c5fb17562eb45a6862d0ab605245d0928f15a1203e1a682f1019a19e416a837f01c60d1433f858d142e03f4407871301fa29743b082f106fe0abc2048a4305960b4c0318a11124a15645cc4a11882e43ea407c713142e17ec50c863f0c6e0fcc8a88527142a1f142578ba881c7038c59b44858f8a2ec2071c0fd049229748bd80e3041a1e145c840e3829a09248bd803105e202d41e180e3101a3cdc2428b9128ba2d243e28a10890b02d4018814d05e2038c407888b0786121207ec0fd1659292e0ee8000948f2d6c1b18b9494230fcc1f58b96940f17fc3008459272d276636f825881fb03f4224868108ee0b541cd8473161611dc17880b505aa0dfc06683c3041a284419f825b140e0e14a1692d50901270e1a58b68924b09145ce8b9b0e16224a07ec0fd04960e6c376c6ed07fd224e2ff85fd22f903f607e839b16921bb63e8840484371d1439b86ec81fb0d444498243073602d416a823f019a1a0433f85fd0c020d3c10d840b13860fe44ec80cb15ea2c1c584803102f21c2c07e8873124a09849bf492595ea190c31b8285259e014c0f58abd000e0ab40ee892493b32cf41fc92ab0572276250fc1dd1581276659f87c51671270e12185ff0bfa100c5ca8b010dea1c2c95586cd05721cdc5c887811725086e57b821b1679224e1a58b268ddb17fc2fe82450e160a143668263080a1bb45a847e986961bc4587870b0d991ca601982a104a116465ad8b6907f22d0219dc4f50e5102be05784ad019a1bac594867f0bf619e41bf82f10676163c2c8889315aa156c3f4826d14e2012c3048abe8fd32b542ad80cd006a0d14a9483eb157e1fa45644893819a19e4256867f0b1e2ca4178837f0bf6190c31b88932a5207ac15689c3163e18240ee89d09387156c52947e98c121fa22c8cb29015e0cec15c825b0b220bc42fd86430c6e270c0c5860903ba07ac4ec49c396521bac15c825b0f3a19e41a58b0f1ec21f722c8c34b15890cee59482f1015e090c2fd86430c6e45ec19d82b904b616440c5860903d627641a5956a8b230ae4594859107ee2c841b18b0e8b232ca4178835104b60ae459486810c82190c5908b9516ce3fc41f88473170e1124530433b815e2ca4121917b0b220cec1f8835116410cee057824322f62ca42c882f10676270c36e84a3016a1a0423986eb048617fc2fe86410c860d445ca8b8708921e4450f872f0d9a1c1c2148b67081e291a50fc351047e0b6c1a7885706962c1c4708b670df23cc24e1c24322f60ab41a88ad686770fdc19d8abf11270ab4521459185e21e7430485910676290c1568ac08b2318dc321818b03d617ec2018591041a0d3450789c30bf60ab4566829508662b1420b8a1e8b2318dc32181eb0bf62b2cab782ad13a102be59480b504864ba416282eb149602bc199917b0b22224c5948a5d86a22cf2449c03516de08344498f3d1ec5224e2ab93c516e5164612180af22f64ba41998a4b05d60b1436e84a3165202d411f85910aae224c5bc8b6f16222dcc39a83f10a462db4ac184490f221be47aa82da91272ca41a88892949b0d445944893848645ec16293c5175d164612180af22f64ba41998a4b05d60b140208035095a2ca405a80cd078619fc33c8591149a0fc444985890a46560c3838a5d101a21c45428351170e2d9c2248f66950b2de41b18b5694bb039409d80ab00be2cac09f8af6949b2c841a88b109127090c057917b25d20ccc52582c516521a041f88473112611245b68351170d224e17586dd006a02d433f863f0e5613d429184bb0b62224c4478aa110aa204c16d80e50e6a173c5d74591848645ec1998b6f06a22e52057ca4b25d20bac1628041019a2ca41a280af0b22156c17586dd006a530c516c4bb142713d43954591819a19e4256867f0b1e2ca434085fb0c82190c5c98b1f07e211cc9658b8508522d94224840f15122a1c2578557150a148c5d640af8cf20334256867f0b1e17ec31b818b0c1216445c9820d145a155c5d681690a46284c05745918c121b742ad94c30b21292e16292e9095a033433f85fb0cf20cbc1fb83eb0676163c9658a4b170a2c4c5ac8b6d0ab6182414a8a5c9497190432192cb0852033433c84ad0cfe163c1628a4d0c122c4458f855b161e) (ReplayFast.packedGroup 6 0x66e59d8777167902be0cd80af16521cec1958f99015e2ca40cd829701fa0a8c1ac835d17390a8e583835b16050a5e19592ec847b1f34204419b83361f3414b840883370f0c0cd8297090a0c8c11e8251109a204407e837f019a0d241518591019a19e433f85fb0eee1e0c5908b95175e08341fc8a1701d2163c0a4928f15ad164624285fb17262c7c5dc820d0efa2eb42c8928f06ae2b542a7814901d116465d286e123a10a8e07e82a326b50fe62fd854f0ab62e9c1abc6e92a2d08f614b80fd16a608f43bd8b4e854b145c88f423d852e08f407e82a4847b0a5c07e8b53015e2ca411e870706ae2d02191c303052e02bc594956505d603f45a993eb0fdd0a5e191829701fa02bc594863f0c820fe42c882eb119224922c8c3f9052e066c07e80af16520dfc52183270b224d721fcc29701fa0fe44dc8bb50f022ee24dcc3f9052e03f41bf877726b926de1ab8b86924b0c1c29bc30b17250fe612d87cd06460a5c29b892486470a5c0578b2906460fe42c888250e76121c1714825904a2eca464c6f106a609b44648710911b2c7c5dd8609174920963e28bba8b230a5c151c0fd2ab50a5e0cd80fd015e2ca406683c30cfe17fc32186790c6e1644237858f052e0c8ca2283f925d207ac412830b14860ae415186410c8610a44db8acf16fe22345af49b78bf6156c53889d70c12077456c48258c6e190c0f580cd08de17ec58f8ad5174a2e145dd80310c120774a6489d1104a0ae494c8b64852f03342c8846f033603f44db83071372281c50a820d052e2e944ff82c513a527fe56a93492b1926e607e8591137226da4e9c5fb141e156c2578bad0a46282a4dcc307019a19e42c8867f08de163c0cd80fd137208345908777163d26e6506825b142d26de5c988938eee2e52446c1dd081e274a2c8c0af16520d4c38380fd0faa16443f4cb5b06ae2e522c8c0af16520d4c38394d9064e1cec0cd8307269216445878f99154116461068a1f1371066e14a819a854b2d4c3bb8b5085471ddc59042978ab61ddc5d3419b852e0a2c0578b290bfe2c3c151824b054a0bac1838f3916b616445af944503362d62152c297054a2d9407e877716cd0a961518297161e0a2c0578b290bf61cec19386f11e7209b45af800b05ce121c3e68b5b25be2da2151c297051617ec5a08303054a0a8c5b18ac5251e2d7c3f48557278a2d823f4c3c316822c3c01886e104b2213444d8a2c852f03f414b87e905420a2ca918b530fdf0d7457c423d848e17fc2fe823c8fd30a5c15082af169d0a5e0578b29052e0a2c07e82ad048e512c3f48ad71e620d7455e47e98bfa180402092b688df19fc2fd867922a220a428a858c86a7091c2ff85fd0e761bc43664297855a1c1c14b82af15a50a5e0578b29008217f4300824700c600940618707052e0abc58242978e0e03f4157835d176908f639d907a84370d4c58040fd815e2ca439f80fd049608f41758307061644b414b924d05ca116c232801317262c0410d835386aa2d6a14bc0af165203f411e82eb0d020a5c1fc83f308de493214bc0af165203f411e82eb225a0c2c183889306a6100c5ad924d07520a5a1a9c5ff288a0d4c3ea8b64847b03f40578b29047a1ca6191805886a719043218a84847b03f40578b290e7e091c2ff85fd047a1c2c366826304ce1bd496b9017249908f607e80af16521cfc12385ff0bfa08f4366826304ce1bac3f48a42847b03f40578b2907861c0450c8441047a2d6c5878b6315120834018888d10223dc457d912d064e27fa11eca190e021be407e80590fd202bc5948247078617f4300832704b6099416e802500a608f402f83530e522c743c08b1e8e53083459743538c6e190c0f58641136e0d4c5668465085228142078b1303ba2b2211ec44115422b44543820d111222343f7881106a608f4394840b08ca298250cc7010fd203f40578b290c82190c958924d064e096c52e8aa115a208341aa8b0514320fcc2148a6095a30d545804aa186aa2bd2530ca05081e0d5457f4a5d96c627fe3c08b6491270d4c1aa8b028fd30a541578b628e532e2c58b8f73160503f60578b290e7e091c1bf80cd0fd20bac5308409069203f4449870b059627fc52e83ff015e2ca41e1844107521194550872916922c345a08b4b041a104c5024aa19096222c544835317162a1c58b4a8996b62c3c543c20d090129761bf80af1652091c53084090fd203341a488930e160bac24283c325622974394884d10222bdc1aa8f7116b608345874a6189161fa2503cb1f0ab62c623f4c0af16521cfc12386410c8644b43f48a07080a2984542c297084e116c9264a6181fa0dfc071830314bb2be41aa8b40940f117c92647e9815e2ca439f824706fe0ffc204924d07520a5c07e80e306060c1c5a440fd8bfe17f48c940e3859627fc52140af815e03f452e80e30fd20d2c1a7834d140e1f8c5ae4a07a00e281c58147e981fa038c1f582f105aa0dfc06683ef86860162071c0fd049229742ff85fd01c60fbc1f98a4b0e6e1fa2525c6790fb90fbe58a8a5d05e202d41e18b0d08121ca442288550f9a2c7ca7584450fc62c5a071c0fd14ba0bc41e183ef164a1ca4426881114960d2c1a7834d01c5292e17880b5071250b21f7c0cd015e03f41248a5d05aa0dfc2ff85fd0bf60fcc1f7825b04ce0d1439b917b0d9a1c2c492820d1432)))) (q (q (ReplayFast.packedGroup 6 0x2d327f8c1f3264641ac082811d0c662ac483a8efb1f331c645534f8da0462a427bfc38901ae55327b9ca29153a3ae47e689f71ee3196451f81b7222a025c08589aa9ecf23449f04f6181da425a796c57706913ae614989f69c13190c8244bf981ae0842581c0a316052fb6050912a961317840858a6313733cb488b465d8cba26e46fc8313188526e6187831118f119766488e09061a3ae2150cb0917f20a845f6407d8cba01f482741e7838e079a25fd173097d237e4dc88df137d3d5690285411dc53a7674e83c91a553cc6678924898df32541ea8c6e9dc7002400981009ca718e431d87109c7738f41ae8cb49baf375c71d82f50602357271dcd3505de34ca6ebcd391ac20bb46b94dcf895212ac2d880769b97373c71d8dcb05de0c246eb4dcb9bca0bf46e54e3b9b9e479c187935e9a07472c1364d0187621ea4a68879a93db27b44f54c7b924a006c0058697244a27243309126803b007497d4c638d3a4fe2630d1dd18c231fc1788e3e98c30c1c1778c608d731bd413782b904861ae49008f2312361eec2144c5d98ba0f641e48e5298bb340c1e28d0098a7318c6298c5d05e231ea62ecc531c760c1c62e4c5386120c2c1798c5299e3006c006810099cf33c46734edd87c2351a716c5fb2aa938ae00a8009036133fe3318cfe9bdf174c25785609b7302046b54c45a5e6311480f8d43060630c2622cd3529da3092288cc450a21361617091851a1b031c1184cff8d2e30e686c8c3899f334041e58d0c989f313c67f83c91c65313e1f083cb19f1306e7168c610616394260acc1505e20bfc6844c15982a0bcc60d4c399ab63fba56bc1870411144656b8c390622144261ccc3905f2313a68ac00d030e3e32678cbad05e633c2668c01b001a03e25e4d1c1042d2ee60058d14968f0f2c5a342e7a1a20b9a5dbc6eb1ec12ed637a918097630ae48084baf85f234225d6ccfd19ee0c146724ba986fe053c0a18c0e974f36e46d684fb1b652e8e3db8fbe9743178c58dc49516352e7e669835f19a12e762f1927d1dc52e6e3b98c2e86ef041416a83769643108c3858b209733427c9558236972b178c3c64b8b834e07925c3c7950fc9170e3b585c296d3006c9394b6796d2360c5b383d707b634dc9e58d8e96d30f1c1e583c50792367469c93cb19b12d9e6c183d919ad2d760958efe969b2d3469c83dd19b12d361eb83d9199d2d2e80483db07ae351a5a0c6830cfa0cc4a3e4b2185060a143df93cc940b34fc1e38d8688a336142288a05088a357a58dc10b03f6088c7ed92ac962f0ec43cd4b0d8eba1a649014b09854e0ab46f14b078d2a299a581c66521892bee341867d01e6179c0948589008605b257ccef706812bd63ce911a8d57205c40d8f2b11aa1aac10f4ad9a2ba437256bcc451bca38ac17b8c6a95a71c642f0878a95a31b64a5d893a959b1dd43be8d7c958706bca7f840085c70b948c682e3040e1a12550caa1156a290455ec1f308492a8646e88d110663c3c2fc905d147d2a260bf9491090e06c231ac6350922125c51b46358c6a28d2543cee11f592a16171937305c929c6892823894c31d5c2c74a5d8d2e4fd2516c7a311c9287e8268fb093af1274a7449c387e64e1a49dc6d9006a12ea405c0c302651b3e3678bdd1952050c6bc46cf8d9e051c0a78bc88d9f2f540a28ca0890b35e45ee814918590c76378833317e215d424240e98c96287c516864b02ba03a418e804d03da564218ec5fb02c205740ac867f0cf2163418e8485866620a479c82c30a5d0c7633c815902c219fc2c692a11652153c0ae813b063a3e7c3678485016a2ce459282f713ae1b541558edc8d9f121405a8ac3157e2b4c17b80e5101a3cdca2e83e307d22b2c3ec8ad8863b057456084850cf205640b0867f0b1a4a8459480b50a9e04ec367893b28ea13d4593805702c204ec59b8b25063a0a44405493b890a4a8459480b50a9e003c8bd8b2700ae2cdc592831d16720a44280880b81ca202c7bf40e9945a192c0b0815902ba24ec00780e9166e156459d92a113862ca47cf917b0d9f2c9c1b18b3c81d3192c51685fb22a203a418ecb2505ee0c4459492a1167503a60ac816102ba24ec02680270276297495086cf101a03a459b8b3b161608343ba8b2f167a0c7489646cf94ba05640b0815d1276009c2fd915102763cdc4018ac114c2134435986b51f320e4479886ce94c317ec8a8852f1f3e1b3e59386cf164924ee2fd893b28e9297609d815d0bf64544594816114ba2982367c0570522020c76e84f50d9e1342530c0b515822c9459d802901ca204c3fc940094bb02d42fd91512a1a50ac4e1800f004e13d47cf917b01ca20344018b2706c62b5c5a980570522020a521c2f705f62d22516c1610c962cdc3258a1f02b2058433f86790b1205742948ac1166a13f42ab8aa2943f056456f4a198d32163250bc081186235ac17b8d42942b1a548604a0f8d321622506d4b31859282e91281ae940f17749ea4a0588a2360a4ffc0092285275e8f480e493a709ec21549d1836633324dcc197031e27da492c00b225d2446a5690be920b194448848df832628a2464c6e90dce3fba3f7c68d1bdd1646a8d83f98d1a237a1adc70d12090cae81381e68647168c27942a39eb23fba0cdc069243d03f6300953e815f02bc07e819a852f0a5c3bb8783175d0a5e5dc877d1759) (q (ReplayFast.packedGroup 6 0x4bb62df913b23e918862648620a27744ec35352df809e14aa96ac5b300ed4b2e6cd8d4d06de328a95ac63d046149f633c92b487ff0ffc20052738f5a5562843c5d1210d49160509428a4730c44614520d8cf219fc2c751e98d0208e28f3c06f0851026604c8fd0a3bb068c89e51cb8392022c0f6513d89160994204513589164c1a7fac6991fe92e662c5858d098644d21ffd13d07fd01be325870d00dd133e34c8ef1099e161a3add24d07d61442365c1cb0f7e4d0424f9173046e2e6409480770d951b1e08786c68eab1d6c3aa51c38f524cd204dc1a301352a862e38aa08ecf1d9c35887fea38301dc9a98fff0ccd464e90882c8a2fb0af48b9c7bf093e4c328aeccd91b2618246ce50039976400c7125143893a080c23a512f8c863b82686cef725623432894c56b0af61a12892c1ad0809425635f9094a21345b409a48ed91da50021bdc10f0b9e0dec0a9878b04e601cca065097821e4a5a84ac6c50ee13e9609491289ae304a47d249818e3a1e2a03ec5c700f9165e3b585968d97456431c915f0142072c7ea9471033a42b49d08025082e0a4e0928070849b0a4c55a824d0bae195c91f88db103e35c436589ab071203640a88105021e2ac44c08a9d1ee312749044981838e195c91f88d110661a344c2898103f249b48db909500b2062c23b847b14fe3dc454887b7086a295c12d9423212e10227b8c49f213e0eb488446cb838e093432b923f119e22bc2eb89851302416454e8f711522217421a805914ae02841c886cb156204a411b823102d61a0c0ff92e109de43ee3f185b88d97071c126876b0d9655145534f71893e427c11b8761020a04a48fa8ab09ae3195c91f88db103e175c51f8b9d1ae226aa5cec097147d170e1c485c2852727dc1498b9d13ee2ad47e68f70973b2a7455a824d13ee3f2c46888331186016444e87ef14fe1a3487d81d3093e44944d5838901b208dc0828b9ca24b427c24f81d30f7e122c1d685d7130a26048928ab10a6a10f452b825b072210ac8669098a24b122c09491098ede1db411c8eef283e41fa87dc9f7156a3f2c4678f2b22ee28fa859c76b0b9e043c3c4859b02a21d1485950dda97236d22a3c5470e850e061c0810b0d55300e06c85d91806236c40f91f0a1a3199485fc0a3284d41d63898b02a0a748e41a048ad839207b2431c657247d2176070847d0e9a0b5c1c1831710ba218c44188ad10463f6a80fcd791b66405e3c08db09d73176c06c89b9821626e48f84e2f892e1aba65ec0d92911296e1398a5a93070384a04497f820a08da461c1f92419209e38c84b189ba0e24a2b424d945203761268aad1d72209c25880dc89cb1d7484f849f038e1efca65869901ea3f5465e902b046e3bdc856868309c912c60e3868d130226142588059093e427c93686570ec226ac82990ad205608dc351954b15f604144678aa722122ac2258c1f90882427c3b0849f0eba1a6434688dd119e234446a88af1066186c46189ab0bc60e24258878b0e323ef4553942503163e7410a84770fb9230e84f8761093e26144c081c729c2414c856902b046e2ac4aa581050b3a137455344e59432163caa58161202d03764138eb9049a2ab4272910d1522071c0fc868d088226044c2897f1306016493689ab1faa414c6c2849107060b5c4618a7f0cae1a8c46788d111aa220c419861b1fb6114c21a87c90f960e7c52b915f2a8a51c40c5819d154e086401287192666037406880530f161d2c3b490e891870b5c22083c3073a12347178e251c6e0ee40b094ae89cb09344138eb9155a407c4d58a91038e41d20e1c66f0f9643a40e184e5118541d6346843514ae1edc7f888d1106607e42489075042a062c2188a7f2846421484bcaa720f71e747df50758712195c3ae86991fe2235430d88d31152234441988cf10ca178c0fc868d08ee11ec3ee8a7f0f3a096c3e38fbf0e262a9ca1180a703160b3c1098273019a0d1c7dd82d51562043c1b9501fa03e2a42829c5dd0b962a9c80a8ab0a03f10d452b8b3129553fc634691c2904f407c1268eb920a62ab47f883c3221a072c0ec81f90d1a28fc02c926d11ba26ac4688833042e085406e818b26162a9c38c85dd092a237446988911152233c79586570d1a41ac94186330376140c3e386dd104d3fc67f88a7ea0a72ab41268a3f11ba233c7958455231626ac08e94e115613fc646e88d31152234441988cf1e56195c51f868d092a3fc280fc24d1522407c51f504fa9ee079280fd4c721d9405e4148342a0230b5c6dc4fe983f24f4275ccaad049a3ae44fb8fcb119e3cac8bb8a3f093e074c3f78a7f11aa186c3df868d08821f943b08fe9135649b42f183891f6608dc02c84b11dee04143ae848b04b65534804c0cd068d3fa61d681d3130a26042208fe900b2493416b842b0e163bc46dc4fe996624c827edc49126d109361268a289ee73fa47ed9244849b093454e4aa1823a441a126cf73049a2a827c6c0f726ad2a8682c8a3e94c3122488d424d9ee6093455643b581ea1d6c1a1424d9f1a40c44a3876111ba235430d821d14fe093423b8489154201640c583830872298452b424d94fe251c3b088dd11aa186c10e83b500b211fc1c18aa103160934530d42520de2a9a126c059070629fc52b83930e36093482943b594fe1a6424d911b1f7a0ecc1da8f230f6253f43798a612492) (ReplayFast.packedGroup 6 0x1c4c8af80a104e60fdaae8c5410bce517c9028f6090bb175c42e53019e66361417080c70fae4c02ae7c0d3140157360698a3aab9703c41a14c4585d6357446c8c44873f0bacae5417b873e05ea81ec67d2079572e6c28080ab8727ccae189f0ab93252c3b58ab2ab8f342473b86091d115716124824722862582addc8cf1e5656eaae0c5dd0b9657044f855c39fe21a8c4c885cb2b8340544fa4df38b961dac6f955bf9f660092adecccd01b956ee8bb8a00999b07e46664fe185d60e546ae462181ae2f220d4c1a90cc218820edc1291ae2191c11b40798bc201e44548891105a076c7f0475b8eb64522adcca73086e276aadbca9b21da2a3a8efc6b323bd56d63d18a289adb072c0d18d6ca0af180c0c89056826f1a7c0e087b7026e43b2ad9c1fb14414506550914123154ade9a092b72ab556c638c8a22ab5f268421a899aa08f196c82355ad871a035c6124d8194f610bc54646fd8dfa3602ad5cf610b1556a621b8a349147025c4e3407d8e3a228c03e55a783e628daad2c1dd17a926e606b89b8a42b1ad490a55a3887628caad0d12d24115136993944cab3f23ec3c64bbd828e05345de4c0b8296302aacec24d1451374e1b48dd2aa37175c4d34ffd836e196488a4eab8afa546a5ffc6e513aa1c047fe95808a0314045ff4caf83423d7a5f5ccb505ee32ba5e1cbeb17850ee60c283b897ff3acc5ff84ff1d552fce3cd8eee97d72fcc17b8beaa5ab12a425592d4ab371cec171430396922dbc1818ae8a27f0cf405c913eaaab55545b75599983231d43048c7e94872ca45218ae89bf337e463c82f71c7137d66fa8e3505ee31caacbc9931851565615c9216a00714ac3334e3b9c76400a64fc009193d0b9617582e49fcf19247f3547fa8fe015c9724f2589823c92933c0bd064a46c271bce3724ce31daac9c70129d93bf60308efca9ef01049c340f985d603e27cac67d1f29020e02b8082a15f010485785230be202aca7b9378ab23312c14d8bc2ab1b2f5c614814b1b294a8e7ac87af22a1415e46f89da9e7b19f482b4e21838e08e2709c5f126f217ca600ce211c6e0d8c75b4ab78bc22ada5fec541254514066008ead0a022ff265fce13197d387605a8f3c980313ec27e8c009c27384c659835f1969384e1b583651c2532fe65f8e1d06c238d275aceb51bee0c4463b46ff8db61bfc7c7c40f1f1d560e2ad8f3caad71cfc78e932705d128567a08a1510513a367468df707a2345a9b7c6eb10a50b2e165870b26dd556e48d8428aa97156c4f94131808e013c2c7406b8262552c03555598be2161a041c029010555560578ae88b4316842349284aa97019c0984b15972e2e343048b149c7738ec1a8834f1989551e27a84d4aa7f04ec0974f7985ee3de2a9bc73706420b8aa94c0b505fe039aa92c73f2a453de60198f78aa470c7c8d154f780be53da857c523215d03fe19e816501fd546e0b3833701fd545e28a8f40935f178c4d754fd8de20ccc5f84f3d806a3cf425d54f782be02aa857c701058a42baa79cfa7067d26be2eb85dd135d4536377914ca9df0e244cc54ed8b4e3c72a74c38714b1534637c86db1f1d53365578ab5095e2aa2a59d4b314410e661758398a99328842488a1ca98f0e244cb49b38ba626caa5dd4bb021604744d454bb9332043c51e54b385ae01627d3c73b0e82040c1744c35aa6e294a615c7410d0930466088c2b0c1230d2673cf330b0e163402484d70d6a3e9a5d7c097146d2eb66738bad05da2eba96ed2dd147552be4cc80d9147552ae0408d98a9370c0c69c52399b3248e469c4c27983e30d450b83d308be309aa44c181249151f653d84af14f151d606b80e1134d47366fe8c7d05ee38f256ccad9239903160628e2c9c2b38541af8e249e1717ec7854abd957a0932a37c431150551ae21b8a828133002412e8098a8cb04cc8b1522582fa4892a28c38728a1515e06c899e93a71f044e9544d92364e02a25c79d0f5e299412653cd84b6122c9e653578a82179c9029356a88b13d42f9542d88ae114c439946aa3db12249708eef29de0d2416e91eca5a31a642f390c125a2442a7b3cf670ee1370e0d18dc2a1fb06741d590fca8434aac04e8f1aa3070bac17682f11a72460c61443f787ee0b3a893d127069150660828cbc85b31f2c16c8456a81b03343898b0728415026070874d062d4fe63ea931ca7eb143c392519384b60e448c953d593ca12bc4f353d18ea63bbc8bf949aa79b2b0c8425397a8ca05ca1bdc76b06f5209e2e788269f1f0a447c751c58d06471290ccdcf243149ce24592729a03121c6804c37861630da9bfc16123f143861e490e0a60f0fb4983493b8ab624ea0abc1572999194e34886529ab7198c6ad53738c0651ba0edc65b03b54a6624d95249fc317847f04a638bc2298a8e2c67f2831438614d92989ce34714738814321c14da67bd852e821b0434a034f0b9dc23c2a1fdcfb107f63fda9afd0b90ee14d760c5930ea6b754444274379820a0de2464c8c90e494d5e7b0816e8313067c0c450b5838e42d2838c7c120e10cae0e38fd506554d4e2458eef20854cce1c894f2a64304a49f8530d82464fc2983c4591fd53f664d589e101b937163a193c90cf63f647fc4d5b834a37123aac69527921d546ad4f679ed63c5a5f2c76b289917e62fc8be5106618a47b352fb9f5e3c5a82fc10f20bd))) (q (ReplayFast.packedGroup 6 0xdcc520849507162acc2a085e7049e2a4c87681371082136c434910b0b661d841bc438b823a4502127c3ad01a226244c6848b090e15042f383f7240a4bcc7b0824f033a457a1b9c1c71b0a0dca0bbc0d113f2034423b848b00b2121c54f82d707060e7c55781f9074a05dc1fd8ab51a7a20c47959177071629021d2c059153e0b5c4d6839524864bccad6439f91865024430883682ef0344554848b00b2121c54f82d703f226244c68477073e290424a92eb216e06dc0bb883d0cd6469c55a8833110a085c55987af08a603348da83f6873f03442458059090e2a7c16b838ba6020dce3ea8db8849f0e4c3958e28844319946b640d181a20dcc80c8a290d1219341108997090e28842f186a3119e3cac12784551401093e068824e86eb043ca3d437381a226fc1108997090e28842f1838b2b764ab2127c48b00b208844cb838d090e0164a5993011fc10886068839f203228a4344864d090e2884245847707861a9446788d11e5621944418373140243b450e81cb0f7e28848768a1d03f624c449a8059296612541c1918b05b2114c22b8221020a0474088811707361f240dd8a2708520e94139887510ee0dd43fa87610ed24fc44738a230e961e8438b84b3049e1b8a1b9c39f2032034424580590d96331c1b9439f81a2573c1c5c0d1137e542c068848b090e427c92687d51442404402c40d181a21a342458059090e11dc1c5839f146e268c1f5c1f30c410e7e0fc80d107161a34245805908ee49b44cc839f22aa3b9c46788d111a63cac419889121da08544d0818b1f86199424a9229080a26921cfc38b01a22664245805921ea29d21c5c38b01a2121c5d7438b88ee122c02c80d103f20e7c80c838b07d61a341268ee7119e23444698f2b1066224487688c3042a2a340c581cb2616543c551849508090fae51d8a3f0bae4d521c5c39f2032153c06e8ee7119e3cac1c581f90d1a11dc4688833042a062c068848707d6199405194290c6a088c082811d1df656da1f5c477073e40642a780dd1dce233c79581f90d1a23444198215071643b4469889101a2121c1f586351516177420243eb88ee122c02c839f2032153c06e8ee7119e3cac0fc868d11a220cc10b821507161a6424380d104d6033446a861b11a622441d681cb0f7e4d041fb896d0d5210142478fbd205e0fac3b0924d20de30dc90344058e32193434684048d531aa455243f78d32517c96884ed1de10e2e0fc868d08ee0e7c80c854f01ba3b9c4688833042e033434c80d1071628f43ea945e8717172c0fc868d08ee40642a780dd1dce234441982150316235430d80d10916016424382d707061dac6f983f707161c4c33280a30bd628bc29786472845101683592830c660fb628186091f7d0e7e068848b00b20e7cae688c3106623447e588a2873f1a642a780d103f21a3423b88a31f96234446988332b7a08543d783fb0316272425680d3140e28e2068c3ed2032121c0688a9d0c9a1a34245805908ee0e7c4d180d70bc60e3498a86a327fe07c433988d111b620cc44e881f0422502c0aa818b153201cc34c810f15364d2481f439f890e071c2458059198e2a5c38c839f28ed034606881f907da4064346848b00b211dc7ec8ee7119e234444188331fd2230c10b8215134e03340c587d50fa21a640e390190916016423b839505ae1d6c4d08491086a114c4cd839b28463074202920304c6135a3adc48b090e1d6c84f40d187da1b2c06844a794de177454b43ed890e129c4f48fcb11aa186c4688833091601641c18b99152e0fb41ca930127f12e6621b906f21422a0a1f6c487173209347af83ed086e45245414b99890e25944b0848b00b211dc0c8843704222a0c06680e1075a45cc84f8a990e161f543eb85eb1731129e2458059090e129c1ca82d707064c046ae44a7894e07e43468477090e122c6738fcb11a220cc10a818b00b2230cade86970f5e272425688d3140f17744488a072501129e0fc868d08ee121c2458ce71f96234441982150316016446195bd0d2e1ebc7fc86391392129c7af88d50c3625ac55184cd1ae225b4552876b07162944799843715153cce31e863b093e3d3c9d183ab2b7d339e0fc868d00b20b5c1c188dd119e234446a88af1066186c461821713e6033434c8ce713e2047c85589f50e8a517a673d5c100b20e0c494892d0bd63eec4fa876b17de1d142c68f3d0b1614cc7998545098a4a5c7269113020a1f8c11c4a75a4da2642537c5cb0bae2a6c80a8a9890bb18e45374815a47e570a1fbc059070628e438c85dd215637cc3a2874d147a28ec2f385410d32339c860858714ea39221b9ca29144617dc34483830e3242ac6f9874d144e2894094854107ed034680c824d0bee1a342458059038e3f5466380d1025208c4341837307ef1a6c1c187190bba1a8485588d311aa1d3430d906f0ec216d42dc85e70c72136c54687b714dd0dce0ff8a8b12de25ac42e8aa31ae22bec9e340d189160164663896d233a233c46888d510ca220c419861b07ee034408fc3830ed641ba068c07703f21a34245805905ae071c7ea813b043a11dc547897912f625dc1c1843520de12447ed90ab14aa1da43b284530f921d2c8af947111c2103c0c5819d004a20541b9821900a6034408f43f7998e25b48ce88cf10ca122c02c82d715162a941c1843509221dac6f98a5106ea) (q (ReplayFast.packedGroup 6 0x70c12687af0d2e446c5468079236e147c54541c39f9623444198a6503221e74820911b2915041e0448437118608cc0fc8089095609343d780d122361fb434b85fb0cb22a342eb81c3020e29ba255cfcb11a23c3c44e883301a21a345328653228e10dc3ce80cd22362a342ab855314de096c1c887c321321d4c0c88a6d151629bc05282e900263f42083c25b072253ca044c1f91186034432b80891322041c3d786970fda446c4ca89f3038646dc06c8c2d03163d7c2f94107849a02244c8865703f21a34461823311ba234478788d3115212ac33891b7031a20cc06a88db103e278c49589272a1210d412d86fb010b0e2465e85d90212041c3f580848ce3278c3db865705d603444f9911b2a121e742f1843504b63efc87f860b0f8e062c8fe88771a8647fc3b987e31a8912ae04489910466195c0fc88c30eba54244f9825b236e062c11e40898cae08cc4f181f91186034421a89cd04b62cc41c889f30bae02244fb85fb0f5e1a5c3f694f303870334a6b93948113230c11989e30cae1a3429c88d3086a273459889f30722096c468889d119e1edc0fc869b0df627c4044868d118603442eb867121321f24457892b124e07e43a08fff13ea1dac8b390ef022a18c427184ab12ba1d143a48349038603340ca88f492bb1f2433888230aba037c25b81c28df729b44989080895706340bd40898112318c2998fff13e908ce119849f0f7e1f944f486fb1f96235430d896112ca0eb40e988c301a212ac21e8a4f04b6274c84293cd1dde011400594028df71e743d78a65153908ce24f81d30f7e532c3f281f9075a230c06886fb1f96512c46888d5223620cc787861b0956093411981910ca612b47eb902b046e3ecc3ee868123f21d644218eef22da1c0438481330c96017c801484392ea410449144ab81a2230c88d849f0f7e1f943b081d329960eb43f68745095625749a944ab8022543c903896e84671beca25849f03a61efca6587e5075a230c06884ab12ba3bbc83f8232895712ac8e046fb893e1efc3f2876103a6230c068868d0cae14e446a861b0df6264411b8d0d0bc642341c48105139a1e24aa6825b0e8a402237dc6570d1a14e446788af125a127c0e987bf29961f941d688c3156e1e743d687cd0f9e45b44fa86fb0f5e27da37dc6570d1a14e446988a911a23c3c46788af1256249c3f2876103f2230c2fb860f0c1606540c684ad15f627cc25b91670c4e210c877811502361f1c3e487cb0df52bee07a858f15a31a0c1194ab7925a127c3df87e50ec2074ca6583ad01a2446c4f98815047241fc777895d8e1645ca40ac105025247d44fa45d19e82449a29cc6a110291386926909e89bf1a3453684af0ba2420426f84e1031a157c3cf87a10a71230e46180d1093a23f2461c05912ba3f2c4688833118651ac23e805901a2333416b824d0fda23646b048c392ba512c7e588d50c36234441988c300b2074c3df909f22e64d043b0924d04f60e0c55b847d15a12ade4b280d107fe2adc2eb8a9895a3034434681f9199a0b5c10a824d1c4a062c3d782b50811257602c89e908fa339c53a48c39186257412a843714df10f4524495d91860954a8448c392ba0164461847d140f2a0c21a8a4e918754241c9805914de3f2c4688833140e230cade88d90fd92ade9a8878920a22a624aec49f07260164068895d156e11f45374ab781a20e4c4ae8059213e49345038a6f887a293a503c0d11f962344419868d03f2230cade8217042a1ebc066818b23c63ce44e4495d80b227a41c1847d05ae38944ae924d1cd10fe61fc925d28c5173608785cd0d1a3dfa4e7c261081117662ec925a92bb25748c28e2492bb397c1b88cba926b1b34817873f0e6e0d02498c79d0316102247ed3d72b42391a1bac38906e9193e327941a88c3034423048e781a249a243bc0d1267921d6068930883fb4b5490d417b83fa05ea434c13b156d21860ad913e81ff15f407f48479eaa327a41bc0d1254d1fd680c8cfe8fdb0344821475b81a254b23aac0d125511d2e06887ec880f0344203440381a2100a204c0d1081110060688400891b034424646e38b064532363c0d12ae51aa6068952e8cd703448c4462181a23d6a0e1c69d0385158635e8754899f0e2485944b192ba06aa245c6b51b89121e35984ce88af006c68a445381a2273a202c0d124dd0ffe06894de87f703441ff423d81a208f21fbc2ff29850e9607e92fa873f1a2c97643798bc212c218ec31d22a10dce1998b40862f156c56843158522540a127c389172904de06c856081a3034409b8a2a82ef15042f39205207e08040ff8afb004904de0688487153e122c02c8477049e26b41c68137155e0b5c1cf413789160164068817720322ad43488487153e093c4d68fe9106e218440d813708ee1a6402c89ad071a035c16b83170e8a0c5455985cf0d8d0c562a085e51df623f4860424f82ee04dc33280d12032121c54f848b00b2331c520824f155e230c4188f2b115e43b45498d6d217e4272127c0d102ee04dc6638a41090e2a7c0fc848b00b20b5c1c18495049e211c3b095c8849f041408e8efb156504de068817720322ad43488487153e122c02c8477026e26b406b8fe9106e21844d68059071a2a7c1ca82d7062a092c622413781a205dc554871920322ad432885f7090e2a7c245805908ee0b5c1c1839f155e) (ReplayFast.packedGroup 6 0x331c03dc08900f6069c126818b01a20234914868d0cae1a8c46888331e1e474c3ce860d043229b425187a111aa186c2fb81f90e32093c175911b134e25c40f8424f83f244340d9421983f22694928904100b2446c55141f18426033e067824e811b02241ca80a10d9603440e3808d0722096c209408d81120e540e38fd500f6069c126819d0346062c32b81f908821a3402c910d05c21a5435188d111aa20cc787861b133a08648e980cd0f3a1f145f6863901421aec0e38fd501a212cc4ba8025011a0b5ca56827d03e238e2259c6991ae21f7403b8745004a1e340929414872b0224346844101a201ec0c581a7049a50ec3958395033a068c25984e10f3a474c2838f0f0f6e23443508a8a89c3034488d85ad038e3f5429c9055204e009431c808d024a52b496b82830d0616e435f85ed11ce4e5c198816c896701648868393070639921cac6cb011101ee0449019049a17dc03d828b0d1a195c33892290d46234c45488d11e1e227446783c303f211040ec869b09c20e543ce91d3214a065439e925100b2096c37688772052006c00681ff0966208429987cf0d0912ce25187c90f9612cc38a87190e2e25a43589179108a153c06c8823248e17cc07d8c408967128c3e387b70f6a2554545843f0966220239ec68d134a2e8c4d0439581124064126807b0ce203448428409221a20a402c83950fd513860449019049a01ec335828b0d1a195c33892290d46235430d88db103e234478780d10882071c0ec849f213e0eb48a489d30ec21fc43ce87cf0f9a1eb41f991d3214a06540c684a3095a13843c5906f263e26944b4941f22da021439e85f10b0e2a8a270c49f06fe527c49a805909c2372a3f8c24d01120344842840900b20e5488692630fd70e0c730407b8d1a195c33892290d46235430d88d3112222a4068844101121caca1d9019049a1bec3f5879d0f8e1edca1a89a100f629223f5c7eb0be634847598ed50c12083476690a919191fae34c911b0fba54d483346fb838e127c3df909f1f7a10ac95582390cfa08043b080d10f161e1c1bf95350e8a1f741f98af88ce3034432b8089038e1a34365915f0e5650ec80c824d0d2a1a8c4698db1115222449b9879d0ce11a562dd896d025208dc11887e30d0616d2338c7c70c5e413ca1a45ad92b610d44a1453f8b7625b4a8781290a8216d40edc7e303b5129633281c7093e1efc84f842b267614fa1bcc78d0e620c5a127c69b07120de4127878b0e621d3c3b488eb094a1ac43e487f08a7f071ca12942103d514e6124824308010cae829834883671a3410a81b31fb10c8e0e38fd50e123d4c11881ff204e0cac9248e2b064605b228fc6a10bba1c74a6244ab92fa3fca209cfd11eca0b4c9d482c904fa08c40f8d3fb20fd070e3b98e7e811b415431c81c71faa0794149900c811302249b581c3011a074c24f909f1f9a40ac11b843b03e21a344c889e911ba11ec0f18a7511a227844fb8059106627cc98782170eba062c0668f3d0b4e487212ac4c10a59070e04495b9011202347e68a7703a6127c7d982371fae427c3df89db1f96234c4cf81c300f229e49d893810265070e4cf85e313b606bc53f81c320ae47e466e423388fe2fe20f1c1970d1a06cc98741d18a7e43a2046c08926d6074c24f87bf213e0744101904b02523dd40468e2d0e7a274c3b8408d811a427c3b081d10406412c082812903c63f2c4688f0f031e432412641e393ea23741cf88cf11a227cc4578f0f20ba27dc2fd86950d0a14cc94b41d1811a10ec84f87610f7e127c0e9808d0d1a27a40fc847b0cae14e446888d510663c3c30d905d13ee07444fa81290ede4e0411c89f10402177438c920720de085c6738ef70e8a0dfc0668cb91e420d0a0e8c08d0cae1a3429c88d11e1e41744fb869711aa186c46988911066233c457909f0ec2127c0e987bf2996172c0e88239042e033411989f32342403c0f189f0846724b4a2489f109ba1c648d441d1925a1d840e994cb020a20547ba859d13e644cc26e89f0811b0224adc8fcd011256e404489db1f96235430d894f12a6074c24f909f0ec2074453e81291dea08e434182011ffe3bdc53c85dd087a481c8378a450e8a0dfc1c1808d00b20974ae541d1811229dc044909f0ec2127c0e981d114f625fc1cf41d18112427c3b087bf093e074c4ed8fcb119e22bc4a789530386074489994491eea08e20e8c5cb14f213744bf859c8387153c7e588d110660934ade8a6508ee2bd488641078d3235c431f903e8113230c17583c301121104101810704aa12740e8944b14c212aca4585d708263dc411993d723f2070a209c107086e104a255d1c3093a080c06892ff23e612aa209c8c30112041c10180d125fe1274a258a611c8e0b7c16e89d7075e09540e891c312b62a34209824d095738b49a991c50f7a1dbc800441392b6034497f819114de29b41c89211151645fc16842339f962344787883312aa25644d08a91151a0e240c886531e06410465e84b9090607dc0fa81092295070ea5c84131aa5041e04488c301a224a449681071322391c7b891c327ae406c16e810500ce202c2d685a722da444c2438389197a27ca083c92d1252022410188c301a209544f1849d13ae391c0e883af05ba10d48c989cc811308cc044946b13d1022611988c303f2022408384371f96234c32c80d11342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8484f8a830862406453b410981aa000404289a31536209c54b80890cc600047f888d50c36236c40f88cf115e178c1c4876b021e054c82f859d0f1601cc54c84db0e260952067c1a7019d0356000808513463fc44688f0f113a195c4b2896312be5714044868d153a417453b80d50712047c54b80cf0316068c0ce860d247a3bec54c91b709723c0c65e867303ee07d4084940b04ee3e4208fc001010a268c06a83891fe223447878a9d20ba29dc06888d50c361a3483790ab0ec21d1484f8a830f6e3efc3ce87dd0cf61a6454c941926e90356000808513463fc44688f0f153a195c044868d1536035427a80cf031618347f888db103e233c45785e30712425c3b5810f0b9a14ec5f7831702a103560008a9b010a268c4138a96819f2594ae281c7094a508c503408580022594ae28089038e3f5448b868d0002195c25386a311aa186c46988a911a23c3c04489652b8a2a7482e8a7701a2331c3658a97150610d438c87b7149e1f1c5f6915f28e21e7431c818b033a29b40428a9920fe35c43a28a9b0ed6481a042c1c7122101ee0c694c0804703447c640018cae07e4044868d00f6033c08f808500461a8c4688833000211ec06a817713c2529a0bbc0cf023e435400040d58d1a41dc7d840018d1a195c044807b019e021401186a311a622a44688833023e00040fc81c7133e29cc93687b7086a016452280a701aa29ec8db818b1e2903564a7866503f23ec42608ff71ab6062c0cf879d04261f1c3ae940c810b047c067807b09ea000432b81f90112076412694331fe2078c46888db12a225345398833103e10d406a8177010a29ea0bbc07b0112000412680cf023e50cc0f18ff114e610d452280a711a23c3c419868d24da016433281f9038e07ac0c591d302ee085208fc0cf00f6000432b81f908820224346811f049a008c35188d1106606cca12818b261e267c8db8a7b1fee3e748a441b3819e07e40d9821908f6093c4f094a4849f10e44cd42198d1a195c044807b019e047c12680230d46235430d8001133e2914850908c83671a3432b808900f6033c08f824d00461a8c46a861b11a220cc33281c70bf6431c0008fb109823fdc0c58fa91e6a4c3c4cf8a4514fa1dac84640238bc607c47d88d5b033e008a08fc0cf00f6000432b81f90112180c08f926d1fe2178c0f1805911aa186c84f8761211a2914a12818b236e06cc87f8a7b02ef11dc57a411f819e00040f1899e819f01ec6638088811b175c2e5897922422aaa03dc0010cae07e4346808d24521a8c468883300f6047c067824d02ee062c34b943324da46dc987821500b245ac53984770eba1edc83d87dc82ef0224067824d038e40d2067c08d00f6047c38c868d0cae48a435188d311222344787889d106600040fc905d133e25444a680d5019e45ac06c84df0c9d033e046807b023e1a34000865724521a8c4688f0f20ba29cc3db8fbf0f421e744cf926d00b225344a885f70e32235430d883303f2153c88d8477019e085a08fc001294501ee3468657011a48a435188d11e1e20cc0008089038e01ec82e824d26ba40d203dc99f14f2235430d838900f502360008089011a0864050811f1b7a093208fc0890002023410c80a10cae071c3468603049e1a8c46788d111aa22bc787861b20ba254c4a7940f14f2457c0f6818b0c6e1834256947d0d3205dc53e84dd0ed6047c191d4931231093e04485bb12da543c2ee81290a8216d46b8896f12d618e419142198112071c7ea8219049a16b448b8957086a250210cc21911a23c3c82e949c811b0224000868d011a45648af86390cc6062c126824f2a1e43ac53c8a6d14f5093e32b84411ae225b435190eb11aa29e453e861b023e139402c408d811200040e3808d049a198c24f87bf2636532c93f408d8d1a0234350943c843314fc8ce408d91a22354787861b20ba291453c838700f7539484f4001811a022403d866509ea034432b81f90882071c0ec868d20320934127818b0346086414580a711ba06cc47288cf11a2235423e910d0f3a1e7c3d088af10663c3c30d825b226a14e4109860d094612b488d81f110863f7c38987230e420de447390290f7242e49fa864b17ba136c00091b702922aac3c6878b0ec60c5a000c91f134e26a400090ef0ec61d9a1bccfdf04b603441d693d122fa0caa10cc089049e062c80c824d011a01ec27a80d104320de4ad742198cae07e49368ff10bc646dc47288f521ca016446a879d0c36446c5298c350e3608621bcc089049e06740d1808d00f6195c220868d13361c6c01186a311aa186c37d40239242172c0f88023135204b477d4085a36e0634042424f872a02240e3807b28464064126808d0cca3c5403988dd11a2236c787881f2b5e49b402c83790e261c6c12785e301a2446c3ce90a5095a3cd452a81538712043c0a94379811a02240e3807b28460e5446e88d3115256bc936805911aa186c46d881f11a23c3c78a80732032093427a80d106f21e7488d838f049f093c529438f91ba236c40f8435071e176454643798bc6195c85287c70f6e2924846838f06f205521cac089038e01eca11866b072a1c6c4a184a4872b022403d808d21fa088499d866b0046237446a861b038e508c22086fa849f0e242ec40238b76178c2e581f1004626a4012812b1df508661bc908c83e3178ca8d408d8112) (ReplayFast.packedGroup 6 0xdfc3c2877c87db143428d864a86871d34557408d8f7e072c9a0406f8f7e072c9a080e30d2e17ec33193110f7e072c1a19381081a126c24f842700de524430e932f03c901be213840d0fc61efc0e583432702198c08c80e30bf60304063854b1fee0fb404691bb00de0e5c64e43ed8bf6198c98883430d2e04640718427018e10343f1854b0da214243df81cb0a32122c8dd8db51b620e5c1f6448b8bf6198c98883430d2e04640718427018e10343f180c1269a152c36885090f7e072c9c0932f02d9109e20687e309361efc0e583432702198c08c80e3102a1a5c2fd93111c5a1d042138f7b0a961b449979168811b023423fcaaf0b822aca213c0e30d2e072c331819f0c3a4cbc0f5440d8f7e0d0ca1781cb2702046407188150d2e17ec8178f670f7e0d0c0e59381205e038c80c86970ee20e947de43438cc6046440a90190d2e17ec98881cb084e13bca6984f306861f8c2d185a90d0a3ef4206818708fd10362fd86970d0a40640cf9491269a031c79d93bb0da21adc7e390190d2e163426587d50eba1fd402c926b081a37d423c8a1b221a29da206c3910bba2a5c24a8a3887232a7c24a8a408687109c0e581190bf6198c988881501c613bc279854d0d2e40dc0cf80252432152434280c70a961b4420686970232038c21381cb0bf6198c98888150f7e13bc279854d206e067c01285490d0a031c2a5818b0fca123c46487dd08ee0d0c3cd841707221c646558d5506c235a21c8caa9144617e451c4343902a17ec3319311084e13bca69811901c6072c3df84f30a9a40dc0cf8025269a1a5c2a48685018e152c3ee848d09161b4490c90190d9a4eec26586f70be60d0c1c891e68a971eac3d387cd0a961b322a6c8150bf6198c98884ef29a6038c34b81190b5e16942d58dff25160304a27861f14ba538c3d387cd29c21b34170874289e7427c24f8f531e3511fe79d861e884f17ec331931101c613cc3df8f0522d1104e3f1842687271a5c9f943299312000449941899c92388c1b08cc881eb091c8e340e381c617ec33181cb218d038e0c480f5072e038a0c4c1cb20321afc3e0827b0852533c0488815206e534c9dd40f581c61f0436086bf102a072c331901901ea0e4413d89d3248a104c21493bb21a64a6207ac88120321a5c0a986c30d82038c33185fb102a03d430f94e308fe1f3498884f1065221a450c802503120e4c3a0834688ff058c0f2447988fe11e451040f5833e220480c869702a61f0435988150396198c2fd88ad0eba153407a864b0fba1c2430c8b071085153640a86b30eba220480c869702a61f0436186c10396198c2fd854d0c960d1c27892e08ebb1a5c3e6875d09aa1b42456c39301c5220680c80e30cc617ec3e8861f110212241c9488183961afc9dd87c123cd21a6076880b8a8a2862209c7c10d7e10ac214845927750ca60b4894485cf0ca48d140e38396198c2fd870d01c61f040e5842b0d7e406421484592776202a071c7c10d7e1af440a81cb0cc640642fd84130fea1c342158429218e475432580e309e221a423282e690d31b0c36086630d2e17ec8f18dcb0dc618740cf9012882720542fd866303961f0432584f108261b0c36086bd10d20d241a080bd004a062493d48698bf6198c0e587c10c9613c438691d50d861b0480c869702a610a416880a110d222040cf92411e1522060e585fb0cc61f0432584f1218e1b0c36088150d2e1874a71856f2482061c34248698cc6072c2fd870d0f8210a44e984130d7e1af480c834508ca232c17441c3838639ec74187751d09070e0e1877f0ef23a1a0e1c1c31cf91df6769877d0f063b623c2c77b0f0a3b5a209c75d102a072c33186970bf6104c19687cd0da2431ca0944138f9a1d740e586630d2e17ec30f86d1218e104a2a6c6630bf6072c838854d0f821b0c36090c70c961a14a7184f1018e40ea421c6bd068e208e4a382e8902b1a5c0e5936290171f4430f47f184f64eaa3f5c7eb061e0c3461847eb983e0c4c6a147b985de304c3048c568f6b0c1c17d8cf70c12389a3b3d31d05de36e23b1c76306020c3c6be47639a6a0c246a1473d81022e9a38bcc2518520c0460f46fb8dd63c9a358c99324ae565a352c38713011a567878833228e548432946718c02073c1d591e680ef4c3403b85e91b9d193e2ee92068ba321a44d789b313611736085810f140516b636c958282a7198c0a9453f8d2241740cb8f088a7719443d1819725190f161e28e5489cb480417444e18bc622ec9564019a766006488444dfa87224c453644b98efe399225bc095272112ce04888ac854710240c0840082a7054c15144a78c72516a252c7091edd104e02685d087db1dec6bc43958aea3cb200fc36b1a95006e00f80130016006c1c742a18e360a821c7d4b727110de62c391c90b110ac61e48d3680f301e446942558cb206dc6c4424f8616398a10cd15b23310856a6286a483ef1c641f641f591a620b44688833119e3cac0f98191036e445caa0914683c71a644f741a383460794020803f081106ce77d90d082ef53fc2044153a79653dc0f2411f87be333a084c71b0561035625b87a12149033e33188c5013646aa044c3f5267500060449059000102160d189ce8003000404480d50bf6198c0848085152e139c067931128de29da042c001010a268c044838901aa3fc446a861b20de)) (q (ReplayFast.packedGroup 6 0x18849b34d8581da080497c4d7598be161a6b7ce5f18e60bc471a4bdb97b62a8e12180251302013c2c446179f8a42921cdc39b1a050bae175861694cb0bac5514a5d85d6299202cca5d00b1248e17589228a9b153402c43938726016204cc09900b100460088058914b229402c4a5594aa0162011c02300b10cae1958058872b0e5402c401b803601621c7c38f00b11f0e3e1805891fb0bac47e4bff85d62ffa6b6c2eb20c5273e4e780589ad30bacacd4d6585d64b9a6adc2eb25dd34be1759136935f26bc02c4993932601624c6c98d00b1346e89e80589a2b49cc02c4d13a3ba0162681d13500b133fe1758f4499e30bac68147fd85d61ff2673c2eb1e61338e1758cf0803b0bac00e484785d6211a66bc2eb1dc50ed61da8058950f0bac5434bb785d62eda5dac2eb1769334617591b086e70dcc02c42e385d60b8a5d8c2eb1761055e1758156999f538402c4b0d961a0162666c2eb19a1115e1758456950b0bac5424cc985d64bca134c2eb04d132e6992805899570bac9f54c9f85d655c2630c2eb1ed1275617589d497e30bac5f8419985d6066262fc2eb21b1114e175845298af426402c4c5385d654c2628c2eb24b1312617591808a0b0bac2824c4585d64632620c2eb272530e617591d896632cc402c4c3785d64eba60ec2eb27192fe617593c091b30bac46c4bf385d64eda4b1c96300b12fbe9ac805892bb257402c4ba785d63eaa5d1c2eb25d12e6617592f0972b0bac9264b8985d644b25b3c2eb1e5d235e17588d696ab0bac6284b4785d6492a5a0c2eb23092c8617591da960f0bac7d6470f85d61c3a57dc2eb1e71232e465805891e70bac4794935926a01623a9c75300b10cf619e805886670ccc02c425d84ba0162132c26500b109c61758270865f0cbc02c433986720162244c48900b10c96192805886630cc402c4335866a016219bc33700b10cb6196805881ef03dc02c4327864e016218dc31b00b10c861908058863f0c7c02c42df85be0162077c0ef00b1096e12d805884db0bac13642e185d60b82080c2eb02010d261a480588eb31d6402c425f84be0162133c26700b10cfe19f8058891b0bac24640eb81d60162078c0f100b10b7616e805895f3446c02c4617a26e1b1c30b8bb895eb427c24f81c71f9a47fc11b8129212a0efc7de4ab7aa660092176cb29156e0bbc1768b48956f2dbc17a8b449547526461c4a7587521002537cc25061230c23dcd15d18220bec6b28cd30c1235ba3dacc610f6a45723b1c76318220c1cae38313268d1ed63da87b9268d29968ed86f525ce0792530c0f312a922b64568dcd0796376a461c2f71185297612d86ec8ec73984acc830b1a363abc3048ec084af4b9412b43058ec6366469c83051ae503d639f86cc8023004407a4a55802249020f1c01103c5287e008923c819f0044067438f80220e3a503c0112ba127be00892b693c30044a2649cf80222fca4d9c0112ab526c60089562935f00448f6499d80224d5a4cac011223115860088560932700449a9498d80224cca4c2c0112169121e0088486930300447b0497f8022287a3ddc0110f7512c600884b092f3004490841238022048a4bac011283d25be008911291c70044471496d80224a624b5c011290125a600894b0880b004420243ff80220ffa4b2c01122651596008856492c700449dc495f80224e824aec01125c1246e008891a90eb004443a495b80224a2a4acc0111ed5255600890ac8a6300442984953802245fa4a7c01122d92516008904c92870044812427f802209fa49fc0111e3524de0088ef0926b004477746cd80221b32012c011004924c65b38b4b13be2d323faceb50fea0c3c1898c40925f163c0b38586925b0044ad5492b835606bc02693849253191c31e90ba924f37cc547459f8fca167c99b49239e5e0d1a48fc96d1552171c559411f823e24661ee8edc856324641ee82b09233335c1e38cce922f237c08fc11f19c52446211827b1641241e9149329135923ae4758b4716a923ae1e383df171123268ff8fcd077a450a461c3c707be31c245dcb7121622c42456c3df078e38ca440c331056a4bba421c02d052251fa40acdd9061a317a3face05061a323a3c2c7eb24711d9e3b383e107923a823b3cd2f0796344a3aec1e52106072c97a46c187c2493a30ccddb1c1e0bfc62445fd968a559457045af8c76191429685750a5d00fe01f8ec28b5702046d9408d929e023421d8928811b253c218808d12ad131e3df82450492127c0e9842c895f091c12193ad23c601621a0c3411b960162254ca6100b109ae359922e83eb004412391ae824f13bc093934282333e743ee4079861a3752008c011126e24fc000898c8023025c0fa89230022406408c8e72802307d434b8011125a25bc03c898c83eb24dc4c284a912ea1a644c68001127e09ac77388cf11a207d47958f0f125e429c4ad44a9930a1a44328898d0bae0004351893f11a2234c787889103ea16ac000893f03e6175c34886510bfa12a4887892f12de25942578719098d07d64c68001127e194449680d303ea248a2d5c83b12b516a69e18609120d16963b394aa8b47314c1a2c34500b1007e650801f1ae91536192833908d9152e19690de89e72a7454b84af1531132e0408d991ac2460c6b94347868e3a4c02c448b8fa247aa03cc079277d109e11081b2881b) (q (ReplayFast.packedGroup 6 0x2e6e1898b9a9adf3bb474b896e9ab72cd45858609167d351e189957e9a83359c6ca82f51a7d34de6a08c2f061a365a696cefd01512e6e5cd8c329a5334fc6d9830f1b292ea6321863f0c022ea2649c6390c7a01c2603cc8f05f6392a5f5cbeb180d161617a8b2481f355d407c85851dc1310e378804b04d901e66fc807905f6310a604cc931d7e0c347064b5197262bbc1868b50980f302460382f51819310e17a8c4298b731142348103988a040c170407980f2316a611c5a51a520c1c18082ef1a66473c6114d299aba0bec17a8c25239e34d21b9c3731a85349e5e982f5179d342e2df90c29a1323dc48088af1fda165c33486a09a0f1f147524ce78caa421a04cd4870131302ea42833e8b8f49ec1a044878b8e441a0dec6b7090d00ee01d9454824f091460540f5848e03d2045c08b024d05ee0de817a90c3011c43045118a220fba19fd1e3067d14e629c808c8cd719ac04646c984921e5c366437b87120dea2b0c6c90ac1309e613800689630234258407d8b8e01f265fc2c5215d115e300845688a714e42294487801e121a61ed42b22a242a41a4cc3d069132ee5948c05980a0bbc17e8b76980b2dbc1798b92936b03dc4da4bcb8b4633441a04ba980e200925a4c3f117f12d0e5a18b2917260be45a4414180be07d209fc13f028230140a68ca08283051c92a412182422f745d48141179526d612e83489193025c4da41218242232238bccbb0e2e0c1ca4d4cbb8e2e35cc1868d34981f061c201482f991e0c2463346ada20a162a1d1c00114110e8616382db82ba0e5a002c855105e0e841d180050d5a0b6a605c0b900d200925dec95908e52ea65de8ba917b92aee55d868497b72dd43424bbd97522ef207ac70101e92f0632b87c5266248fa47ec49d11f911e623c8a7708fa286a543c43115a12a165428a8685d70bacaba4ad19526000450e4463935a00044cb41ef88c607ba530ca611a6d2a1634b8ce6935326a4530c3df078e363a4d4cd47079634da4cecd95185a0c3469f439f823a0e7a4a8c1f30d1a001c23b8fc0929b2cb41e48b0a925b24b44a68e59079234224a6c94d0792342c3b98d06929b396c3b98e56925b24b43bb87811a520f2474d492d925a0f24693877b1a5924b674c877b1d3d23ae0e983b8815b13d40564141828e05045e04121828a0482464cc0f029e302a441c5750be521ce1c48990907703f447547b5806a3d8c304888f1026039c06ec0dd156915e62bc8f7c885b1efc216413f9af230b409f8ca883e317e40f889068bf3175c2ed89ac83e317e42b4894b03e117e6557894b0ad315a455985cf135915a62f185cb13510fae2eb85cb15550f4652085cb14790dce6a287751a7d0d965928b0b07a22cb2173c0d118921ad417341fb866a034404095230d6a31240fd4345886228d20fdc335000e0204158845f199106569c58428831b067c012400781a22a040688373068a06344cf800708ee0d94244868d07d506361b28001012e0d12003c56901a2286c53b81fb129a254423b84950fa2402c2fc88dd13b6062c467861f1e56220c12690a7264606340ca811702221ed4003836928591ed60688a77092a286c346848d03f6195c4a6895108ee042c08e81170222267c53e8ccf14f6175c91f80d322c220ec46788d111aa06ec44188330c36085c06f800710e651e41a793ef042a41d453c4569868a0dce000836581a2286a1a2c0d114650736016825082432ea4607813d18cd041e1a287e306e615a40e683651c8e04840008699020e310484a87b51b9a307400683bf22be23223dac7e306e6048400087b5046d23268a48d888f6b071c0e98d88839b07341a2456997122e5462290490c864cb21b9c7e3068a03441b98b890d322a121b9c0d10fc6090c1b2826112a90d961a287e306ca0484121950706e624b42d18ef51ab62674135437395f6000437887cd24c209b434c923500961ed45144365848601044aa429392de0a4c0124345868a09941b24345868a521c19994931eb20dcc2c581610a0b1f8c11a4345868a09741b2c2430fc625521a2c7e3220a1a64a49834501a23d642824345820e42541b291050d32524c12183451b9a373a1b2c49d095212246e541218d32048406887e30faa0734a4983650a0b163c341902b219e4daa1b2c7e30486013c4aa422989222a7a0e6c7e3020e425434c80d1091a080c0e68ef5209641241de8643228607be0f782e2839b2e2446441218486371484a86990fbe1f8c6c2838314c20d9409281210a0a2e246e689370e1607345688bdb257a058470a8d6e839b048409282430c8607340e381d312de08a44c080410d0a15a40ba950704c24daa1b2c699212a090c5428cbf0e161dc449b86b506c92a1639f8b951c122a121b2ccbf0e161dc42a1813104da0ad465d8e5f06ca38926c2c6990486441457c8dcb1b9a373c6c282370dea090c31e896f04ca48cc3d84dcf9dee1d04009800b04021a14321893e9b9b4ac44964dcb93ae0fcc7e74a619142391c28290490e7e190c54248a1914228aa496c125048629844aa91ff009e168c0b0892c9b8b179c09485411ae2481432387e3047219f46e241078a82179c9028699020e37161008bda8efb1b647c0449988e611c424c9294881b306c74482ff18d9070e0e1840d0f021df26dec5432521362650e89bf085e286a310c69904da) (ReplayFast.packedGroup 6 0x293a10dc24316d60cf493082ef056e086a057c6810da61b5c1f980d10ec611cc5948143015e0dfc2fd86410c862b9c5dd8add0f6a112412d8a9d1442293c0c88c39055e27a42148aed01264b223b1c1430da602bc36b86f5005618fc3208ba70ec62bbc1a9832729b2359415b8a4d93aa1c423b1c5ff0c7e18dc3b1852701ea1ddc57847638a461e0457641438da602bc1bf802b0d0219fc32186791e2a050c5d38bbb15ba2aec15681dd24ee2bbc184825b1399050e36986d70c6e18fc294852d015e0dfc068824302862ba43b18cbb22f6218471d476381a202bc574837f04b60cf48f2889282871a0436986d707e603442398b290c863c54057867f0cf20bbc12d814315ce2b7455d8449055a07744e541438da62ca4177826504b61b5c1f986431e2a090c3008641028602e409389b319dd050e36986d70c6e18fc296852907e6034459482ef0ec62ca4340847315ee2b0459681430892268a3b1c25b0486180431f864312ba056c90b80708daf1d8c36b8b3e8ec71d8c015863f0c6e4c4c198852d02c655d236bc763174e1b4c068802b09ea2c8c5888b710dae00e44478807149a32ecaba9261027633ac14580a502b62b1c9638afc96471b4c0688b23165d33ae12186010c7e18dc294852717461f62591c763174e2ca41778b22974f00ac9154b238ec61b4c526c0d10cf20cf43ee47d9811e25723b1c6d301a200ac121863f0c6e1f64296876316462e9c5728a4b22f649dc5268af0974f2eec2fd80af162208345144b238da6034431b863f0fb214b40158a4b05862e9c19947638c6e18fc3ec852d0dd61b4c0158cf10ec600ac36986370c7e1f6429686eb164622ec0688ceb162933c659188bb01a22c545798ceb94962ec6747833305f62ca2591c37f17611f6636987d929fa2c8c67588bb17632ec40578af299d717ec5144c39815e0abc14a8aed25b62b8a5ddc0d12aa92c8e36987d929fa03445918bb10bf609325d8c8bb015e1d8a3ecc6d30efb0344525476395ba182457546d38bf61b4c3ec9587176201043be8c39183a2cd40038763049a286a59acbbb166a2b741f08af28efb1b4c675872916521f543e895870ef9032e340867f0c02023c0af80cb004933ae2ff85fb19d61bd43d84ceb8da6561c5d88041005617ec52593a7014e0294ace8b1519e2286c53d905728ae2b72591cb2315e608345cb4bb199d618dc31f852d2b0e2ec467d4cebab0e1b4c67587d50e522ca43be86370c7e14b43758cd299d718dc31f852d0dd617fc2fd87b12b0e4d242fd8ceb19e2356c53f4cfb8c6e18fc29686eb2b0e1f64369802b0bfe17ec3da8b290f6249dc3b1959c99e30f6c1ec8b2299d717ec58a956f13ed339622c80fc976319043218bb11e2a12340ca936a97772c7c1f08bba966b0c2c58883e116f50f5656e8af307aa2b9a3ecc5fb0c0253e4369863f0c6e1f642968c53065e2c0618d833316522b6e27a85ad95be2cec59a8b2f161602d410685ac8fb30b0431f863728a6149c0b483968efb2b7c59d8b350ab61df2369d1cf0c7e18dc369852d0dd6312419c85fb0bfe1f62369d1cf005617fc2fd863f0c6e514c29381652aea0ce4369825f0fb31ec452546d38c7e18dca29852702ca00acaba91cf06724f7c5254589869e2c02015c5890bd600ac1b286d30056090c33f85ff0c7e19e431b858f183a2d1c020852d0ea2254a369c02b0b1217ac27a867f0c7e19e431b8adb0b1e1bc43ec852d1aca029c36947d981a21f6437887b516520d4c39d872119e12b6e068802b0b1217ac2be8adb17320b0c9338cba91272e4c4498b6e95b716242be804701a200ac2f582430c0218fc31b852d197e32ec05e8adb004932fe160839895b74e7c97b48f18f6a2ca244dcae515c60d5456d47b58f6a2ba41778ae48f6b0bec1788b6e8efb17ec56f8b35167e2c2c05a87b4805719fc33c802b220a163a015c2430c022954a93832516520cf42c485eb0a9e13d42fd8601292a1b4c59d8b3516162b0436c802b0976226c478877c8da72cd412185fb0c02010465f81ad16722c2c3698ce519d6499c1988b6b16522cac1a78af699d72cd42a7867f0cf2163c56f87d5064e2cbc594820d1c39339633f867906ca163c2c280d11839162633f863f0cf218dc2c385890a52149c5d1833c99a717ec8d64c0984c2012c02395890bf62b7c5858c09165e315610683d91435302646f80068b0b17ec31f863715be2cbc18982fb060e2cec5948b2b0de20c7495f92a115822bdc09e85850fb30b0c1cc458595822cd431f8637167214b427f89a486cb0d94023926719a6235c59486f1239e2bdc0688b2f05de2cac4408361164d0d965928585000e1b1c24683651616117c1f48081167e1f6459d4585981231542c28b2e98133024669d26701022cea62ad1c916510bd662a8dd1061a0bd2180c301060531566fa82fb05e930fe61f82f705f633aa61fccfb061a339217acdf518aa0bd461f430195ca0c045704815902a4732623c18702fe100a607c9590182256c6078208931f263c6164815902a0bec17a8c468e1f1c3c2da45a98b52336466982ef19a9363e59482ef16e535d660e8d7498471f4c7a88f8b0ebd132e61184ca9b1301340914c0996762c941878b2e84ff0eb413f477fa3fe287c29847798efe1de46044d079a0e3aa26c2c3f12775324664887c51929)))) (q (q (ReplayFast.packedGroup 6 0x2d5207fc331008e090c79f80bd119a2d0435a8bf1175102de98985fb000a20a43208643162a2e345be8b910dea4f4c4409349159655bc2148b5b09fe02be20789e480b71a04a91847280732d1c199402b82f22e4c17f8ae8800b001402785fb0bfe180401580d1000e317c24483bf03622532015c02b015e02dc00286f70bfe2bec0a182c301fe03d4449805b00722dda02dc30900b502de00285fb251e454437b82430bfe1904321815b220a1ec479183fd04b63c548f292fd0e0e10a467740af8056001402785fb22a2090c33f86010c7e19043218637015e14bc05b91051432295407784b70126270c4f78cee816f18fc31b852f000a17ec8a886f70cfe19e457d8bf1019603fc93387cd0b1902be01585fb000a454428b85770c8602bc1fe8f15016e2cbc5608b3915be2c2c159958e816f00142fd91510aee17ac2c240af800a18047b680050bf645442bb8b0b165e315456f402b949602dc01585fb000a18fc31b831d015e317c07f83a911b1050e31f85fb0c6e001418e8afb01fe1c841a940b780564e0c1f880b7028617ec0028643251e3c5412d8cee82b70c94193846e828700142fd80b70bfe45441218afb0e42078a07fc5fb165232ec26c87b4816f02dc05740cb8c7e18dc2f593e4816f00142fd915115f618fc33c86370fba13642ba852f014a1612057c5fb015e0012015c5fb000a454457c802b06fe00142fd9151019602dc02d830915d215dc3c18b8e8197001462f840315f600ac1bf804f0bf64544300863f0c6e13642ba87b516520d4c390852f014e06b202dc00515f60dfc02785fb22a21bdc12185ff0c0218dc65d80b715de15dc05e8025096e03d414b402b800a17ec31f863700b6032c62f802b063a03fc412402b800a016c0658afb0bf62dec5bb84d90f6a2ca41a987210055032e2fd80af95f2454202dc679207100e60028afb0e8a013c2fd91510dee090c2ff86010c6e32ec05b8ae50aee02f45b98025096e03d43ba8b7880571f145ba400580b61b4c01c83fd0cf203443ee8327165208fc12185ff126a1be4057825b07e20f0c0158b7b16e22dbc5b6879109461b7422484831112221c47080050e6a102caae92d716f100ae34086d300720fc4068805b07fa19e43ee832708e62ca419e8243015e096c025802b0416032c15782ad052a2b145ad8ae316b22d7c5b1852302b5032e320864308522ca433f80cb22f6050c6778523014645bc2b48b36819718fc31b852d0a4e032c4cd8c351412036459c87c515e5082e34086d300720fc4068805b07fa19e43ee832708e62ca412185ff126a096c383870b16722cbc3bd953d1539056e5b084490aae2a620a1c0d1148e050c34080d105aa11cc2248a4f1506557420782ad1589050e5b689b716b102be369805b00720ff4068867906661f7202dc6d300720fc41fe863f0c6e016c07f852d29fa02ba07fc6eb08a502be369803907fa1df202dc05b00721b4c06880af188602dc5748aef06122b92057c6410c6e1b4c01c80af0c7e14b4068805b0f6a2ca4025802b0c02098c9cf82b703ea226c05b8a4d06a502de05b853716dd02de183831316ed02be01c804b0bf6180432186eb04da55140d6405b8072012c36980d10056090c31f863700b602bc65d9319017a33ac0ad8165175214b415c8b98815f00ac31f8637262614b429381652ae9016e01c863f0c6e310c02d82c329fa14b202dc03918861b4c068824300b62dbc057917b05721fa2057c63f0c6e14b407f852680b700ac31f863700b614b4293816526321f6a02dc039188600ac121863f0c6e2e8c8bd82b90a5249dc4308b2905de2de45ab836f15f900e636980d10d0218fc32186370dae0fcc05780390a5a3c540a1805b174e4c4c05b405b8286016c05786d301a200ac1058ae50f6a0c4c594927716ed082e0a1805b0dae1bd40158adf06262ec459d417985fa0bec57741438da60344597405b8da602bc068805b16de0cc4580405b8da6096c36b864300723c5405783f301a21a0402d8ba7273602de594847316da559c22489e880b7190c01c8f15015e00ac02d831b064e2c445b88b7715ca559c2ad820d1381016e34086d301a21b5c32180391e2a02bc1f98b2908e6016c1998ada80b72c445b68ae52ace112410689bc807302bc36986d707e60344340803929fa2c445b78b6d00b60c9c19e8b2908e62b9402ec449041a288202dc6d7015e00e4a7e86f5005618fc3208d6517460adc5ab89d516f21c441a98363165100e605786d70dea1b4c068803917e22dbc5bb8cbb06262e9c5724039815e1b4c36b86f501a200ac27a814300722ca418d8ba716222dc45bb8ae5041a156c512403989ea1b4c06886d70dea02bc12d814307e60f0c12186810bea08fc16a847304364e6c5b58b1115722dc45b68b7715fa05e401c84a308921b6405b94eb10ae21c444b827704820e9c25e84bb00ba016c20887930c0e18142a886770416288210dc0d115b5051e36c855b07ee24ea0a1cb6f06624afc2d68b28815f1b4c36b83f301a2090c340860106fe050c3b18b2908e602bc5b5821b180a096c3ec8ac70a4616243698b2907e600ac1c2844916fe2e1457f8b810aaa051c4d343858da60344594837f180a096c34083f308e6293c1c289a2958f090c5b5858904862dac563834f16092b1e563834f15fd2b1e2248a9d855e) (q (ReplayFast.packedGroup 6 0x14446668488808b1ba437386e50dd61adc35a83df05120f1c20887232a761f5c368800701a23b7c5dc8335290e123417284751f6e22b454480451876230c1e58618866b03445dc8459240634bc19a44598be61744502800688230f1c8a28006878f1b9c1ef86e90fae1b4406882890d661efc81781cb08560af49f492c10e5638ac78a42898512126c1ef828903961efc35b80d1078e0b1c15e8429277607921e3c1cb0e5640b41cb428985120e14250428989e6034435b86eb0dce12ec715800708b611644568411000e1bac22c86e714c20f1c35987e31c220a241b18dc889e70f7c37486e70cc64e1225dc00701a233cc1dd8ce887bf034400386e70dd6047c49281af0dd21b941ef84bb091a02049c2845b16ce12f631d87e48977034400386e70dd6047c4ff81af2a561ba437386b701a24dac9c2848927764eaa1efcdc107be350a0cac0d1011a25240ca86cd0c861182237c46f1a220f8c6f6446f879e0f34676445383e614ea219d0cb08b24cda217ca7d0b9e267a208c3cb14c1103667c83e1079239721eac40d07c2305467b42f387c20f2463842f18fa2001c17883d5182a0bcc6378459069a32121eac7d105e2001c60d83e118250bc600382f106160f521fec00708ee2af21fbc007148228047888a3e87ab39441f08cfd176e393a1d3c0c71e3d038e3d587a701c61b321d1d19f000d0e16543800683df116c22f81ee86cb451c4fc421381ae08cc10981f31465003e124800f004244921a9c4f71e0e451a18ece3f05ee31fa181c48f205e18d217ac2f51be90c067208bf509fe390a17fc02d25c64a9214bc243048e0d0213bcc8719061dcc64242698b9e178455242639322098c4d6899708c62664805848f0876267ca25843d086e266c4d0887514e9098e4cb89a3135a264423190f5133109061d68934847f010496f40dba8ea036a118c0e30f61086e5e78bd7061e2f8206dc99701b62892105c67b0e8507ee023862083272bec2c54179874629620adc29d05662f9a0a1c0a7059d03fe0b39574816f0c041818307061a2d1202ec5c700b71cfc39b8340805700ac002805b0bf63e6459c405b8586001439540398586541a015c05b005653f406880390de20ccc604827080b7017405b802b0de2220419986810c82190c02d88f308520d946fd84a10c6a2cca02dc05b0bf600144148d5a816f00ac1998585005618dc31f86410c8603a4a7e86810462016c9a480fe80bb00aca7e805b26920ccc3408643016e017495082310b0a03fe56f8b0b15822cbc10681dd119102de01594fd00b60ccc37885fb000a20a41218681008e473c4408c61175202f423983f31ab5017602d802b066617ec002882916521f3458a82fb15d602dc56e405b805653f42fd8601009656240d6402b8bf61804015805b005619e402e80ff07e61f7207fc5fb00ba292c37a91ac80bb017401585fb000a20a42ff86010c82190c068832f03f61d6c67283bd165210ac17f82b515d62b7462880b78c122bca02ec02b0bf6001441485ff00ba223437a8d18815f2ed4198405d8bf6180402dc04b07e206c2015cb3b0cf2016c02e82b51e7e2ca40a180af1e7e2ca415a814300561a04239867f0cf217ec00288290b1e056c05b80ff15d5056e0029345282102de2fd800510524d2405b815b171a55bca2c415b82f2056c5bf41798e661b6401a855b2a52544440940b78bf600144148179041a2c6405b8b1282f34d245c6956f2a95050e003832f04d2277417f83d480bb17ec300805d0096050c06881b08287017433c87dd009617ec30083fd036102be9e587dc80bb19fc33c85fb000a20a402d858f0d0202bc3548a4b0dea4afc594847302862bac5c68b1900ba2dfa0adc4491441050e3208643085203fc2ad814316fa2d6c2078a8c828719043218429144a08345468b0f081e2c4a07fc5fb15d22b9c05bc44909e502be33f86790bf60014414805b0b1e1a049a480af06360cbc5948473016e2bac5748add15ce2aec22481dd13d902de02d867f0cf217ec00288290b1e02bc1978a4b0d020c6c2398b290c82190c21480b701fe2c640ee8ace81ff156c07f825b1b0103fe546843314a502de33c93490cfe17ec00288290b1e02dc4ed825b2a962e345bf8acf16be112414d89ca816f1bd42fd85ff07861ec2057d3490c82190c21480af01a2001c62980b7085e050c07f8ae682870f242078b0e81ff17ec002882916fe2b245c1855b09fe27ea05bc5fb000a20a405b80ff03260f249ea8b7e81ff17ec002882916322c7455f855b09fe2a5205bc5fb000a20a45758add03264f52057d3490c82190c21486810cfe19e405780b7081e03fcab7831315ba077455d40ff8bf6001441489bb13ce4f540708aea816f2df41898ae6815f2d6c1898ae280b7090c3408047066202dc02d8143015e07ec2398f3f017a31845d440af816e016c0a19349262617ec00288290c82190c5d28b1f170a22345d98ad50dea13fc0ee8881085202bc5b2405b8662011c12186810c0218fc32186c708e6016c79f80bd0d6a00945f88c6100e102de19880ff165202dc3638b2102b60bf45cb833101fe2ca417e9313101d056e9898824816f03fc59483312626011c2fd80051052050c9a4815b174a2c7c5c2888d17662b5464f84ff03ba02dc22489ea82b70cc40fd82fd016d050e19893d30806) (ReplayFast.packedGroup 6 0x163c586945f0a863a7419a933713a61b321d1c18b000e0be40cb919e85f31f4430f959c85cf56d400341ef832e0932040c48d01020be43ea87d103de0b9c0158b2485cf001c06885fd2b0e2cd20f7c3b50fae07ba040c48d0fae0e8c17c808105ce2c940f742e787460b9c04043c7802a483c8b143b581020e8a17cc3a305f21f5424683c707460be43ea8db9076a12343eb87d10496001c67486c703dd0f1e22f8db8876b12341d1831104961f543e88c2687470e8c3ea87d70fa2001c0688dc11676350c1f483d319c2362c1e38a171dc252241da8b07091a18447c143c788be12321dac0d129121b447c343a38faa1f5c3e88dc101a2317c00383e1079633846c5804b030220021a2c77b1d950cd61d18335074601bc003809706890e8e1d182890746001c5158a2914021e8c4728ee70316233c457843108722874504849b284a123451183b715420e966678a268747127c1c2433581a202344c242f387be001a175c9bf000227e20d2c1a503f2569a0d2d5b3140106360d2818c832b1e8c48240459f5e0ba2014c49f078d007e3e883b501a206549c182eb05e63b7c7f5845f09121afc0c087d5003e01140688725074a00a428894891f062a12014c0d1074a3ddc21982bd00510bce00f841085d70ed40ca80d1003e0bac7f5841085d7007c3ea82eb076906563ea83b5003e065417982eb8912117c428800701a210b4175851085e7007c3eb83b5066a0bcc1ea83a30792060420843c9aa8a0f22179c04524620bca178cee105e10bce00f83b501a20bca1e4c0d1079210421eac0d1074a10421e4c3a514150cd600f83b501a23ddc179d3bb08210bc61d383ee832b0f243eb87d5076a007c02280d1011a001c3df82f10912117c4a389490e02065436682bd08c20cd421642f181a21234178948705e61044a438f87277624949ce83ee85e71efc06880a103960b2438384170e4a0bcca1283a508c24d7a1e4c3b5008a0344a8281cb10a61cac7bb894727764c2a1dcc17f24910ed63e8801f07690e963328661035d0e8e0c280d108220ee40e5892a866b1b1c28842f1800e034441d41d59482175c51d4029a64e139c2f4808d007e06ac0458024803f007c01482f101a251cc0068f7709120efa02bc5f1200a17ca00fc3a30fc61f7c06882f104ba0ae401483390faa514c37d87d10fae122400f81d50856552402b41d5811a18f432383b91236072c29492271016454200fc04501a202341d1870100520bc424487d7074a1b3437d80050fa21f8c3ef825d05720cbca2993f50a2a06141dc88eb1236072c0ea94db066a167c34280c1131a531c00f43a381a20bc412e8029008a122407e87d705e61f841d183d527ea143c35f8d85077e0f240c3944709a90f5620c83b887930bc401484890fa227241d180d105e61f8407e9453008a4a4c9fa850f23aa079433343b7944628a48798a2487470bc4014848901a20ae4197833928a601141d19173193a0edc1df81752a290ede01480d105e21224179804528a61ca419c832f05721f443f083a3083245cc07e825d0d7e0edc39285190792536c03781b087930cd40ba94c71fe50e8e068848905e64c1c1dd83b90d7e1c9402bcf1500ad0bce3f2902f0fed015e068936a80530344014804b28e60ae402b94db02fa0344113936a80af0344014804b28e60ae40c582f300ae0e8a179c1cb044f1efc2144057800e3f4c0038477000200c632b8227068900a6003802922922a1a014c007086200c432b800705e21f543e8876706720bcc3eb802900ae2894a8c923f0ab628a446887a31e1e50c202bc02905e21f448658a1d0f7e1f5c0038d9f06721f5439480d1011a0ae412e842313664eac3f185451ff64f242c78953105100a601880d105e21f4401487d7000e11dc0fc87ef066a10947ac824d2a32187c7fc8f250fe2278a018c0d10fa21f5c0038a2b14820cd41fe84311eb254647fc8a930fe23c92014c3390faa1ca400382f30ece313c05a94eb10ae216442d8855100620443fc8031000e1f543b38729189e1ccc19c82f3016a0cbc0689453081a00a41e58f571a1e3d6415c8cf480532f34014814901ca153c2ac855b1a4a545c68f4031800e1ca4627833905e602d43ea8767065e0344a298809006210341f083c917f63a54156814903ba3d6403f82b900ae386a178c045000e0344629848d176e09c462487d10faa002c17892c507ed0bc63e8800705e20f52216c6c117590fde3b382f306161032179c2f3182d0ed64d48006808b0114216433593920a261fe83f6808b011437386e50dd61adc00382891352034419a93ba85130ed414480450dca1bac35b800701a201bc126869120ba10e478788d107fa116c22c914888b7290451786a10e4628e222cd3bb2912117c288442d8dce1bac208c11f000d0ed600383b507bf10ec4df43b58512011435b86b501a2023400387bf076a254c6cf43b5945601bc5148689000e1e8c37386eb0d6e1acc3958a230d421a3c7df85dd11a6289431790eb1122411c0c5807319d20f741648de90eaa0e0ca6387e5076a333c78e43c783a610b219ac45f1f0e1442144c6e70dd61adc068800705123b7c4d44289800e1adc06886b5011a0a244a9914485131bac37386b701a2001c67483bb077a0a2437489c9008a00543959045122d0a2602286eb0dca001c3738ce908be))) (q (ReplayFast.packedGroup 6 0x2d34071ca1b13b6267c53c83f91501021e0038203093102060039105068e03dc0c08081010e02340d88f8528da046425482031b7a11cc07189de8233001c043910501020d1c0c080f703623e14113828b0976046400083ca8233001c34c9105023212ec301854f153e28ac23d806f15f22b447b6839d1d1612fc6f541ad92861f92097c24d0d22141a043c007010206040c59105068e03dc0779493019a14dc3ce87af0f5a1ea41fa89d7010e29540978569035a2a7c55a8a2b03f21a443288f0907f506b600090ff145104be096894f26f1021e00b8989000223940434081800e2be40039105068e0604097949301ee0d040d6808103620e5c07781948a23001c247846d0c6912364cf8907150228cc53991f1092e042c38f4081800e44141a380f7030206b40978a55292603bc34c83c30f5a1ea41fa952729e2089c25980910c6e18e44af80811e520b3c38586cd0a860f84aac4081800e44141458347292603bc2468e132a3a0b3c77986f90a2211042a380811a662f4c6b58d5f0dfe35222a3cdbf1a8a36346ac8be30db63e3a040c51d010214ee01d94f51b591476003884b06c6222c2418d4c8a231a641f7448d800e3e548858473091904be0039105068e060409785bb1312023400b818b01ee03bc28e81a70a6e1e7487f85108a6f001c57c451d800e03dc0d68af88a230934043412fa20a001c00b8347292603bc09789890a2217742b485e31df62692288c2450b02359a279c0071261089e0039105068e524c1cb83408303001c0bf818108e605f43008015220a0d1c0779493068236f457c9005225213cc9598226891b18d4250891f1b41089e1138007072e14442468569140a36546b38d87089229da288c4a12459089e1138635094232946b183611a9d13ce00a94648977286c0008a80835b17240d644b982fa06b447181e10d751236122827b12e9122628e872a88ef00ac6b44229a99200041148ad088eb001c385920b29da0d1a237c04718c111a6116846918551186622916e870b13d4a78438197320c921b2c6e70d9108ce7a0915102263dba0b2c00702ca4a6c1a44213800e36620efc007070a3b020a2d059028906de03789aa828b001c13188fd028a084c520414584c605144fc85e3028a27e434681f304c6035c1c0414584c6035c237865f028a062c0c8818f156a2a0434b87ed0f5e11820a2c46f04c605144dc8262828b07cc06b814506ca08cc8208ab515022abc3d78ff7265105160db8831106a3cac4169117028a077a237c25504c511867af8623272a241c4418c2c84271a344e388dd11a220cc1098c372b51084e519818f04250f366f083cd1ca9117e0ac81631925116e003846f1d1910fead28cd4881f077420790e110fa10fa22cc0071b2d086e003821b17ae33fc693438b94822aa4559838b153d10ce00385a4885b001c6eb442b83923bf40f54411800e1e12187c00716a20c3c1898ae0860b001c182440d800e55f216bc2d706010ff6331921311c50fde2a1892e87df545409a8209207d0f863b6854687ab25bc9954045818e01121e9ca25123a28a21e4c94f21990ede01c8332822718ec08943b5988a040c102868485fb38dc603831305fa31621d1c7311c990e16735830b18fd04963d387ab0d9902e605c88d7024a00921a2c3450f0612e21a2ceb30f02398a07cc04701f10ce65668d78866b0cd419c830705f6357219cd5791ae50cd6abb8c24865f2b7c5958307165d0bce1798d991afa0c1c61842f385e60c4c53742f39ae60c2c61442f187e253ea173cb29162a0bbc45d42898ada15d44378e2d000a28c20f7c0070e2d06560c686630965056e737815b0f021ddc764415b868a3b1a068cef70fc902061b18d3080632e7c66d401fa4e20aa40ad400781a20204018832f09121f4400f8007150e10ec21c82eb02f201bc0f78001049a065454f41ef800e0b9c1e4818b07ba5094ad88e0a81a30a2417982890102122400381ef01a202041448031065e1f4419c83348513001c1788289148210c41fe806f15250a26178808109121f4423b82890c3e062c8de838485e3001c040919f00620cbc3e883a2806302043e8800700621ca417883b705e50e8e03783c90673062c20842f185e20ce41d182ea85e3020401887290fa2104404080310e521f5c3ea82890bf60bc424494910e8238b21c2c0071482519c51b42f983a60be219cc031010212240e3838505f3127c84f92b1046d00c601883b5067203341e983d5000e11dc8a982f90316084441988d111ba3f4a1e9c0cd000e11dc0009153156a01bc543433981020ed401883390fa2001c1dbd19f00de24641e443b580620334040848908ee0bcc0f780010d1a06945e441efa7ba001a068c7ef076d00c60f787d501020fbc3e8801f000e03441da83d300620f84037824d07fa1e8c52093d929f645221f0cfd3000d00c60038477000200c400083d580de0a221e9c00707920f2e037919e879328ac51482e711c90ed61da82f2876f254451b43b583de001c21d8334874710ec003433588ee0bac4e391bd13f107be3ea808107de12243eb87d1000e062c0f788df2a32153c179818f05d6271c4f489f9250e034c2c8899083df1f5404083ef0fa2062c30f8007074607bc04087d10c3e072c3ea87d701a2023400f800705ce10e4504825f284a20a451183b70e32) (q (ReplayFast.packedGroup 6 0x331227ec0071b3513c60038dfc868f001c1a344cb800e34e21a0c007068112fe0038c188973001c68e44b1800e336224cc0071b0512360038b8e8917001c6c84479800e345a239c007165d11c6003847088db001c7594457800e3af2217c0071b3910ae0038ddc880f001c73143f9800e30a21f7c00719650f760038d4c8797001c6b943c7800e2f5a1d4c00719850e8e0038c0c86e7001c239430b800e11b213ec0071c79093e0038cb4848b001c6b041db800e38fa071c00719450206183830b042500ee01d80070102093c63b4081862620ba01dc2131cfa0c1c647400f81c61d5c00c8017044e1f3401d80810afa160c07980ed048a076c7fb852b0146023c007802483b7001c00b801901c61d5c3e68081048a089c2be81db1a8209f44c08367908e247a122c601048a308a13ec989012e177451c41db8afa06b448f81db1f49046630081ff184501c65548001144500ee07187cd044e006400b803b00e21c049fd958117fe0a8c29c84090a82139c9328d891fe901c6003803b01c61f3411387510032005c03893fb129614e42008937080a09f41d8881502321dac17aca2700022aca038c017007601c4a83427d8bd63e8c3ab80f301da058c0ac827d1752308a038c7050d861afc071803b1f461f34113875100321a644a982c7054610240408583130200240ac845f00e23fbc25c427d8f9a03cc29c82450b063fdc13e9495047909160bf824484fb25a40ce824588ae101a118c00108fa2eba08cc0070231089e003801710a2375a10dc54126f908160038d94835b001c6a04127800e0cfc2be834081c7001ca1b8016807710b400b40198032005c00384ca803302040038019002e541c01d80a101c650da08cc4a10c6a0bd2071c019007603cc07681e52b1212c40bf8f8a807700ec9b540818042005a01dc0070032005ca83828b02760084a1b80ed02c603cc0b381590b06086c4b68d4108f234e46518d930f9a00b402a86e109fa2d2c12b4021800e1ac200cc851002f001c00b8019010244141a39493068200ec08c8021075601641cb4021800e44141a383410102006400b8af900761eb4a4980f70232180401080e301de1a643768ad7225240fc6de89430fca18d42b494b8823303dc07794930232091452a887704f20e5a08cc66b10ee043648d956081c747fc07191ff048a049c29840e3a2e621da01dc00715f2005c00c808101c647fc01d84ba81c7001c00c8081220a0d1ca498b4d133e29dc5408ba11465022621e89be80d71acc35f823080bf524c1cb40378e624d6a00bc00700320204882834729260d0434c854f006e0f0c00b849f0fc60e5c14586ed10ee40a40ff90050d0a44a4a4b856f0ad2017c64c8ccb196e32c447688c680bf380402f8dd31c0d017e129884f0ff2017c72583691dad017ea0083a30e9d005e0038699220a006401b834701de524c03587e307c22be43d68089277a017c7a183ef002e128497e8b2516762c9c560840b29a1022634c915714d213b4104802112e901ae0039105003200dc1a08347034a1f8c247837f2926033488281f10fda01ac04489ad132e52ec4b34089891e52eca03406b86fe26645008a41147e1a44a5d954c806f001c040910506820d1c01b806a810f28dc23d8a0080d7524c0668007091e0dfc3f18af90f3a2d3450d80e314662a040f8894b0cae45843468a790c663efa01bc019010200da01dcf3b091500de003849f09762be4a34848a8033001c25480870f5e11040409105068e03dc2a7866b0dda0ebc1d48a5500d6006437680371a6635141b38d3a806f0f0c086803b006e0a2c1478cef03ca0224031901d1aa1043600381ac8033001c8828341010e020468084a90f5a19ac035810d08e2080c1a383c30882524c2a78019072e0a2c08c8037035b212c427888b0ff2120c10994011ac10466a5d8c9a806f0944a7a803719c104364a793c9035901ae0039105068e020433580870dda0ebc52a83a909521eb41e1844129260d04233810d00d640143f1811880d7001c8828341068e524c04084a9010e1eb4376866b075e295408683a9078611043f1806b02332ca497e811904fa33ba08cc00716162cbc5928b3b167a1474a73406b800e44141a087e30d320d1ca4980810952021c68087ad0dda19ac1d78a5508ce0f0c22080f701de44a434289950ade13c408c82050fc23e844d8806b06e60e5c14592cb0a76212424142058fc213c4325806d0e2104660039105068e021c34c80810dda119c342856f1a0212a43d6866b132a44a41a09493075e295408687af023208143f18e52840b42f48014119800e021c6de9105068e02046809493068204644a98396823312a404387af0ccd04360f28091072d021e0038087040a11c42479105068e1a64300903f0102524c1a0800706fe03341e38b4d01c7286c4cf8a3314fa10bc0f9810c810f001c8828347292612a4043811901c61e740408b4d1436276c4cf824d105628ca08cc007220a0d1c04094930682046424d875d072d046600384a9010e44141a3808d14aa020494a933b0952524c066848b0919038e00384a9220a0d1c0468a5501020d041bf9493019a17ec7d88119252a554407186630fc210aa071c48b01c504660039105068e023452a808129260d0408c8663237e0e5a0c0c00707ba0f646fb4119800e3ec41bf9493019a) (ReplayFast.packedGroup 6 0x1e3421b8a8711f2240417584bb113a3fb471090190fc65374aa98a2b299a04dc3dc40db80ae01c40298463104e0bd41c4890705f201f42e2844104522b443db868303fe080406d87cd086e2a1c29c82eb0976021401284ef012216e42d987e30ede17cc2ba93fb05ae441206dc6830cfa01c432d87190d621e743e389130c361e2c3b085b526ea384c3da800f0262009202bc05308c60e2448382f900fa1714220822900e21c6403f89130c361e2c3c687610e8a036c02b81ff045a1ac43f28b870f7a0f0477985f51d21015e06d85c5088201c438c807d04520be402984630712209c17a890700fe244c30d878b0ec21e343a2815b02f617cc02b802b001d05ee06d85c5088201c438c807d04520be402984630712209c17a890700fe244c30d878b0ec21e343a2815b122a3fb44868f0f025a05eca9582c30da2003c1a387b916d2243c9a78877145611ec25d417b84522b4438c8bab1c923b1480283630fc208bc3dc84371c464d3c175835b14562b64331824c81b7171422080710e3201f411482f900a6118c1c4882705ea241c03f89130c361e2c3b0878d0e8a056c09580db0cb61d04942831f242a05ec0dc85b1191a286426d94410f7106e659c805682f717142209285242a01c438c807d045208b46d1415b8256036c0bd9285242a2dd40e1815b045a015a0bdc29702560d042d1825d01f6287c34c860103fe40fa06dcb4110a21c7a03fc07108c6209c17a812b0712241c56887b70cb61c6421b87c705d62a1c3ce84bb010a14e450f860103fe0a8c02b900504b6334442880db18cd014e17c807d00e2196c38c85c506ee247c17a84dd0ed642442818073005e128c2568053020a06e41bf8383150e3d9412d84ba80a701c4568876b086e0bac26e87192a7219f4029890b122622bc30d85bd17ca1ee41c1832280a701c4568876b086e0bac8b19539038e3f5403984dd02760a2c3db865b0e321f1c543879d22be1aec25d80850d62062c012874500a6481c871807f11f6342429e87ff02f6261c3f3437780fa2b441bb843705d50dde09482f9038e54e411b86830fc616e431c8bec85f301f428f8ad080fb427c3b080710e3217141bb82eb0df6247c17a84dd104e118c17c8179070e01f217cc7610882127c26381d3046e0be44aa810503720dfc1c180f104ba0cfa37dd09f093e01c438c85c508821db43b7872b0df61d6c48393050b4e36c23adc49f03a604a411b46fba2fa1bec9fd85c68e570ddc175843d02f10dde84f849f03a601c438c849d08c6241c1c4882705ea0ddc39583971cf6169c11b43778ec21274231838915a624047f688f91e1e209c17a876f0eda01bc3df849f098e074c7a794dd14562ad482e84bb21fa25d404283768d971c6403845c58b8a41647e686a585d6542c00093708b8b28840008a9e8a3f10d40bc401f803e05e223ad00708e912763658af484071dac2e286a50a3e23dc33488af0b2d06f624e8203200a15047b886410c0217fc3f28a1f129e169c0de4377943e24fa10dcf7106ee1882038caa91446086c545875b00e201bc8188aa71e2229e2038c07114722aa451189f101a63ff408589a48eb7288c5548071147223744678a971e56115404b89a484372aa45118071204628e20f1cee1017a00143ad41798fb6273452c8a090d1a05e451789410fba292446e88cf11a2234c7958f0f11221fa4527849508aa462c835899b020a4db4318863300de295c82e8a45075a109c528943b1f7e339c3ce8a5303c6179c10d47e9941229643ed89cd0fba29248188a451e2201bc52b47dd941205e451781f3204229623edc179145e282452c81d901a63ff4085899a8fb30e245ea47d79116120a3eac03d00820d223e8ca93124e2a421dec1cb038a0ef23dcca2500022aba3dac243048e003a3d5ce03169e15e2306c76d0ede25d22abc557041a18323c9c76f1269077e64a8c6d0612077a280c0cd0691001e0038500865f001c1974345800e0d12173c00705cd0cd6003833485e7001c17945a9800e16a23c8c00717d51e1600388f0852f001c14b477d800e30fa02ec00700b902de00380b685fb001c17e431d800e0c7202dc00700b501e600380788ef3001c69b4767800e34a23b1c00713391d7600389b48eb7001c5a14755800e32ea39bc0071a0d1cd600387788e67001c61e4729800e2f0a392c00723f51c7e0038bca8e2f001c5de4705800e3102176c00705d91bfe00387b88df3001cac846ed800e248a36bc0070fe912be00384ae8727001c1c946d3800e22920f1c00703c50cae003832a872b001c1ca46d1800e300200dc00700350e3e003838e8d8f001c47e46c3800e290a360c0072b191afe00394aa8d63001c83f465d800e1972354c00718b91a860038ac28d1f001c5a54677800e2d32335c0071815168e00385a28ccf001c4eb4451800e1142317c0072b15188e0038c568c43001c7234619800e547a308c0071d750d2600383488c0f001c44c4605800e52da2fec0071be117d6003925e8bbb001c93545d1800e39122e3c0070b8d17260039222867f001c19f43e7800e0f9a2d6c007189516960038c788b3f001c5c84591800e31ca2c4c00718e916160038cc08b03001c751456f800e364a2acc0071d5915560038e1e8aa3001c3ee4547800e3ac229dc0071d6d14c60038e688a3b001c63e4507800e))))) (q (q (q (ReplayFast.packedGroup 6 0x20e1fc808313f905ee00789d4820f1044041c107004e0f2c0bd860d0106001c37c82c302f1020e2dd83cb06fe092c041874502f60c6442f88f9020e16b40b083a306de1e220bdc3cb078e041c041817b076e009c1e5800703b618340b0853c83b71bc4038885102c217ac1f78e8f13aa093c1b1850682f70f1c04186f1020e009c09e805702f6076c00381e300e217ac4ea83dd06de0d8413e41e3804e15920edc083076e0f2a0bdc08307961f4c23b4083878e041c013817b0796084c0038565010615542ac885102c21dcc2c2836b0a8e1f8c2c0408390a204ec0b081db1276223c40381e307520fbc14f808283c724ec447880728c20a2ca8341db874616942d6877306d614743f1859082f700e41e5410787960ad4a8340278c1a0f2c0838167004e05ec98986112a4a1afa0bdc3cb020e05640b38049004e12b40bd879d0f9e076c434800f16ce0b9417082470c221af41ea8f25012e567430b8a4083b70124013810103c613e20bdc0490ade1544080869717d224e426986b30d6a18449938770820f009c109874d020e044c1a3856f0aa20d0c33d869703b619743b9817b172a025c3638a3a83b724e41ab8f4d00161b5c28586ed0b620faa089c04f0dee2fa42a841078de6009c1e581db0486317c57d804f056a0b0c1f987af17d240747ae85eb08ba184408988690fc6311408389b30a2217420edc027082105ee28e831109e1009e2e2817b004e00820c4c2011ef60a4a013c6ef03122fcc3af83cb13aa1f4c30680270bf617143a2837f18be2bec02782b505863d043d78661195e3d440ed816101824da20edc16d0b7614240ed86491fce1efc27689590c6a1f8424541db9ede025c3f2822b147629045e0842e831305ec01386ef07961304266800f04da0b0c0c44123848605b4091891e831301c438c845882f7009c3e985fb1ad1009e37780271052135c268800b00f333fc00740278b8a1bbc0bd85750a2a54349bd9151004e132c1e58e8f0e5201e427a86d50556062425f860d027605843c887cd00aa0c741f48256831301e439484f507961df417b81890f9a076a0c4c2f7055652f4426880528c2093c0b0885082f70f2c2fa817b2a0e17142bf856d1cce0624123873b05ca23642fc907882f705ec34085f50afe09c63a882e3001d05ee37785f50afe13142e2826d02f609c21d8c02519263ee20bdc3cb058616bc15a82430f9a311c302817b126e0ffc3cd8b1716920ec40128201094218d439b460d90a20f2a1d8c7cd188e004c27583b105262142302c7cd0d020f2ca9b83f90c5e1f14217418983121b0c43745f98c7e17fc4a9852e8beb171437783cb13aa1d7c74791510e7217748b7847e8b8b01242c184d9269a04022dfc52d00e105fe0bf83b082331f4c08c80b902e615f466b8101225e13b21dfc4bb077e33a223fc3eb08fd100e8e4800e87631f3449b840307622b5a2dec2eb138d16de90a82e487970e0c1e54461971211822cccc0f04e116563e68c0e816f1f4c05b456f8d3215422b2c3c708b213fc2b7453d875213fc2c2453b929e16e20b8c171027e015a282c4a12a0226ca0b5c16b1ce2015a277c96319dd09162778783048913be20387770a7509163ba853081c7038c1b482448963152c08082ed8fa60bb47704339867235fa0eed399061212c40ee83c6800f14ac003807089db458c55b43a5872e541c0bc837f074a0e5ca83949302f20dfc5158ccf144e422c514871b1be50e960388a2b04060e9226ec3e513b1131e0388163290e0b1c38c8778894f0a6c0bc446389fe01c205bc33f016e35a2202c6011361098e2518569143e0c8a0dbc4e700e1050e3898719028601c202bc263132e26b4490846313321a7c46e88cf11a63cac25387bf036e268c03789ab0bee3c444cf8495231641ac08294bb0c6218cc20287e303e2015c33291bb0442549c27386711dfe009202bc07100ae1c6442e4405875a1efc32b868d0fca122c3b0894f0ede1db423e87ad126a10141338d131b4e128c19587c506fe08520dbc4a7132e26b4818899f1e2206da253c9ad132e118c46e88cf1e5626640f98ee513410b3612d82cc894717e455785e3134d0b7e16f82dd0ac9121e0e5849b0c0a1efc7a589d31f7a3d3c1d989ae86ef22bc2df811d291a440c33a859483b30764069435b8f7e127c84f810720560804068800e864715a477d890685f30d040b1834685af11042e3428d8c020ed419241b9851a0b340bc417f82fe5252067c1c9019d06260ad886e82f7394c7c4415b8bf600144144137814e01c206dc94b0c1a14da03fc1f30d1a166410f86290c6246cc351407d8a8245bc0384057a06616da029c07100fa0be4029889f0e5a22bc4898057020a01fc243812905e9015e03e8ad1086e0baca9c807d15a21edc038865b0e32014c39689130f8e1e7421b82eb05f22a1c25d80850a72071c44888fb0d0607fc10086b1004a1d140488237094e43ec48f90db05e9014e038865b0e321714220805308c6241c41382f500ae036c1238741026e19f434081ff0402040c77b85b50b724dd470984db14aa140c2568b0c826f08d43f1955326e9036e02b807100a6118c41382f5120e01f438c80db026e1d1428295530be64dd42db867b0cfe18e432384ef09da154490f8ef3031104de02b807100a6118c41382f50712241c03e8ad10e32) (ReplayFast.packedGroup 6 0x8400791cf18be2fe460e80390f9a48d403c4021804203d462f80390e0a038c60e80510056064c04187cd0dfe5672071c02101ea00e462f94fd18a600ac0c980830226005403885ed01c503d601080f504c2541a081cd6705f630b207ac0210de209b416180390056064ca7e80830226005407a80710bda135407140f58072008401581930106044c00a80f50bde263a07ac0210de21d7c01580391ea203d43e68c4681eb2fcc01094fd0de209b415a875f005600e47a8818900420b0c01c802b0de2064c4ea808302261c943e680970f8a19b451e4021810600540108eab0359008604180208197190c8f44083802a214407a816723921d9c07a9523007247242a88cc910a205640b180cb048e00ac79f922b008e36f44ac8fe7010503d601c80f508ee00e407a8103000e236439d92a110a2032c08982e30c864cac04b8a3d0ed62bc41868b528207541c42882c1014a131a07ad50710a2005407a816905821b5a07ac0390aa2032c00387eb1642541c1618f3f01ea0a2c0038039188a040caab812306262f846708d8b1aae0f3c2074123800e2e6c61840f580560c3a065c0150072549439f82e310a200ac06586d7061e05a400340cb90a200e439f82e300562d9c06480c71c5a044c84a826b01ea541c0059525002a3a3c0658071146205a400387190f560c345764113807221440898247024606642f4816900e2001c0d1873f05c600ac187917b0e322bb41868b4e834721440cc81610226311401c85b90c8a18fc62d87e48333214408981232a0e005401c819902ba4a8423080070dae285416182e1062636ca0cccc450b6616d43b6863f05c5048e622815902ce1c3a089c851002a00e40898167108e048c3da854101e6003c4c08d7500564a4462387cd0b55048e0898039024600ac0c9c0470ff9048e089885102ce00540d64113aa0e044c16180208227214408985e900e21c64392411390a2541c00a82fd0bba090c16086f10226139c862852b047e18f411987cd2a26068c77d8d710b31044e365808081c7001c04082e105f62fda040c46d191a0bec72440798c321bfc53f401590a201e400a803a80f300542dd807910d2048c0898b670102038c2dd8159223a247a040c5bb00f2044c2b78015007202042c583f72a45044e09185bb00f20054038800f0e7a00540408112824716ec03c8869002a16dc00782c32626064a074c3b7001d01e63e68078810320a43d78c5e80f301e400a85bb123e40142a086370c86190431f80e90b6501e601c868100f253f41384079810201e40408683002a16ec01c8123239e311c1b38aa282471a0c00a85bb141e317c0278c470245020634080390b760304770816c802b16ec04088512a0e02940ef80150332068e00782c30a56160c11f8039051106664289507014a16ec04081df001e0b0c29580150ada317c11f87b503323beca898fff0b2906664289507014a16ec04081df001e0b0c29580150ada00ac00381a30331005604081df001e2144a8380a50b760b0c2958c5f000e00e4434801528be3cf42a883f306e6066200ac08103be003c4289507014a16ec161852b18be08fc15a80070f6a056477d83b1033200541d7871683bf02044289507014a1ed42dd8039188a0de426281df0c6e190c320863f019617e407482bd0e7621a45d441df810200e462288510f6a0ed46b48103140e068e996809707a1066645085cb153611f451340ff8b96170455740818102128a071c7350cb9020601c80812a0e11fc89186830cfe139c2dd80a502da066407192b50a51020623f812901c500e634c80390076020434c80390cf611fc7ff80e281031f4c34b86990102454401c85bb00ae55d407f807105e60e6416082c30a5503fe2ef85d5155d0386891847e810302043e9830481031f4c01c86990cf621442dd847f007645bc891932702b21bb201dc0712a1e174c557403981fe03343e984110f9e03fc01c803b03be001c18987d301021a5c34c82930e261bac1618c5304da012c3c689011fda068c9cc89f713e6467407089c4852700e401d87d301fe077c6a3800683bf05a465f403b81fe033417240398fa603fc066803b0dae00e4160950680731a5c34c80ff019a1b5c8a8800717ba0c4c76780390a56118c768403981fe033436b8039007503fe3e9869903be0a4c3e9869901fe10cc07f827da4560c120efc1df10a2077c1bf86970d321a1c33d827d14522894515919d0e9a234446a889d0c36158c6f787890a6a01c43b09171144d09f613e86970d320d0c3a68aad0d2e1a64343864d06121f4c3e7818b1822454420841df8d2e1a643e983490f9e45440ef82f7070631ac1a1874d0f7228ec5128aad0c12523a184c001233a297c47a88d1147619cc44e898285ef319464583090b110b963e982f285c332245e38c8d053f14ac23142938ece48ac2d5427d8fa630c212bd0cd0b45093e6348e830ab639d2125c94307d908ae55a8aaf08a629020f1c66500e1076e16982a102f105ee02987e10a1d041e6d98db50eee35e2071c09703a9020e3f287cf18b5009e3449110800f009c1e5808301c64c4c00340e38796020c0719525020e1afc372817a81c70f2c42880e30796020c8e484fd0426059c3ba820481c713f41e5885101060f2c0ac80e2820f009c04183cb000f21fc00340838106041c3e984731ad1)) (q (ReplayFast.packedGroup 6 0x1bdc5f481531e8219842598038807b2f8c0a48c328073090c8a8818d1e32013c37b8be9002a001401c8551066605ac06080c4807345447a080151e26090c02786f717d20ff200ac043002a00e437b91511e822fa480c80a702a500ee0c08ced07ae11e201cc015008600ec27c87cd000a00e201dc01500764064ac2803d0cf2154201ec015007600f40f08408807b0054021803b2032134c05380a30a36024c152927907da05e425187bf050e453a01dc015000a023401d87530eb25614ab685fb0c3e0784125403981460cac05180388077005402180050076028c023403b80860014023800500860cac00a8039814e0e5a00ad279008601cc2568005002a00e401e803b1eba134c15286b30d6e1bcc0d78081011e015c195837f023e286c4ed8a7f14f6194c2ed8cde811f06bc17c932705ba232c6748a1b2ad629fc53d8a7d20ae17043b58d22810302040528179211e02940bc815d259e154433d80e1229d020602b91f7023e286c25180b6807700ec01e950480771a5c2fd803d011a00e400a80430076020428b851b012a023c2a889591e163c6434283470192009425180b907664daa05cc0570562286c05bce1914f5023e00280390086005401d832b0d2e020428b80950a360aec01e808f1e160d1a047c6970bf6023404780251dee30ac0ff8187060614142518da0811f1a5c2fd83a6810300e402184f90aa100ee01c9279000a0294a4381650076407a023c4d50726447a01ec015008600f47ae87ad02ee100201ec7ed00735614ab6866100721ebc657850d0a2e17ec02180050eb22fa43a9801524f220dc01e841b04fe225402384a2807b00f40528cee807b198400287590ea61ebc29c8caf1e1600f449a83c10f5e14e46578f5f000a17ec6778095128a0e3c1d3833f05761f8c4a18710807b19847af85fb0f323dbc77e86a523c100e6ab6850d008656143e6936b011a00144b18f6f18f6246a00ac043000a090c0ad91511e8219842868015007200f49b589631ede246c3e68c7a80f34894a8c403d8486096c2778d2c8073001400a8327067a0ccc7a0915100861bdc5f4929b048649e4052808f254619aca8c894502f21c6c993847f1b6100567a091510dee090c02180050072005401e80a5011e09bc657895c807b3d048a88039002a198402186f717d23c2a01cc0430dee2fa4160801da546154200acf4100861bdc5f4929b22a2056c12192790aa21ebc9b585a30cc20e9c48d90c7024a001e39f81c2800b005400282f3007202f4003801d1ad900e60038005002a1d5400e80391dc235b2002c0b711b2005401e801d007201e43788081017200143c290791f6a1d7a002c2070de212bc06180c90d0a18fc2ff80050a7617c205cccff016f005401e83348103005401e801d00ae0cd4655813e80f3005405b803da392001c00e8057002a00e401e87b5001e15f42c1857101f22e8c31f800516522dac2d9807100f20bbc134848c80f31a045b88b7309f62f6a003c079000e007404084032ae902060038015060901e603c80078102005400383348103001c00a82f3000e0054040408397aa12140a58c24810332ac0b54007803a55d4003801d00ae005404080830afa03e400293291b1d020e00e8057071a020400a931c81030074933403daaea007600a801d007a10ca028d53905d5011e01d932708fd00f600e8083007a005413e403d803a0054182803d008e17ac029856f1642079445181dd087d011e023803d002a05cc00e8297010603cc02880b9060a15bc5c480e31642228c0ee833880a3007400a8305010600e41468047803a0054219403d803a0054182808301da0a5c0fd897908660054182803905190076041803d01da33fc01e80830eae03b4023801d001e49848e789790c021f346238c22807b020c023803d0202152c02886f124c2029400a8ba3253a020405d80bf19ae338c0ab801d00721f347708e2d0c86525427682e71739014600a82ec808f020c00e8051008d00763da801c808f03a4023800f010603cc01c857d002a1d5c37187cd023203d45a48173000e025c500847d175e1c5c18580690fc612aa07ac09724c2457c9ca8a3f0b52228a023c0f5010600540808047085903d60418015001603b4258808301da005405d80bf01d201c4003803924c2473c9b28f5116520bbc38c921517b503a604185c50106014408186e50106005401c80e90486011c93091cf000a03d439080ed1f1625944948f13023205fa081c03901060054295857d239210b407ac005032503a600a842c8107005404182f281c700e42a88b2122be2972041c01500720cd41978d68810302846b24079802a07ba028c0bd19fd00862bb8f5c802b21440108083002a16ac010808302ce1032010c0830042003c1db805100422144041800f29fa00542f5852b0b06040c003405190a2038c0418021001e014413082b5010201c4a7e800700561ed4089837f00721f340748b49024601e42ba81610af2014c07a895902b24eac31a84a106020bec6418c8109fe2f120acc8a114ca08c404b8719140637ccace40f5992603d2091c02b0b063e2c623898108be03d68e58a651d4d03a63e6808100e2005487380830042153c43f857513921bfc06e8a2881c7020403880830042003c0bc92610e3a1c92040c08301d2008203cc071002a1c6404040518106) (q (ReplayFast.packedGroup 6 0x3a04ac0a1000a524ca43816f08623d9412d8a3280ab0e1c2f385eb147a080c038403980ee147c51d8a41007253bc02b8cbd295e218c46a861b03aa01dc02a80710be62b4c38c8d79185a0da47f1831f1acd015652094ef1476218c46d881f00ae176465e94bb00aa10c4519405589ce13d452086570516015403994af1476218c46a861b11a23c3c0ea868d086e271c99c8b8b031628fc47280d506120bfc12d8057183e3b6c2a487c51fc900e603b803900f710dc4e34039948228ec43188d11e1e01dc01c8071010a28f4002843502f210c4a43807b14664064399407b94761a343db8fbf08621e745198daf00f628fa042c76b234100e65208a3b10c6235430d88d31152234444e88cf115e21e40ea868d00ee19940518085147a1dac877853522ce189c26d86310c4a260c21a8179290e00e429687130f161f1c1ac835508621e7420a839b146500e62568f011a1603343a28039069102160518077264e2c0c2f487130cca28ec43188d3115224f432b87b7086a1f1c0bc84310f3a28cc042907d26ee033c0124077817e2a4c568868d146a01fc54784e7012a2a3443185d711a2235444e861b1806015c0ec85e913c619940518b030a521c4c256803900ee04149f891230ec214cc3c587870abe0dfc3a2850080ef2b4451a8a93012a2a34601805703b2278c43188d31152234441985d724a618a43198076812b2a4c5688a3500fe2a3c05f8005199e3bec4a58057020a1d842f18094817f00140388053146a07cc05f805702160e242f08b0913c62a4c3468cbd2a9a259c04a86ab151a0334247876123322c3429b87e500e653c487b40bf80a628d40f98071000a2a4c03f865529ba076454788cf11a2234c46a89e3199e3cac41988a90c362a3403b863320d6087c1ac837127dd022e38987190116034a04ac68d0d4e234c45488d11066494c31986291ffa278c05d807780fe2a3c03b87130e32022e581807080ef01fc547868d03e601dc3e38f9714e501fe2e5876b00fd01de46e88cf1e5623447879019049a195c34681f3000a333ca4185d700f605e403b83870ec2085203dc25b0132137c868807080ef4064126865127c2233c79590a711a622a410e800502f21c6c1c38077012a1f4424786350fca4fdc9a587b301161f1c1c7879d1a2501de80c824d0ca24f8446a861b119e3cac8538179070e01dc3b287690e3637cc469889111522344787821d000a072c818808f0606462c8358105022e0444318863303761f1c3ce879f0f4214dc03d941d00e2028c78a93f1031625ec4bb8027114e297a03dc97312e22aac874807b084e009c25a807080ef05e438d9019049a1a44328800520de085403885d70cca028c05f81cb0f7e08843389429268201dc0c5847f11ca1e7429b40bf800a255c3e880db151902ee9f088d50c36015c08585e30712423488a906f02f206d405cd54500e102560f98651000a4f848cd88cf11a2234c7958f0f11224c8c8358105021604743188057151e333c9f89483283a01c2047d019049a001454f8001146e069477388cf11a2234c7958f0f1122025404787e5091e4c8c86b906b020a2a0c318810b023a015c54d8427199e01c4a0e8a98811f025480c824d153e000477388cf1e5628dc05c83ad011d02e654f80b92032093477388cf11a2001429b8a991e1e3cac00081a5146e258434890a706ee2a0c54d81cb129e099c3ac84df0aa249f403840b98ec2000451b89610f5a1ea44a78a9b0b9601fe08e807e812b40641268a9f00023b9c4678f2b146e1efc047d0a7150501e60028078807b00f46bf4079926a154200ec3450425001e121804f1e82001c02392a305721c8400291510f4e24d437b86cd0f5e00741928be90072142c03c866102b6192c047809501721efc1dd40b988464daa04ad1511e821984285815b0fc2192a047c08f0fc211c2047c6830fbe1d0a03cc15b1dc2090c027891b26d500768a880471e82001c95186f70486001439087a7126a545c00e804f17d2056c00a85a301720e9c0088c2b00f2019c0c1802480f345440238f41000e1ebc0ad850b0072198405d864a808f001c01c804f0dee2fa41218005008e15443a980790f764daa03cc04f1e821bdc8a88be9007219840ad80790a31011e8a8804f0dee2fa4a8c80072a2e00747a0866102b600540028551067a02e4002825b04861c9c03380471289001e12186f722a2013c5f48f410cc200740ad8015012a4a8c3e6808f1f12049400386611dc24da425b8fc9000a070c78b81ff1e1604e465c4007800e168a047c015003a025495182d10f9a45443d782430dee013c5f48f410cc200e40ad8509017e4dac13c864b1236073c770808e817f1ebc05dc7bf26d5025637b804f17d200e404a8551048600144b184ef04b64daa04ac015009e45447a086f717d200e4a8c8551012a001433082431f12273c1f892268173048405bc16f00ad02568a8804f0dee2fa4a8c82431e8214247b7817d012a019c0238024812b001419e801d002a05aa00ec0050666013c37b8be9003a001419991511e82013c37b8be9002a025478c8550812b0014a43805705860ad412d831b06620ccc12195190946025490e86c1185a315466e40958f4e0f844a7812509d21ef43884039802a00e40f2408f8b4607d40b540818f7a192a023c95b018900e68a89019009e) (ReplayFast.packedGroup 6 0x21c2de40398132172c000807f00aa28ec43188d1113a021403885350b2600e484a826b002e1a344c18001127a46e42de843d087605e451980a5290e2fbc12d83c90c4501562c98039212a09ac04c807f0002005c0029105292615bc3ce8087138e01bc12687b10c2e2cc4256817900aa1ab2043c0012896568a01cc039013201fc00b89470b961dac0008a371b6a13f402a847d010e05e45988a32807302640008017128e069403f8a370f7e172c346876b0d3a28ec29a808510c601c44678005115e4f8c3f2900f0cde136c59e8db509fa443c22580870b7a3634519843d0832106c20b81790a1e148401c409b800a1d3a04cc099153e26242c980170f7e026c0e9835b00a6127c24e909f05d609ac84a80a10976063c23d80c5049a06bc3d887a30971031600285fb0d2e4ec47b7866114e21c2410081ff1e3a5604012895d24660d1a050c593002e026c84f909500a6074c3df80051312028412684a51325028604d8017093a0bac32f809906b603fc5578a9f1316261c3b580a1022a046c06281910a6a1a4c0fc865311fe22e445f88c101be22bc9f188ab1072403c3e587c920c211342ae863109c61d240e840c5802e026c24f87bf0132074c050810504720804068867d0c0617dc4c4835b155e14d43498593213e425424e82eb153e07e434e91730e16560403c879d09ee24241a988b9089603342ad8e311e460d1a050c09b002e1274175809906b62abc8b388b11e1e194c45b886d153e07e4631883300a600143b591471a7a156c227844726c20df41bf94e904e602945f7409b81322a7c0fc8593002e29041c8811d01a6088c1c5806f107a21040518665049a3c3c45986910ca24fb45579429018241ca04cc0050ed6164c00b894704d642547e68a4103e60474069903100de2a0412687b10d22417425488b9155e03fc33a93e280f71ee451d4077a0622a62028c0a100ad005e00b805301ba005c3528051002e000403b807b153e05143a38667038e014c25489df284501ee00b805300ee10d40bc80a700ee005c000805300a2015c03d8491086a05e404c80d70652110406281f9038e0e2404d80cf0a6e1e7406a84bb28d20e7424c40d5918a508c55a818b1179033e06780568137219c787809b08f60834107853715021e7446293031569026e43288f710d61fec4338f0f110a03340fc84f505b21a6488285371f76084c3ce8ab3062e1dac2ce859b0c4a19a4299860b0b1e130455a4099802e0ca402980510882031403b809b0131031633285bb0ad20c8c0f884e70eda031479a8529014e0e847c9936f0b8d03160f8876d0cca071c26284c304c6250caaf409b892207e4029805700f6000419488171032219441980c502f2001404d80cf88f62a0406d825b1566089c16a83748137085c108869103163ec455a4099802e014c028805723de01ee082810f1df60bd2028c01700a6000403b87b900a223e44808833103a01ec02b84a30712036421b82eb038e026c54f80990e8d026e02b94051ee102660fc954f284501ee00b8053000201dc66380d480a3005c02980510ec21dac17a9321002e01443b582f5065201ec3528053038e4e0434b94d50fc21dfa03dc0170f72015c06c8389094601443b080530ed60bd42738b5d000201dc2188a810d4a071c03d86650f1a1c4c38d81791dd6026ca11950d01f63c64648407b802e000403b80d50ee61d1400b8001156a1ee402b80d907121d84029876b05ea139c5ae869300ee1edc0e38665013201ec053801523ee0e5c1274099838e00042188a8100a6139c19480990b723be433f868302f6388204cc0530cca071c2738b5d025a026432586011b86287a04cc1c700a61edc3de80990f3a3ea4097818b284502660298665038e001421a817904b6026c151802480f71dcc3a284e70ec214b47e484ad20d21e742a886790cf6192c2dc87e1033648ec13b836d1899014600b805300ee01ec251847f0252448c341843700a101ee00b805300f61d14070407b80f6005c02980770132033c070c7890712015c06eccc70d49033e00b80010fda1c6c0bc800504b601dc3c080cf01ab10dc4fc40cf8e3605e438980170f72014c0e38665014e331ca11814300ae3f7c0c5827301b212b48eb8f1922721adc433821b11cd026621884ba80f7005c029800100ee10dc3c582eb071253a43328bed00ad00e6a4382cc802f01dc00b902300ee1d1c03b801700f62abc717805701a601dc00b81c103e6125c03d8aaf27ce2acc71780570142429c41f88a910f60014a43808b019e01c401c8665000a028480c8099284d033e3db80050cb61f1c218879d1502340c52d8bee80f701dc03d8016818b09d4a2895430ec2252c559407b8f6e429c21a883d107e3cac0bc8f0f1152233c46e843713f201ec03887190cb603043e3407b8a9e029c03d80dd0d22194406094b50c1d03063ce8095800a14da03dcfb1034e00e62188a80802f01dc03d8a410cae00e434680770a3e02542dd86a311aa186c00b85e70bd6001451e807129261dac32784310e8a1f0c5194017800a290432b868d0b761a8c46988a90f6e1a6488285510f3a3efc3e3843100e228cc2f2825b028628f409a94bb002e43348c8409580ee290401c851f012a015ca7785e31fe235e446788db11aa2144457881f0c361a6488284cf147a430405fc31f0662)))) (q (q (ReplayFast.packedGroup 6 0xd638581c300c62ce405480ab006a1c340e592cc825f114418581208253027c00a80708247246c00d41138a82044a090c0011441047600b864a823710e40bc4119800a03e406541178de6028a00dc01b0c950456013808f0c39044e0db85b2815704ec055411182765112053c13b014d02a609d80a8821f04ec2f74103827604ca080c13b072d015e0ba805681ff05b402b40fb82e6015a043c08700ad0216042805680f701ec02b40f9a926015a07ac5e700ad03ce0b3805681e3057c02b40eda90e015a075c12900ad03a6075805681c703c402b40e182ba015a06fc46505bd03761e6840681b70e1c10140d9800a090206bc2290c6903561238d6e81a7001468d40d18162181a010c049004101162358044819f001435640cb81622862062c005126903060028392817700143a940b1800a4412055c4f50155029e27a85f0814b13d426840a389ea135a050c4f509a501c62978070813f149c038409d899201c204cc5e500e1025e28a80708127145c038408f898201c2045c4c500e1021e2f58070810b17a4038407f8a1201c203dc0a500e101de04f807080e71c8403840558e4601c2029c52500e100fe29180708073144c03840358a4201c2017c09300e100ae04e8070804f1984038401b89d601c200bc4e900e1004e36285608003009c00080131466006c00b802b148228dc3f7806f138d006e0158005004e000449e801b147a005ca5f802e8057009c0008a3f004e00040098a33032e28b452040138002009c520868d0d36006c51e80130b7a3f2c32c88d110663c3c0028035005628dc0d28039147e194c4e891470a6e01ec96e94af0d2a156c2ab93270bd2113c6d993a51acd00e601a8095000200ac0d28035002e0eb400280271482004c2de8fcb11a220cc49e801b147a01ec01c8f5f0352264c0c587c12082278402b4039804e1a5c2fd80010056005c1d68005002616f4520868d003628f449e8071087a05e41c989930fda253c13d87451f4e25f4855402f872600ba01ac001004e290400985bd1f962344787879d0f5e13dc51f402f929e251a015c017075a001400080271482004c2de893d003628f43a5894728961e4c3584013804e00040178a3f14823b9c4688f0f002e1efc32681cb0d1a0014009802b007200d48b44039812a0fd47e1403580e6004c00b8001004e290434681cb005e28fc32687bf1dce23447878005005600d446d881f00f6075426f80710146015ca7794af02a900d600b83ad206236147e1402b87f610a412d959502f2479c1c3871b00562dd2009c017075a00140138001005e28fc49e8a41003628f431c866500e2004c96983ab0d06311c68a853b0f3a5454840803500f5004e33280710c6e00140138001005e28fc5208ee711a23c3c00b9031003628f4009800b04ca082426f900500f5004e31b80270002005c00d8a3d005e28fc520903100260824802803900f5004e33280270002006c51e8005005e28fc49e8a41002600e403d8095006a295480e8b0c807319940388ee711a622444688f0f15b100d60028cce805f428c00b4027802e00d4037802f004e07cc0008017156a025c02b810b00722a040cb80050456109429f85410d32441429b847b019a2a7c2c6858f128e17942d394f1192d00e6000809700ae00bc55a86910072005c4c48035004e40c454f839108aa20f442088331e1e206c7f486af155e030406d860f120e062c10c4039802e00bc3df80350396009c32d865100e24e0455a402f800a009c01c8057199e005c01a806f0396093432b88dd01163c4446788d111a63cac78788a91122014c24a918b20d6041408b81110c6218cc0dd87c7007e01c4a879047283a140c4b889730c1200bc52f8f49282d00fe27381b3261619942f4803e80a7237446a861b000a005c02985d700aa29dc4a387610f160dfc1c3848702f1015600b9031011d014e03b8a7a8073005c3df80350276042c32b88dd119e3cac991848f0fca1d8405d4035804e005c0698057006a237412a88cf11b62354795881f0c3611544f4894710e61d8460185e315a627cc8f880710d32440201ac0d300ae27e421d8a810216445c420881b1312009c0028a631d7201c406d8aae804f006c01c89f51566000400b806f15623b9c46788d11e563c3c0298a9b231652ec00d8ab3002e00e44fa806f15623b9c4678f2b11a23c3c0298a9b092a41ac0df81f3106606ec319863111aa186c46988910c9a17dc0e5868d12ee25ec34f8055255e009c47280350dba03043cf847f1556154c2ad88210f9650fc38a87690f0d0156326818b261601c448f81f680a7006c00b806f156240c482e8a7c8073006c55980011ffa0764a5d403192061e2a014c63f27b50006000801700362acc19487bf00a6127c27387e50eda00a425d843902f24f748878665014e17fc0658953244100a63df849f0fca1dbc3b68005075a25d449a86b12055006e02a80170f7e00e402b8593104e01c400d813503a63f3424f902b213e3ecc686868102660024058806927621994014824d29fe27e40c88030803700e402b8055104e01c41c4876b1312001408780170b8632b46508aaf0fc60e5c0608ca5267e46ec4fc930514820e44415843b003609344bf8a8080ab005c3df80050072164c2b48057021e00043468a6b026a53bc6548ca10bde17c41cb85372376) (q (ReplayFast.packedGroup 6 0x11c0888063862e35da02fc1490eee30c2019c01502d6169c01980b1021d00ce00a816b0b4e00b401f81790b460bcc958825d25761f8c06a4031802a05ac01885a7200e095a018c03f02f200b415c87d9007a00c401987cd0df901062ba9546806705243bd8c2e806300fc0bc802d057249d2016c01502d607bc1a4833f018600b480380690da64f5ca9f402d807e0b240bc40158006020c020814f00ad00360008a2a80070054001803f001a018c69f8d6705520a3c6d88d5325863e7c6da83691951005600180631a7e0a9c5ee4003802a35e40bc8003005a4372001c003001a359c01980b3057600c2019c00d1ace0af4018c35f1aa500b6001800d1ace0d8c1b48d5319523e7c05982bb05b50056031800d1a7e000c6d481ad0476212c4458d67040a02f4000834f069a0d441a58481195236846da8d5327fa02aa001c063001a005400183410b060cfa001c00d00c600542a780030e2606b469f8d67040a0dfc019828b01da0b1c15e8bdd1aa600b41eb836104a221341b1881100023de40a8881f006100ce0318d3f002a017c2c18c2d006600346b380b50a9e000c37481ad040a3d1c0808d5301ca0d8c4068db51e6e13748f28db680bf003403181ad00be0d1a00ac0030dd2003403181ad1a7e49e45ee801506820d1c6d980492a8e034c7a3810101cd034e031800d002a0d040018d67057a354c1af836321b90056001927917ba034c0068063035a34fc6b38205002a0cdc61680e1195203fc7cf81cd1aa6212c1b1888b1b6a120c22294b8802b000c93c8bdd01a61ba40068063035a34fc102803f067e0734056804909b2212caa3860311161fcc03987cd090636dc05586df0f4a09243c780c48007003403181ad1a7e36c436a8003007e0d0419f80ad09b21bbc2c180492a8e034c129884b0fe6005491b81068007018c6d8800d040a1c640018347185a1bbc07880d30252475c66e820d047a286a094c00d040a018c0d68347185a34fc6d886d500660964425888b090602ac12487f3020f009c30180631a7e36c436a80bb0f9a04a46db80170f4a1e3c36640f180c600340074003801a018c007800d00c606b419b8db31b621dcc6da80d32972003403181ad1a7e359c10284450005034e0318d3f040a0f941f18db71e323372001c4831112221c79b885528ba000ca754063800a018c0068d6706620ccc6168db301a60b040788db10dd612246d4814706761c043838db506c6354a078c06301a60b040bc83331b660a746a992c32ad1034e03183331b660cc4616800d1ace2f740708ca901a636c41598179056a354c3b98db506be52e2069c06305863e7c2538d52816736c45ee829f1b51018e6bc80050166041c19e8db3015a00346b380d30572018a069c0f11af102ce6bc80ad001a359c15b80638696354a006c063026a1d8c00683211a7e00fc0b886d3088230b4059884b111604cc10240b3806608141eb8250801b04d469f8063185a36cc1a480b317ba038465480ff253e04d469f8063069202cc5ee8c2d01c232a46d986db0ec62cdc425884f11161fe409c81210e824ac49428db50d6a1b143978773013636c45068f9f1aa60c5420584911b4212842348be90f9e003402680d3077d04e63b18d3f040a1104099c3d7090503fe14882ab1aa63e7c6d840e79086354a070c105027a03fa059c13500c60d246d98c2d1a7e00cc3b180b30202038465480e7109a2044099941681cf04d469f86db00c630b40198763040a0f5c12c40b3826a018c1a48db30ec634fc616820505160b1c94f8db110961dcc1eb888b1b6a039c03180b2826b018c002831b064e35e40838db3015a0b1407840a980022892031c0a91af200141968db3064a34fc01f8063040a02f4a7a884b11161ddc6da80e7a562110424140bd87ae0812054c063063e4a84237876680c708140318005064a36aa031c0bd1952091c8e48db301ce00fc6bc80a9015a00141aa835d06b21f541928d531b6a368469f8063057e284402e82cb29ea00946c3844108164b6442240e7a3920c7ca9287671b6a3cfc1b78d52816732a40b880b3000a0c6a059cc2d0166000469f876300660c846d9862d0db604f412c8bdd109a204407381338a9e005450641098002286a083c48500ad03c63c19016815b00fc0bc40ab9ace11246c3403f807e0ab401f80ab0536352a01fc03f01e20d04056810905164dbc9e28107159a35fc3c18dbe81e30e1c01f8d5d0156352c084828b06c63e4c6bf40ad807e02ac5e98bd506962f42030c947024100fe0558109051600fc70b838102d601841e38bd5177e0c1c1938be10106564c3bb8be281072efc5ea8057029a2f72030c03f051604240558e17070205ac14d8d4b07ba30841838149064e015c6ab95930eee3562020c08300ad00fe01f804080a702f495c4041815601046e38d4a80830a541478d34807f02ac020803f164e0a545954041851604245098052807f0a2c08483810082514c375803f00c203ec0a093c502e10186084828b015a0184078403f8212514c1458381008200fc0b8814101f60226000808881f706740e281e881e3475419d40ab82125654084870705160e1c69a82a7259e2f52054c6cf01f500d601a8d7b05662f5414e8d4b00c60a2c9609274806b0a2c157908f055a0a545ef8d5500c60a14020870b038636ec01a80f120b5) (ReplayFast.packedGroup 6 0x6c00b8a1b002602c40468101005a033c065854500621bcc017804f056a00ec3d88f230f2a26cc8cf403b819e023c06887190bc211b41ec8d20805f00040588013005a032c01880cf0036005c50d802f23be023c06887190bc2380c23683e31a4100be0008013005a033c05880cb00621bcc2a1801714361b2401785e1070a116a017c0010162004c01680cb0062150c0468125019e1bcc36480170202286c1588f6d035e05f405c401b8002005c50d80130d3202c4046801b005e00b416180cf01963cf4374867f0a8600c401d8073011e022c364899505621e540228f9a807717841c2803a805f000400d80170712286c00980b100a200bc03987010bc20f1401f402f8002286c00d804b002e0e2402886a9000a004c058875d011a02540178bb90d72467a028c01b0096005c009808d00a217840398095005e3c8a028c0010096005c1c48a1b0026023420383df233e0f6c7408f2300d600ba025c0010162006c002875d002e0e2450d80130d320d2402580ef0bc215445b980dd080e3784373879701860f8c14c87b123aa184c682404b8002001434c80b10aa21b9c669801b0eba286c009808d00e600bc90087b10b8e1b243ca804b1f360114158404b8002161c7ca854121f2251c8cf402f8d3202c40928f25226100b600280be802f000400980b1023200c400280f91436005c01680ed023500b60008a1b069200b4a7b40178026001407c8057000a03b400d40138002004c00b40198002286c0d782b0802700040178a1b012a004c00c800500a20c7c076805f00960264032876b144d019600085fd0fc63c74488919e80bf00040178a1b00320ac2028c699003200bc0588349000a1d74077856b0002286c04682b128da1a141dc81950c55012e34c80b1014e0e148cb402f8002025450d8013000a0c9401780d300321a641d3919f1f7a01bc24d84e4805f00041ef402d80a20f7a013c1e30cc6028a009c0950026006e000801782f210e450d40138002003c00986f50036001412e80a3002e286c01383de802f005c34c80b1005d009e00786f50036477c3d8879519a6009c0578001000a003c12e808d0d32238c50d80170036004c00c80b10532029c8949443077224b2013c0b10d32003c009801b004e1bd4002825d0146005c0168331005f163c2a080a6805b000400d863d0c7618dc00c80b10b4644a450d83b90002467c209892c804f1bd48ef8298803700040598095000202c434c802f0bf6004c0078005011a1bd49c380b51436006c07785770c3a06340e4802d004e475414c402d800202340c680b10d3200bc50d800f270e09e48cf40278002003c05a8005011a02c434c802f270e286c00d80ef015e15dc30e818d01220b4200dc00f0162168c160800103da072c8cf40178162001407c80ed0b45004e00c802d004e023c9c287a7001e1bd434c8115016200bc2fd804b004e023c9c2800f0d3204549e585fb016200140468137033e005c09280130a861f7c2c7801b14a9005e00b80730b7d012e04681ab0c5604bc0be8dbd0fc20474366402d805a078c05a402d8132003c016804b012a1bd43d891df19a61e54022864b00ca07b40d7404582fa06c2016c095010e003c0588005005a03dc12e81010b4500b60469201001e1bd40438943013216ec9c3802d0582000450d8001145628a4513868921d629ac46f81e7140100b600085bb0d3202c404685a3143600045158a2921d6237c471802c8033020c04c80950f2e1a64058805f0c6e18ec01380390f623c8c00c80450b1e1a0c615826b00d1011604a808300be009c79180190c6e0114894405f812a020c04c80050102006402f856b015638b4894938301fa1efc3cb84650f6209ac3f2405f80be001404a8797010200644658083010e1a6405883490b1e150c05e818501864a5420e810100ee0b3c0398364817b02c434c805f0b1e19fc0408019012a020c04c80e10c8a1d04341867f01790386000864b0f7e277c33b8a1a818702340c2891b2529017e04a80830f2e023c02f40818106025434c80b1018602042c7808f1e45020606180d3012a1bd404187970d3202342b385430a8a1b3400b8f23010248cc30e891b13bd034e34c80b10cfe056c2c740c3812a020c002856b015638b479140ab81ee03bc0468681030e4a5452a87bf0245020e04a8699016202340418683030e3cec94a820708d6119c00c8131270e256413c810c8107020c2b38e2d012a1bcc8d240838156025434c80830c3a277c03780b4810702ac04a87970d3202c404181af1f3a277ca4482f1077a1efc2c780190cfe150405ec4651fba1f92041c0011436025405880052402477c791871906ca006405e90052252020c05383490f7e03b427940bd963a167c1f18b4e816b00041ef8a1a8157000404a879701561ec4059ca1b0cc60f7a055c0950c7618dc35986b50dea0064041818708d63cea041c699200a30ac3b8806988ca1f92031c3e708ae34ac1f18e0a80bf1bcc3d8402fa466484c1a3402b805600ba023c28b020100fe1228212807b05e4019c101007d00be0178024806319ec2a8402d826e07aa00dc1c9003500560198031005a00542558005064d0056019803d005a00fc0bc87d9002a05ac2d182f324ea017c12f8b2b184a35f439880470f9e018c14c80a70d7a1c0c2d087e480c7025c0314047812a))) (q (ReplayFast.packedGroup 6 0x15403987c700be1e74084803d00f21b3400880c504161f8c01c4023802e00342eb868b0d4e23447878005007610d40bc8437005e017c084901904b6137cace4021801a007401d80170926463c431400980e200242df401b83c604dc8b440158006006c02185a70029000600081108037000408740198002019200bc0010151004e32b938f119e3cac112400f805e10dc01d4007803654fa000c0b1002e1a64000802d218200ca000c005002e02c400380ef0026008c1e187b500020e2401280210d7a1c0c3808707007e025401382d70906222479b800f051601cc2f08e7d29ea3782007c0950026005c00287b50162008c00380ef004a00843818707004e003c35e82d70d66006402e402784b6270c4d9805c804302c434c8551002e000401b802500420a6403e8026806f00943da8013000a02547d4897504b6016a012c0b10d321ed40098005002e070c01b809512ea150c02d80250b0d00de058801703861dbc00b80338002009e0358002802f005c0bc80330001005e00b83890001005e00b8005002615f4077825b0af600b42a880210f52049c1e187b50516011c000854f0092029c38c894f006e01346f38de30856379439882990db2026c35e88ef004e1f5a026c6e10476212c427888b0ff201341098e8309060a6435e82d6809b1d3c3978731004e120c29840379cee377c73c94f50db600da024c013000a096c00b802d0786005c2be8005008e153c69a8d7d1aee1b6c8ba4047800a0022021cf710241006600c8120802300440904041888240a201ed335024100e62e48120806b4194090402ba0620482013c44105d100863d68012802f000401e8005001202c4906903d200a000405386990b1e299c009828b04b60d1c3a0801720363dc40338102802f001400480010a9e4aec02b8c9b23fa329a000c021000203d40438005002e02c407c802b01da009c0bc402b8692096c01a8178804f011406d800c804302c4002802101da000450980868043000400280f9010e0d2400b825b1425006606f89b28003000400c80050162001a000c00501da000200cc00501f1001e2c58007069100569eb812080171dac022400980560024005800d012600e400a803b2256138400e4015812600e48b4400b801605e400a80090056024c2dd8007004200340179089119e236c46a8865103e186c1bd8045013202a421b803b0032122c5ec8da51a7601d43a483d700a100660158093012e002c0bc8007059e01fc01c841f082e108432586010bf60064abd8058804300ac0498097001605e400382cf00120054027848f04e60dfc2dd800d005e422432c88cf11b63cac432881f004e008498b8475213d009e00e91f108aa3dcc08580cd024200ec1a39187128d008606b92090c424f5c9bf808b01a9007e3588234802b00ac01c8093012e002400f800b02f2010404e88b50bf60084013807f0efe00541908f0d0fc226c2020c7cd0aea4dec0038042804f00ac2ba800b000e05e4013937b0f9a047c8498108804f025c03f80930072027401386ef0f9a0122013c5750bf63c6401381a703421bbc05d88b5059e20dc4a1864b00da10740eb40218056025c0498007066e076a00fc575021e0022005c009008e001c0158093012e0a82004c0090056024c04b800700a6007a004c05302f200ac0498039001217ec9da91690111002600480530056021c0498039000e010c02691d70d421acc8b482828013014c0158087000e1bcc0208f5d0042002400592c10f9a0a1414083470d7a208a020c02b010e3c6402980930081014e01580970126001c07682d280932fa47fc4043823e0232015c02b0086551c06080a08087014c015c7190b7612b401580950f3a45944699289001900ae021804900121c6403b8007022200ac1a480ed02f2284c040806302121fb404140818de6029402180418f5e0794a82402ba1e2010c024802b00ee1bbc190873b014a05ac2fd86970b4e16843e68697097a3fe2015c08100ee16ec00384ad008201241a3833f0e8a15d41bf802b02221c643ce80ed14260f9c046c409021101060208341068e03cc2bb92b881070294359828524e10206003800b0082020407483470192031c0298e2d01410206005811100a7014c04a407780ee01342b98615014101de1c2804d00821542027c007072a013a020c6ef0081014e37981172a8e1ebc009404f86920d04024805280571c64940959e804f1a3c0844007804e004c0034027800e009612d8025011205e2012c25b004a0cc40564025804e00ac04980250a8a032a015c6f7009e4064051402784b602549e581e4804b1bdc027802701f61bdc0278027048600940e481ed005641b4051406b8bc6173c559406989360482000c0010749019600083d280bf00048cf405d8002528202bc0010b99014600091d08097000449940458002289a01dc001143900be00089be803b0004500401b880a0092009c0130162001404680170712006c01781c31dd2025401d801d001e0d2402e8f1d01de044c0de93cf2a7e2ff40dc403b8162004c00d802f03861c2400b83891dd21a648ef808f022a184c04f401d8162004c00d802f0386007400b83890d32001404a86f5001a178c3f18e6d00761e5c84a8e552182110c2a68120807702340588013003600bc04a801707123ba434c86cd0f62023c898402f8002) (q (ReplayFast.packedGroup 4 0x1c4c0044001802e004400781c700760034000843502f200142a886972b3a10c40849093031629b405c4001802e1d140028001008a14d4009800d0bae1a2c01d86a7119e2354457861b086a05e400585970f0e1c4c21b8009005d000600b800d0bae1a2c008803b0096000400a87610d4e2354002861b086a05e4010801f0e8a1e24327837f071201ec04281fd01c602da00fc04b007600543b6876f00460084000801f0021008e4ba8431021100863f18015802600042dc80110d064654014803b0fc200840098011038e192c01181e280030034008804b000e000401680270c7625ac0074007802e175c2d380028003004407583890026003401d8007000216c400b868b0f6e42ac7df87450f3a00c2003c011005a03ac0068007002900b6324822f0fc9005600b85d70029001e008800703c61a92003c01101d60014096812b2952005c01d800d0cae175c34586a7086a05e44688f0f0026012c32580070bf6010412e959d08620fec0844027845a1f92012c017001a175c345913a8027005c26d800d10c6233c4578025008a002c8774011802200ec0098045004b008c0db4013801a00740098016804310dc01740118042003401d804b086a05e400280230022003c004c1e3026e0022008c0170bae1a2c35388d3115200143db86570e26) (ReplayFast.packedGroup 3 0x5c0068005003a0004022800b073d000600b8005003a00342eb868b0002001c03088e9005e1a9c58d88d111a6000c0378f0f1122021456c959c800f005c3b7876d000a007400685d70d160004353865711a2234c0018f0f1122001c037959d00120424015909b15b20212004c017000201bc00685d70d161a9c4688f0f003210e400d8178800f005c00685d7000a007434586a7119e3cac000804b005e45dc034800708760422003c97501b21ac401a4005802e0034000849f213e074c11b80250ec204148fa80070089000600b8013001a175c345803b000a195c3db86a711a622a421a8179001e00043ce87c71f7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39139 : (runProg 6 (evenMask 217) (s39139,get4 s39139 0) p39139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h32 h56 h60 h64 h78 h80 h87 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s39139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1355 u92 92),Z6851,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7468,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z163,Z3585,Z163,Z163⟩,⟨(R Z983 u87 87),(R (R (R Z5612 u32 32) u96 96) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1540 u32 32),Z7009,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2324 109),Z7676,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3831,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1106,Z6134,Z1106,Z1106⟩,⟨Z1856,Z7227,Z1856,Z1856⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4566 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u23 Z1204 23),Z6510,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1987,(R (R Z7341 u16 16) u80 80),Z1987,Z1987⟩,(R u56 Z2853 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3401,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1404,(R (R Z6918 u16 16) u80 80),Z1404,Z1404⟩,⟨Z2205,Z7533,Z2205,Z2205⟩⟩,⟨⟨Z184,Z3653,Z184,Z184⟩,⟨(R u28 Z1000 28),Z5725,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z7056 u16 16) u80 80),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2456 u64 64),Z7728,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z328,(R (R Z4010 u32 32) u96 96),Z328,Z328⟩,⟨Z1125,Z6222,Z1125,Z1125⟩,⟨Z1881,Z7278,Z1881,Z1881⟩,Z2664⟩,⟨⟨Z495,(R (R Z4839 u32 32) u96 96),Z495,Z495⟩,⟨Z1275,Z6630,Z1275,Z1275⟩,⟨Z2026,(R (R Z7371 u16 16) u80 80),Z2026,Z2026⟩,(R u60 Z2960 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,Z6940,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z7605,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3715,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1027,(R (R Z5966 u16 16) u80 80),Z1027,Z1027⟩,⟨Z1768,Z7138,Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z7792,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z357,(R (R Z4274 u32 32) u96 96),Z357,Z357⟩,⟨Z1143,Z6294,Z1143,Z1143⟩,⟨(R u109 Z1918 109),(R (R Z7302 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u43 Z531 43),(R Z4913 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1306,Z6719,Z1306,Z1306⟩,⟨(R u56 Z2052 56),(R (R Z7393 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z5443,Z923,Z923⟩,⟨Z1498,Z6969,Z1498,Z1498⟩,⟨(R u107 Z2270 107),Z7653,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z267,Z3769,Z267,Z267⟩,⟨(R Z1089 u87 87),Z6042,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z1793 43),(R (R Z7184 u16 16) u80 80),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2532 49)⟩,⟨⟨Z389,(R (R Z4514 u32 32) u96 96),Z389,Z389⟩,⟨(R u23 Z1160 23),Z6378,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1966,(R (R Z7323 u16 16) u80 80),Z1966,Z1966⟩,Z2787⟩,⟨⟨Z593,(R Z4986 u112 112),Z593,Z593⟩,⟨(R u28 Z1323 28),(R (R Z6775 u16 16) u80 80),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u56 Z2068 56),Z7428,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z665 u78 78),(R (R (R Z5078 u32 32) u78 78) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1359 u92 92),Z6888,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2175,Z7479,Z2175,Z2175⟩⟩,⟨⟨Z167,Z3601,Z167,Z167⟩,⟨(R Z988 u87 87),Z5657,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u126 Z1554 126),Z7016,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 Z2330 45),Z7683,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u23 Z306 23),Z3854,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1110,Z6162,Z1110,Z1110⟩,⟨Z1864,Z7234,Z1864,Z1864⟩,(R u113 Z2613 113)⟩,⟨⟨Z455,(R (R (R Z4570 u32 32) u96 96) u112 112),Z455,Z455⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6526,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1991,(R (R Z7348 u16 16) u80 80),Z1991,Z1991⟩,(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z761,(R (R (R Z5151 u32 32) u78 78) u96 96),Z761,Z761⟩,⟨(R Z1410 u92 92),(R (R Z6923 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2214 43),Z7573,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z188,Z3672,Z188,Z188⟩,⟨(R u28 Z1004 28),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7062 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7774,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z335,(R (R Z4082 u32 32) u96 96),Z335,Z335⟩,⟨Z1129,(R (R Z6242 u16 16) u80 80),Z1129,Z1129⟩,⟨Z1885,Z7284,Z1885,Z1885⟩,(R Z2677 u120 120)⟩,⟨⟨Z505,(R (R Z4861 u32 32) u96 96),Z505,Z505⟩,⟨Z1281,Z6646,Z1281,Z1281⟩,⟨Z2034,(R (R Z7377 u16 16) u80 80),Z2034,Z2034⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5353 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1471,Z6944,Z1471,Z1471⟩,⟨(R u107 Z2240 107),Z7618,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1036 u92 92),Z5986,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1772,Z7158,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z7809,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z365,(R (R Z4331 u32 32) u96 96),Z365,Z365⟩,⟨Z1147,Z6314,Z1147,Z1147⟩,⟨(R u109 Z1931 109),(R (R Z7307 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2746 56)⟩,⟨⟨(R u107 Z547 107),Z4939,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1310 28),(R (R Z6732 u16 16) u80 80),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2056,Z7409,Z2056,Z2056⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,(R (R Z5465 u32 32) u96 96),Z930,Z930⟩,⟨Z1506,Z6977,Z1506,Z1506⟩,⟨(R u45 Z2299 45),Z7657,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z273,Z3776,Z273,Z273⟩,⟨(R Z1094 u87 87),Z6066,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1818 107),Z7191,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2551 113)⟩,⟨⟨Z398,(R (R Z4553 u32 32) u96 96),Z398,Z398⟩,⟨(R u23 Z1164 23),Z6394,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1972,(R (R Z7327 u16 16) u80 80),Z1972,Z1972⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5002 u32 32) u96 96),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1327,Z6781,Z1327,Z1327⟩,⟨Z2082,Z7432,Z2082,Z2082⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),(R Z5091 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u28 Z1364 28),(R (R Z6901 u16 16) u80 80),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2196,Z7486,Z2196,Z2196⟩⟩,⟨⟨Z175,Z3620,Z175,Z175⟩,⟨Z992,(R (R Z5666 u32 32) u96 96),Z992,Z992⟩,⟨(R u23 Z1583 23),Z7027,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2336 45),Z7707,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3861,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1114,Z6186,Z1114,Z1114⟩,⟨Z1870,Z7242,Z1870,Z1870⟩,Z2626⟩,⟨⟨Z472,(R (R Z4741 u32 32) u96 96),Z472,Z472⟩,⟨Z1239,Z6582,Z1239,Z1239⟩,⟨Z1995,(R (R Z7362 u16 16) u80 80),Z1995,Z1995⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z5212 u32 32) u96 96),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z6928 u16 16) u80 80),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u43 Z2223 43),Z7584,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z193,Z3682,Z193,Z193⟩,⟨Z1008,(R (R Z5768 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1744,Z7076,Z1744,Z1744⟩,⟨(R u49 Z2505 49),Z7779,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z348,(R (R (R Z4149 u32 32) u78 78) u96 96),Z348,Z348⟩,⟨Z1133,(R (R Z6261 u16 16) u80 80),Z1133,Z1133⟩,⟨Z1889,(R (R Z7293 u16 16) u80 80),Z1889,Z1889⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z510 u78 78),(R Z4871 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1287,Z6666,Z1287,Z1287⟩,⟨(R Z2043 u111 111),(R (R Z7383 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨Z87,Z3498,Z87,Z87⟩,⟨Z904,(R (R Z5373 u32 32) u96 96),Z904,Z904⟩,⟨Z1477,Z6960,Z1477,Z1477⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7628,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z255,Z3759,Z255,Z255⟩,⟨(R Z1040 u92 92),Z6006,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1778,(R (R Z7174 u16 16) u80 80),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z7833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4431 u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1152 23),Z6334,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1949,(R (R Z7313 u16 16) u80 80),Z1949,Z1949⟩,(R u126 Z2768 126)⟩,⟨⟨(R u107 Z556 107),Z4946,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1315,(R (R Z6765 u16 16) u80 80),Z1315,Z1315⟩,⟨Z2060,Z7415,Z2060,Z2060⟩,(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨⟨Z139,Z3557,Z139,Z139⟩,⟨Z934,Z5482,Z934,Z934⟩,⟨(R Z1516 u125 125),Z6990,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2309 45),Z7663,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z285,Z3816,Z285,Z285⟩,⟨Z1098,Z6090,Z1098,Z1098⟩,⟨(R u107 Z1830 107),Z7198,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z403 u80 80),(R (R Z4557 u32 32) u96 96),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u23 Z1168 23),Z6466,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1979,(R (R Z7332 u16 16) u80 80),Z1979,Z1979⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z618,(R (R Z5012 u32 32) u96 96),Z618,Z618⟩,⟨Z1341,Z6801,Z1341,Z1341⟩,⟨(R (R Z2100 u112 112) u120 120),Z7441,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z696,(R Z5096 u78 78),Z696,Z696⟩,⟨Z1398,Z6908,Z1398,Z1398⟩,⟨Z2201,Z7509,Z2201,Z2201⟩⟩,⟨⟨Z179,Z3637,Z179,Z179⟩,⟨Z996,(R (R Z5709 u32 32) u96 96),Z996,Z996⟩,⟨Z1610,Z7047,Z1610,Z1610⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7723,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨Z1121,Z6206,Z1121,Z1121⟩,⟨Z1877,Z7260,Z1877,Z1877⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z483,(R (R Z4774 u32 32) u96 96),Z483,Z483⟩,⟨(R (R Z1253 u96 96) u120 120),Z6606,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2018,(R (R Z7366 u16 16) u80 80),Z2018,Z2018⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z776 u111 111),(R (R Z5268 u32 32) u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z6934,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2228 107),Z7600,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1019,Z5907,Z1019,Z1019⟩,⟨Z1749,Z7102,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z7787,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4166 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1138,(R (R Z6274 u16 16) u80 80),Z1138,Z1138⟩,⟨(R u45 Z1899 45),(R (R Z7298 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u43 Z522 43),(R Z4906 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1301,Z6690,Z1301,Z1301⟩,⟨(R Z2048 u111 111),(R (R Z7388 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R (R (R Z5377 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨Z1493,Z6965,Z1493,Z1493⟩,⟨(R u43 Z2249 43),Z7639,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u23 Z1057 23),Z6022,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1782,(R (R Z7179 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z7843,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z382,(R (R Z4475 u32 32) u96 96),Z382,Z382⟩,⟨(R u23 Z1156 23),Z6358,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1959,(R (R Z7317 u16 16) u80 80),Z1959,Z1959⟩,(R u126 Z2778 126)⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨(R u28 Z1319 28),(R (R Z6771 u16 16) u80 80),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2064,Z7420,Z2064,Z2064⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨Z159,Z3572,Z159,Z159⟩,⟨Z970,(R (R Z5608 u32 32) u96 96),Z970,Z970⟩,⟨Z1524,Z7004,Z1524,Z1524⟩,⟨(R u109 Z2314 109),Z7670,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3827,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,Z6110,Z1102,Z1102⟩,⟨Z1841,Z7216,Z1841,Z1841⟩,Z2575⟩,⟨⟨(R u1 Z414 1),(R (R Z4562 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1172 23),Z6482,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1983,(R (R Z7337 u16 16) u80 80),Z1983,Z1983⟩,(R u56 Z2846 56)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1351,Z6824,Z1351,Z1351⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7456,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R Z5066 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1356 u92 92),Z6869,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,Z7474,Z2155,Z2155⟩⟩,⟨⟨Z164,Z3589,Z164,Z164⟩,⟨(R Z984 u87 87),(R (R Z5653 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1541 u32 32) u62 62),Z7011,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u109 Z2326 109),Z7678,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3832,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1107,Z6138,Z1107,Z1107⟩,⟨Z1858,Z7229,Z1858,Z1858⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z443 65),(R (R Z4567 u32 32) u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z6514,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1988,(R (R Z7344 u16 16) u80 80),Z1988,Z1988⟩,(R u56 Z2856 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3405,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1407 u92 92),(R (R Z6919 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,Z7552,Z2206,Z2206⟩⟩,⟨⟨Z185,Z3654,Z185,Z185⟩,⟨Z1001,(R (R Z5753 u32 32) u96 96),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7059 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z7769,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z330,(R (R Z4012 u32 32) u96 96),Z330,Z330⟩,⟨Z1126,Z6226,Z1126,Z1126⟩,⟨Z1882,Z7280,Z1882,Z1882⟩,Z2670⟩,⟨⟨Z499,(R (R Z4849 u32 32) u96 96),Z499,Z499⟩,⟨Z1276,Z6634,Z1276,Z1276⟩,⟨Z2028,(R (R Z7372 u16 16) u80 80),Z2028,Z2028⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5317 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1467,Z6941,Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z7607,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1028,Z5970,Z1028,Z1028⟩,⟨Z1769,Z7140,Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z7798,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z359,(R (R Z4276 u32 32) u96 96),Z359,Z359⟩,⟨Z1144,Z6298,Z1144,Z1144⟩,⟨(R u109 Z1924 109),(R (R Z7303 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u43 Z532 43),(R Z4915 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1307,Z6722,Z1307,Z1307⟩,⟨Z2053,(R (R Z7395 u16 16) u80 80),Z2053,Z2053⟩,(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,(R (R Z5444 u32 32) u96 96),Z924,Z924⟩,⟨Z1500,Z6973,Z1500,Z1500⟩,⟨(R u107 Z2272 107),Z7654,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z268,Z3771,Z268,Z268⟩,⟨(R Z1090 u87 87),Z6046,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1801 43),(R (R Z7186 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2548⟩,⟨⟨Z391,(R (R Z4515 u32 32) u96 96),Z391,Z391⟩,⟨(R u23 Z1161 23),Z6382,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1967,(R (R Z7324 u16 16) u80 80),Z1967,Z1967⟩,(R u56 Z2790 56)⟩,⟨⟨Z606,(R (R Z4992 u32 32) u96 96),Z606,Z606⟩,⟨Z1324,(R (R Z6776 u16 16) u80 80),Z1324,Z1324⟩,⟨(R u56 Z2069 56),Z7429,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z677,(R Z5079 u78 78),Z677,Z677⟩,⟨Z1360,Z6889,Z1360,Z1360⟩,⟨Z2176,Z7481,Z2176,Z2176⟩⟩,⟨⟨Z172,Z3602,Z172,Z172⟩,⟨Z989,(R (R Z5663 u32 32) u96 96),Z989,Z989⟩,⟨(R u126 Z1563 126),Z7018,(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u45 Z2331 45),Z7698,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3858,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1111,(R (R Z6170 u16 16) u80 80),Z1111,Z1111⟩,⟨Z1866,Z7235,Z1866,Z1866⟩,(R u113 Z2614 113)⟩,⟨⟨Z459,(R (R (R Z4571 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨(R u56 Z1214 56),Z6570,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1992,(R (R Z7349 u16 16) u80 80),Z1992,Z1992⟩,(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z762,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z762,Z762⟩,⟨(R Z1411 u92 92),(R (R Z6925 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2216 43),Z7574,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z190,Z3675,Z190,Z190⟩,⟨Z1005,(R (R Z5761 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7063 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z7776,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z341,(R (R Z4083 u32 32) u96 96),Z341,Z341⟩,⟨Z1130,(R (R Z6246 u16 16) u80 80),Z1130,Z1130⟩,⟨Z1886,Z7285,Z1886,Z1886⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R Z506 u78 78),(R (R Z4862 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1283,Z6654,Z1283,Z1283⟩,⟨Z2035,(R (R Z7378 u16 16) u80 80),Z2035,Z2035⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z5355,Z883,Z883⟩,⟨Z1472,Z6950,Z1472,Z1472⟩,⟨(R (R u107 Z2241 107) u111 111),Z7619,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z244,Z3737,Z244,Z244⟩,⟨(R Z1037 u92 92),Z5994,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1774,Z7159,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z7812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z366,(R (R Z4332 u32 32) u96 96),Z366,Z366⟩,⟨(R u23 Z1149 23),Z6318,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1936 109),(R (R Z7308 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u56 Z2747 56)⟩,⟨⟨(R u107 Z548 107),Z4941,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1311 28),Z6736,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u56 Z2057 56),Z7411,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,(R (R Z5466 u32 32) u96 96),Z931,Z931⟩,⟨Z1509,Z6978,Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z7658,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z276,Z3810,Z276,Z276⟩,⟨Z1095,Z6074,Z1095,Z1095⟩,⟨(R u107 Z1819 107),Z7193,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z400 u80 80),(R (R Z4554 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u23 Z1165 23),Z6434,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1973,(R (R Z7328 u16 16) u80 80),Z1973,Z1973⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R Z615 u92 92),Z5003,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1338,Z6784,Z1338,Z1338⟩,⟨Z2088,Z7435,Z2088,Z2088⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R (R Z5092 u32 32) u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1365 28),Z6904,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2197,Z7492,Z2197,Z2197⟩⟩,⟨⟨Z176,Z3632,Z176,Z176⟩,⟨Z993,(R (R (R Z5667 u32 32) u96 96) u112 112),Z993,Z993⟩,⟨Z1584,Z7031,Z1584,Z1584⟩,⟨(R u45 Z2338 45),Z7708,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z315,Z3862,Z315,Z315⟩,⟨Z1115,Z6190,Z1115,Z1115⟩,⟨Z1874,Z7244,Z1874,Z1874⟩,Z2628⟩,⟨⟨Z475,Z4743,Z475,Z475⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z6586,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z1996,(R (R Z7363 u16 16) u80 80),Z1996,Z1996⟩,(R u49 Z2911 49)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z5237 u32 32) u96 96),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u28 Z1421 28),(R (R Z6929 u16 16) u80 80),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2224 43),Z7586,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1009 28),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1745,Z7086,Z1745,Z1745⟩,⟨(R u113 Z2506 113),Z7782,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1134,(R (R Z6262 u16 16) u80 80),Z1134,Z1134⟩,⟨Z1890,(R (R Z7294 u16 16) u80 80),Z1890,Z1890⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z511 u78 78),(R Z4878 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1292,Z6674,Z1292,Z1292⟩,⟨(R Z2044 u111 111),(R (R Z7384 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2999⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z905,(R (R Z5374 u32 32) u96 96),Z905,Z905⟩,⟨Z1487,Z6962,Z1487,Z1487⟩,⟨(R u43 Z2246 43),Z7634,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z256,Z3760,Z256,Z256⟩,⟨(R Z1041 u92 92),Z6010,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1779,(R (R Z7175 u16 16) u80 80),Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z7834,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4432 u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1153 23),Z6338,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1950,(R (R Z7314 u16 16) u80 80),Z1950,Z1950⟩,(R u126 Z2769 126)⟩,⟨⟨(R u107 Z557 107),Z4954,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1316,(R (R Z6766 u16 16) u80 80),Z1316,Z1316⟩,⟨(R u56 Z2061 56),Z7417,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨Z141,Z3559,Z141,Z141⟩,⟨Z936,(R (R Z5588 u32 32) u96 96),Z936,Z936⟩,⟨(R Z1517 u125 125),Z7001,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u45 Z2310 45),Z7664,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z286,Z3817,Z286,Z286⟩,⟨Z1099,Z6094,Z1099,Z1099⟩,⟨Z1833,Z7200,Z1833,Z1833⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z404 u80 80),(R (R Z4559 u32 32) u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u23 Z1169 23),Z6470,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1980,(R (R Z7334 u16 16) u80 80),Z1980,Z1980⟩,(R u56 Z2841 56)⟩,⟨⟨(R u45 Z622 45),(R (R Z5013 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1342,Z6809,Z1342,Z1342⟩,⟨(R (R Z2101 u112 112) u120 120),Z7442,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z697 u16 16),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1399,Z6913,Z1399,Z1399⟩,⟨Z2202,Z7520,Z2202,Z2202⟩⟩,⟨⟨Z181,Z3639,Z181,Z181⟩,⟨(R u28 Z997 28),(R (R Z5710 u32 32) u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u127 Z1611 127),(R (R Z7053 u16 16) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7724,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u23 Z319 23),Z3875,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1122,Z6210,Z1122,Z1122⟩,⟨Z1878,Z7261,Z1878,Z1878⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z484,(R (R Z4789 u32 32) u96 96),Z484,Z484⟩,⟨Z1254,Z6614,Z1254,Z1254⟩,⟨Z2020,(R (R Z7367 u16 16) u80 80),Z2020,Z2020⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5269 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z6935,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2229 107),Z7601,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1021,Z5954,Z1021,Z1021⟩,⟨Z1754,Z7109,Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z7788,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,(R Z4168 u78 78),Z353,Z353⟩,⟨Z1139,(R (R Z6278 u16 16) u80 80),Z1139,Z1139⟩,⟨(R u45 Z1904 45),(R (R Z7299 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u43 Z525 43),(R Z4909 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1302,Z6694,Z1302,Z1302⟩,⟨Z2049,(R (R Z7389 u16 16) u80 80),Z2049,Z2049⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z920,Z5382,Z920,Z920⟩,⟨Z1494,Z6966,Z1494,Z1494⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7640,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z263,Z3764,Z263,Z263⟩,⟨Z1067,Z6030,Z1067,Z1067⟩,⟨Z1784,(R (R Z7180 u16 16) u80 80),Z1784,Z1784⟩,(R u49 Z2529 49)⟩,⟨⟨Z383,(R (R Z4476 u32 32) u96 96),Z383,Z383⟩,⟨(R u23 Z1157 23),Z6366,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1962,(R (R Z7318 u16 16) u80 80),Z1962,Z1962⟩,Z2779⟩,⟨⟨(R u28 Z573 28),(R (R Z4981 u32 32) u96 96),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1320 28),(R (R Z6772 u16 16) u80 80),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u56 Z2065 56),Z7421,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨Z160,Z3575,Z160,Z160⟩,⟨Z971,(R (R Z5609 u32 32) u96 96),Z971,Z971⟩,⟨Z1525,Z7005,Z1525,Z1525⟩,⟨(R u109 Z2315 109),Z7673,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3828,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1103,Z6114,Z1103,Z1103⟩,⟨Z1849,Z7218,Z1849,Z1849⟩,(R u49 Z2578 49)⟩,⟨⟨Z429,(R (R Z4563 u32 32) u96 96),Z429,Z429⟩,⟨(R u23 Z1173 23),Z6486,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1984,(R (R Z7338 u16 16) u80 80),Z1984,Z1984⟩,(R u56 Z2847 56)⟩,⟨⟨(R u45 Z634 45),Z5021,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1352,Z6837,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7457,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 Z663 109),(R Z5076 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1357 u92 92),(R (R Z6885 u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2170,Z7475,Z2170,Z2170⟩⟩,⟨⟨Z165,Z3591,Z165,Z165⟩,⟨(R Z985 u87 87),Z5654,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1545 u32 32) u62 62),Z7012,(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7679,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1108,Z6150,Z1108,Z1108⟩,⟨Z1862,Z7232,Z1862,Z1862⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4568 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u23 Z1207 23),Z6518,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1989,(R (R Z7345 u16 16) u80 80),Z1989,Z1989⟩,(R u56 Z2859 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z749 u16 16),(R (R (R Z5149 u32 32) u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z6920 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2212 43),Z7569,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z1002,(R (R Z5754 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7060 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7771,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z331,Z4059,Z331,Z331⟩,⟨Z1127,(R (R Z6234 u16 16) u80 80),Z1127,Z1127⟩,⟨Z1883,Z7281,Z1883,Z1883⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z500,(R (R Z4859 u32 32) u96 96),Z500,Z500⟩,⟨Z1278,Z6638,Z1278,Z1278⟩,⟨Z2029,(R (R Z7373 u16 16) u80 80),Z2029,Z2029⟩,(R Z2971 u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5342 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,Z6942,Z1468,Z1468⟩,⟨(R u107 Z2238 107),Z7608,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1031,Z5974,Z1031,Z1031⟩,⟨Z1770,Z7142,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z7803,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,(R (R Z4329 u32 32) u96 96),Z360,Z360⟩,⟨Z1145,Z6302,Z1145,Z1145⟩,⟨(R u109 Z1925 109),(R (R Z7304 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734⟩,⟨⟨(R u107 Z542 107),(R (R Z4916 u78 78) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1308 28),Z6723,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2054,Z7399,Z2054,Z2054⟩,(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,(R (R Z5454 u32 32) u96 96),Z926,Z926⟩,⟨Z1503,Z6975,Z1503,Z1503⟩,⟨(R u107 Z2277 107),Z7655,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z270,Z3773,Z270,Z270⟩,⟨(R Z1091 u87 87),Z6054,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1802 43),Z7189,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2549 113)⟩,⟨⟨Z392,(R (R Z4516 u32 32) u96 96),Z392,Z392⟩,⟨(R u23 Z1162 23),Z6386,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1969,(R (R Z7325 u16 16) u80 80),Z1969,Z1969⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4993,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1325,(R (R Z6777 u16 16) u80 80),Z1325,Z1325⟩,⟨Z2076,Z7430,Z2076,Z2076⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z688,(R Z5080 u78 78),Z688,Z688⟩,⟨(R u28 Z1361 28),Z6892,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2177,Z7483,Z2177,Z2177⟩⟩,⟨⟨Z173,Z3603,Z173,Z173⟩,⟨Z990,(R (R Z5664 u32 32) u96 96),Z990,Z990⟩,⟨(R (R Z1566 u78 78) u96 96),Z7022,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2333 45),Z7699,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨Z1112,Z6174,Z1112,Z1112⟩,⟨Z1867,Z7236,Z1867,Z1867⟩,(R u113 Z2616 113)⟩,⟨⟨Z466,(R (R (R Z4572 u32 32) u96 96) u112 112),Z466,Z466⟩,⟨(R u56 Z1217 56),Z6574,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1993,(R (R Z7350 u16 16) u80 80),Z1993,Z1993⟩,(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z764,(R Z5166 u78 78),Z764,Z764⟩,⟨Z1412,(R (R Z6926 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u43 Z2219 43),Z7576,(R u43 Z2219 43),(R u43 Z2219 43)⟩⟩,⟨⟨Z191,Z3677,Z191,Z191⟩,⟨(R u28 Z1006 28),(R (R Z5762 u32 32) u96 96),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1731,(R (R Z7065 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z7777,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z344,(R (R Z4084 u32 32) u96 96),Z344,Z344⟩,⟨Z1131,(R (R Z6250 u16 16) u80 80),Z1131,Z1131⟩,⟨Z1887,Z7287,Z1887,Z1887⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4863 u32 32) u96 96) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1284,Z6658,Z1284,Z1284⟩,⟨Z2038,(R (R Z7379 u16 16) u80 80),Z2038,Z2038⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,Z5357,Z894,Z894⟩,⟨Z1473,Z6954,Z1473,Z1473⟩,⟨(R u43 Z2243 43),Z7620,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1038,Z5998,Z1038,Z1038⟩,⟨Z1775,Z7160,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z7818,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z369,(R (R Z4429 u32 32) u96 96),Z369,Z369⟩,⟨(R u23 Z1150 23),Z6326,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1939,(R (R Z7311 u16 16) u80 80),Z1939,Z1939⟩,(R u56 Z2750 56)⟩,⟨⟨(R u107 Z551 107),(R (R Z4942 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1312,Z6762,Z1312,Z1312⟩,⟨Z2058,Z7412,Z2058,Z2058⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,(R (R Z5467 u32 32) u96 96),Z932,Z932⟩,⟨(R Z1514 u125 125),Z6980,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u45 Z2301 45),Z7661,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z277,Z3813,Z277,Z277⟩,⟨Z1096,Z6082,Z1096,Z1096⟩,⟨(R u107 Z1827 107),Z7196,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z401 u80 80),(R (R Z4555 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u23 Z1166 23),Z6450,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1975,(R (R Z7329 u16 16) u80 80),Z1975,Z1975⟩,(R u127 Z2827 127)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5004,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1339,Z6788,Z1339,Z1339⟩,⟨(R (R Z2096 u112 112) u120 120),Z7438,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),(R Z5093 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1386,Z6905,Z1386,Z1386⟩,⟨Z2199,Z7503,Z2199,Z2199⟩⟩,⟨⟨Z177,Z3633,Z177,Z177⟩,⟨(R u28 Z994 28),Z5672,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u23 Z1586 23),Z7032,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2360 109),Z7716,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u23 Z316 23),Z3863,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1116,Z6198,Z1116,Z1116⟩,⟨Z1875,Z7246,Z1875,Z1875⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z477,(R Z4746 u112 112),Z477,Z477⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6590,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2008,(R (R Z7364 u16 16) u80 80),Z2008,Z2008⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z5248 u32 32) u96 96),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R Z6930 u16 16) u80 80),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2225 43),Z7597,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1016,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1016,Z1016⟩,⟨Z1746,Z7098,Z1746,Z1746⟩,⟨(R u113 Z2507 113),Z7783,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4151 u32 32) u78 78) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1135,(R (R Z6266 u16 16) u80 80),Z1135,Z1135⟩,⟨(R u45 Z1892 45),(R (R Z7295 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49)⟩,⟨⟨Z512,(R Z4904 u78 78),Z512,Z512⟩,⟨Z1293,Z6678,Z1293,Z1293⟩,⟨(R Z2046 u111 111),(R (R Z7385 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R (R Z5375 u32 32) u96 96),Z906,Z906⟩,⟨Z1488,Z6963,Z1488,Z1488⟩,⟨(R u43 Z2247 43),Z7637,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z258,Z3761,Z258,Z258⟩,⟨Z1042,Z6014,Z1042,Z1042⟩,⟨Z1780,(R (R Z7176 u16 16) u80 80),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z7835,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4473 u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1154 23),Z6342,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1955,(R (R Z7315 u16 16) u80 80),Z1955,Z1955⟩,Z2770⟩,⟨⟨(R u107 Z558 107),(R (R Z4956 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1317,(R (R Z6767 u16 16) u80 80),Z1317,Z1317⟩,⟨Z2062,Z7418,Z2062,Z2062⟩,(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨Z152,Z3560,Z152,Z152⟩,⟨(R u23 Z941 23),Z5589,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1518 u125 125),Z7002,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u45 Z2311 45),Z7668,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,⟨Z1100,Z6102,Z1100,Z1100⟩,⟨Z1837,Z7204,Z1837,Z1837⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z405 u80 80),(R (R Z4560 u32 32) u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u23 Z1170 23),Z6474,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1981,(R (R Z7335 u16 16) u80 80),Z1981,Z1981⟩,(R u56 Z2843 56)⟩,⟨⟨(R u45 Z625 45),(R (R Z5014 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1343,Z6810,Z1343,Z1343⟩,⟨Z2102,Z7453,Z2102,Z2102⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R (R (R Z5128 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨Z1400,Z6915,Z1400,Z1400⟩,⟨Z2203,Z7531,Z2203,Z2203⟩⟩,⟨⟨Z182,Z3641,Z182,Z182⟩,⟨(R u28 Z998 28),(R (R Z5711 u32 32) u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u127 Z1614 127),(R (R Z7054 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7725,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3881,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1123,Z6214,Z1123,Z1123⟩,⟨Z1879,Z7263,Z1879,Z1879⟩,(R u56 Z2647 56)⟩,⟨⟨Z488,(R (R Z4803 u32 32) u96 96),Z488,Z488⟩,⟨Z1255,Z6618,Z1255,Z1255⟩,⟨Z2021,(R (R Z7368 u16 16) u80 80),Z2021,Z2021⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5270 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z6937,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2230 107),Z7602,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1022,Z5958,Z1022,Z1022⟩,⟨Z1755,Z7112,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z7789,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,(R (R Z4214 u32 32) u96 96),Z354,Z354⟩,⟨Z1140,(R (R Z6282 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u45 Z1905 45),(R (R Z7300 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u43 Z528 43),(R Z4910 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1304,Z6713,Z1304,Z1304⟩,⟨Z2050,(R (R Z7390 u16 16) u80 80),Z2050,Z2050⟩,(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3527,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z921,Z5391,Z921,Z921⟩,⟨Z1495,Z6967,Z1495,Z1495⟩,⟨(R u43 Z2251 43),Z7641,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z264,Z3765,Z264,Z264⟩,⟨Z1076,Z6034,Z1076,Z1076⟩,⟨(R u43 Z1789 43),(R (R Z7182 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2530 49)⟩,⟨⟨Z385,(R Z4496 u112 112),Z385,Z385⟩,⟨(R u23 Z1158 23),Z6370,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1964,(R (R Z7320 u16 16) u80 80),Z1964,Z1964⟩,(R u126 Z2780 126)⟩,⟨⟨(R u28 Z579 28),Z4982,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1321 28),(R (R Z6773 u16 16) u80 80),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u56 Z2066 56),Z7425,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨Z161,Z3581,Z161,Z161⟩,⟨Z972,(R (R Z5610 u32 32) u96 96),Z972,Z972⟩,⟨Z1527,Z7006,Z1527,Z1527⟩,⟨(R u109 Z2317 109),Z7674,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z296,Z3829,Z296,Z296⟩,⟨Z1104,Z6122,Z1104,Z1104⟩,⟨Z1850,Z7223,Z1850,Z1850⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z434 65),(R (R Z4564 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1174 23),Z6498,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1985,(R (R Z7339 u16 16) u80 80),Z1985,Z1985⟩,(R u56 Z2850 56)⟩,⟨⟨(R u45 Z637 45),Z5030,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1353,Z6849,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7458,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),(R Z5077 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1358,Z6886,Z1358,Z1358⟩,⟨Z2173,Z7476,Z2173,Z2173⟩⟩,⟨⟨Z166,Z3598,Z166,Z166⟩,⟨Z986,Z5655,Z986,Z986⟩,⟨(R u126 Z1552 126),Z7013,(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨Z2329,Z7682,Z2329,Z2329⟩⟩,⟨⟨(R u23 Z303 23),Z3848,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1109,Z6158,Z1109,Z1109⟩,⟨Z1863,Z7233,Z1863,Z1863⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6522,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1990,(R (R Z7347 u16 16) u80 80),Z1990,Z1990⟩,(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z750,(R (R (R Z5150 u32 32) u78 78) u96 96),Z750,Z750⟩,⟨(R Z1409 u92 92),(R (R Z6921 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2213 43),Z7571,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z187,Z3661,Z187,Z187⟩,⟨(R u28 Z1003 28),(R (R Z5755 u32 32) u96 96),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7061 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7772,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z333,(R (R Z4081 u32 32) u96 96),Z333,Z333⟩,⟨Z1128,(R (R Z6238 u16 16) u80 80),Z1128,Z1128⟩,⟨Z1884,Z7283,Z1884,Z1884⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z501,(R (R Z4860 u32 32) u96 96),Z501,Z501⟩,⟨Z1279,Z6642,Z1279,Z1279⟩,⟨Z2032,(R (R Z7375 u16 16) u80 80),Z2032,Z2032⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5352,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1470,Z6943,Z1470,Z1470⟩,⟨(R u107 Z2239 107),Z7612,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1034,Z5982,Z1034,Z1034⟩,⟨Z1771,Z7147,Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z7808,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z363,(R (R Z4330 u32 32) u96 96),Z363,Z363⟩,⟨Z1146,Z6306,Z1146,Z1146⟩,⟨(R u109 Z1930 109),(R (R Z7305 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2737 56)⟩,⟨⟨(R u107 Z545 107),(R (R Z4927 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1309 28),Z6725,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u56 Z2055 56),Z7406,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R (R Z5464 u32 32) u96 96),Z927,Z927⟩,⟨Z1504,Z6976,Z1504,Z1504⟩,⟨(R (R Z2294 u112 112) u124 124),Z7656,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z272,Z3774,Z272,Z272⟩,⟨Z1093,Z6058,Z1093,Z1093⟩,⟨(R u107 Z1815 107),Z7190,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2550 113)⟩,⟨⟨Z395,(R Z4536 u112 112),Z395,Z395⟩,⟨(R u23 Z1163 23),Z6390,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1970,(R (R Z7326 u16 16) u80 80),Z1970,Z1970⟩,(R u56 Z2793 56)⟩,⟨⟨(R Z613 u80 80),Z4994,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1326,Z6779,Z1326,Z1326⟩,⟨Z2079,Z7431,Z2079,Z2079⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z691,(R Z5082 u78 78),Z691,Z691⟩,⟨(R u28 Z1362 28),Z6895,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2178,Z7484,Z2178,Z2178⟩⟩,⟨⟨Z174,Z3613,Z174,Z174⟩,⟨(R u28 Z991 28),(R (R Z5665 u32 32) u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1572,Z7023,Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z7702,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3860,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1113,Z6178,Z1113,Z1113⟩,⟨Z1869,Z7241,Z1869,Z1869⟩,(R u113 Z2617 113)⟩,⟨⟨Z471,(R Z4733 u78 78),Z471,Z471⟩,⟨(R u56 Z1220 56),Z6578,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1994,(R (R Z7351 u16 16) u80 80),Z1994,Z1994⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z767,(R (R Z5198 u32 32) u96 96),Z767,Z767⟩,⟨(R u28 Z1416 28),(R (R Z6927 u16 16) u80 80),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2222 43),Z7579,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z192,Z3680,Z192,Z192⟩,⟨(R u28 Z1007 28),(R (R (R Z5763 u32 32) u96 96) u112 112),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1742,Z7073,Z1742,Z1742⟩,⟨(R u49 Z2502 49),Z7778,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4104 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1132,(R (R Z6258 u16 16) u80 80),Z1132,Z1132⟩,⟨Z1888,Z7288,Z1888,Z1888⟩,Z2681⟩,⟨⟨(R Z508 u78 78),Z4868,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1286,Z6662,Z1286,Z1286⟩,⟨Z2041,(R (R Z7381 u16 16) u80 80),Z2041,Z2041⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z902,(R (R Z5363 u32 32) u96 96),Z902,Z902⟩,⟨Z1475,Z6959,Z1475,Z1475⟩,⟨(R u43 Z2244 43),Z7623,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z249,Z3758,Z249,Z249⟩,⟨(R Z1039 u92 92),Z6002,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1776,(R (R Z7173 u16 16) u80 80),Z1776,Z1776⟩,⟨Z2522,Z7819,Z2522,Z2522⟩⟩,⟨⟨Z372,(R (R Z4430 u32 32) u96 96),Z372,Z372⟩,⟨(R u23 Z1151 23),Z6330,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1943,(R (R Z7312 u16 16) u80 80),Z1943,Z1943⟩,(R Z2759 u62 62)⟩,⟨⟨(R u107 Z554 107),Z4943,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1313,(R (R Z6764 u16 16) u80 80),Z1313,Z1313⟩,⟨(R u56 Z2059 56),Z7414,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,(R (R (R Z5468 u32 32) u96 96) u112 112),Z933,Z933⟩,⟨(R Z1515 u125 125),Z6988,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u45 Z2307 45),Z7662,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z283,Z3814,Z283,Z283⟩,⟨Z1097,Z6086,Z1097,Z1097⟩,⟨(R u107 Z1828 107),Z7197,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2554 113)⟩,⟨⟨Z402,(R (R Z4556 u32 32) u96 96),Z402,Z402⟩,⟨(R u23 Z1167 23),Z6458,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1976,(R (R Z7330 u16 16) u80 80),Z1976,Z1976⟩,(R u127 Z2830 127)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5006,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1340,Z6794,Z1340,Z1340⟩,⟨(R (R Z2099 u112 112) u120 120),Z7440,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),(R Z5094 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1397,Z6906,Z1397,Z1397⟩,⟨Z2200,Z7507,Z2200,Z2200⟩⟩,⟨⟨Z178,Z3635,Z178,Z178⟩,⟨Z995,(R (R Z5708 u32 32) u96 96),Z995,Z995⟩,⟨(R u23 Z1589 23),(R (R Z7037 u16 16) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7721,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u23 Z317 23),Z3866,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1119,Z6202,Z1119,Z1119⟩,⟨Z1876,Z7259,Z1876,Z1876⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z478,(R (R (R Z4758 u32 32) u78 78) u96 96),Z478,Z478⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z6594,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2017,(R (R Z7365 u16 16) u80 80),Z2017,Z2017⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z5258 u32 32) u96 96),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z6933,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2226 107),Z7599,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1018,(R Z5791 u112 112),Z1018,Z1018⟩,⟨Z1748,Z7101,Z1748,Z1748⟩,⟨(R u113 Z2508 113),Z7784,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4152 u32 32) u78 78) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1137,(R (R Z6270 u16 16) u80 80),Z1137,Z1137⟩,⟨(R u45 Z1898 45),(R (R Z7296 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u43 Z519 43),(R Z4905 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1296,Z6682,Z1296,Z1296⟩,⟨(R Z2047 u111 111),(R (R Z7386 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,(R (R Z5376 u32 32) u96 96),Z907,Z907⟩,⟨Z1490,Z6964,Z1490,Z1490⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7638,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨(R u23 Z1044 23),Z6018,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1781,(R (R Z7177 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z7837,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,(R (R Z4474 u32 32) u96 96),Z380,Z380⟩,⟨(R u23 Z1155 23),Z6354,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1956,(R (R Z7316 u16 16) u80 80),Z1956,Z1956⟩,(R u126 Z2777 126)⟩,⟨⟨Z559,Z4958,Z559,Z559⟩,⟨(R u28 Z1318 28),(R (R Z6770 u16 16) u80 80),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u56 Z2063 56),Z7419,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u128 (R u126 Z3200 126) 128)⟩⟩,⟨⟨⟨Z158,Z3561,Z158,Z158⟩,⟨Z960,(R (R Z5598 u32 32) u96 96),Z960,Z960⟩,⟨Z1519,Z7003,Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z7669,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z292,Z3826,Z292,Z292⟩,⟨Z1101,(R (R Z6106 u16 16) u80 80),Z1101,Z1101⟩,⟨Z1838,Z7215,Z1838,Z1838⟩,(R u113 Z2558 113)⟩,⟨⟨Z406,(R (R Z4561 u32 32) u96 96),Z406,Z406⟩,⟨(R u23 Z1171 23),Z6478,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1982,(R (R Z7336 u16 16) u80 80),Z1982,Z1982⟩,(R u56 Z2844 56)⟩,⟨⟨(R u45 Z627 45),(R (R Z5015 u32 32) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1350,Z6812,Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7455,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R Z5132 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1403,(R (R Z6917 u16 16) u80 80),Z1403,Z1403⟩,⟨Z2204,Z7532,Z2204,Z2204⟩⟩,⟨⟨Z183,Z3652,Z183,Z183⟩,⟨Z999,(R (R (R Z5712 u32 32) u96 96) u112 112),Z999,Z999⟩,⟨(R u127 Z1617 127),(R (R Z7055 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7727,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z322,(R (R Z4009 u32 32) u96 96),Z322,Z322⟩,⟨Z1124,Z6218,Z1124,Z1124⟩,⟨Z1880,Z7276,Z1880,Z1880⟩,(R u60 Z2648 60)⟩,⟨⟨Z489,(R (R Z4828 u32 32) u96 96),Z489,Z489⟩,⟨Z1266,Z6622,Z1266,Z1266⟩,⟨Z2025,(R (R Z7370 u16 16) u80 80),Z2025,Z2025⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5271 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u28 Z1434 28) u32 32),Z6938,(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨(R u107 Z2232 107),Z7603,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3712,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z5962,Z1025,Z1025⟩,⟨Z1756,Z7137,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z7791,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,(R (R Z4216 u32 32) u96 96),Z356,Z356⟩,⟨Z1142,(R (R Z6286 u16 16) u80 80),Z1142,Z1142⟩,⟨Z1913,(R (R Z7301 u16 16) u80 80),Z1913,Z1913⟩,(R u113 Z2720 113)⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1305,(R (R Z6715 u16 16) u80 80),Z1305,Z1305⟩,⟨Z2051,(R (R Z7392 u16 16) u80 80),Z2051,Z2051⟩,(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,(R (R Z5433 u32 32) u96 96),Z922,Z922⟩,⟨Z1497,Z6968,Z1497,Z1497⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7652,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z265,Z3767,Z265,Z265⟩,⟨Z1077,(R (R Z6038 u16 16) u80 80),Z1077,Z1077⟩,⟨(R u43 Z1792 43),(R (R Z7183 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2531 49)⟩,⟨⟨Z386,(R (R Z4513 u32 32) u96 96),Z386,Z386⟩,⟨(R u23 Z1159 23),Z6374,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1965,(R (R Z7321 u16 16) u80 80),Z1965,Z1965⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z587 u16 16),Z4985,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1322 28),(R (R Z6774 u16 16) u80 80),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2067,Z7427,Z2067,Z2067⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨Z162,Z3582,Z162,Z162⟩,⟨Z982,(R (R Z5611 u32 32) u96 96),Z982,Z982⟩,⟨Z1536,Z7007,Z1536,Z1536⟩,⟨(R u109 Z2322 109),Z7675,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3830,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1105,Z6126,Z1105,Z1105⟩,⟨Z1853,Z7225,Z1853,Z1853⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z437 65),(R (R Z4565 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z6506,Z1201,Z1201⟩,⟨Z1986,(R (R Z7340 u16 16) u80 80),Z1986,Z1986⟩,(R u56 Z2852 56)⟩,⟨⟨(R u109 Z657 109),(R Z5031 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1354 u92 92),Z6850,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7459,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39139 ok39139)
