import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s31319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451747) (lf 57349) (lf 57349)) (node (lf 1581225) (lf 9371846809433940754486) (lf 1581225) (lf 1581225)) (node (lf 5436465225) (lf 93469226123276) (lf 5436465225) (lf 5436465225)) (node (lf 17114718415) (lf 9002947964452679057476) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624500363) (lf 927851487487967304) (lf 13624500363) (lf 13624500363)) (node (lf 466985) (lf 1008911877969543232) (lf 466985) (lf 466985)) (node (lf 1826967) (lf 1153025967741452302) (lf 1826967) (lf 1826967)) (lf 1153056760913395896)) (node (node (lf 120957017735316) (lf 7600923336363444011038) (lf 120957017735316) (lf 120957017735316)) (node (lf 12953575609) (lf 101165807853624) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 1062953976402378814) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927)) (node (node (lf 31338833158153) (lf 7084369473998944649260) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 1071944681372106760) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 1153035864956862502) (lf 62129454227529) (lf 62129454227529)) (lf 3211625))) (node (node (node (lf 1597587) (lf 1144021519279570988) (lf 1597587) (lf 1597587)) (node (lf 3825623077) (lf 7600923351756606799930) (lf 3825623077) (lf 3825623077)) (node (lf 132505178595533) (lf 828755793682972684) (lf 132505178595533) (lf 132505178595533)) (node (lf 17248952559) (lf 1153052362329145452) (lf 17248952559) (lf 17248952559))) (node (node (lf 5435940877) (lf 1080977171206242382) (lf 5435940877) (lf 5435940877)) (node (lf 1126004372998078618) (lf 927853681746493516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843417) (lf 6567779561946705330196) (lf 1843417) (lf 1843417)) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 1008893186271871006) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 140751649783858) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 140753864228980) (lf 1892581) (lf 1892581)) (lf 3326251)) (node (node (lf 15637749897) (lf 837764097012875308) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 8781397851398063046664) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8707718980185845383210) (lf 7449976939) (lf 7449976939)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 864793393975787578) (lf 1006706695) (lf 1006706695)) (node (lf 34638441930791) (lf 927843786141843514) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 1062953972912341004) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 253975) (lf 139651063988348) (lf 253975) (lf 253975)) (node (lf 35738356244511) (lf 9372026966613175435342) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 765702107344224292) (lf 1827019) (lf 1827019)) (lf 9408965512754617893054)) (node (node (lf 1466531) (lf 8855256902879259574312) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 140752455336016) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069)) (lf 3457353)) (node (node (lf 24741897609229) (lf 9371846803936382615596) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 8707691939896383438856) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 1153035865762168882) (lf 68726792233005) (lf 68726792233005)) (lf 774708756708950046))) (node (node (node (lf 598025) (lf 918839888039215168) (lf 598025) (lf 598025)) (node (lf 100617327796375) (lf 7600977398250670227520) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 801728704132038670) (lf 680007) (lf 680007)) (lf 17249001717)) (node (node (lf 1269787) (lf 8264916051025648255006) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 140751649439752) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 936842191719497770) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 10847144912192639614982) (lf 900812292772921384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 6272532570977943535624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 1153049058962374692) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 1400975) (lf 9372026947921477763116) (lf 1400975) (lf 1400975)) (node (lf 100949364644899552838074382) (lf 1153035862943596552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 8781713129760258621496) (lf 69826572574799) (lf 69826572574799)) (lf 878296496611885096)))) (node (node (node (node (lf 1138821) (lf 900827139401121836) (lf 1138821) (lf 1138821)) (node (lf 16174817449) (lf 918834387863830582) (lf 16174817449) (lf 16174817449)) (node (lf 53331750395977) (lf 129753110380556) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1153055658179723332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797121270128132100) (lf 109964250021960) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953526441) (lf 1144019866925105216) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002143725928598) (lf 8781587005880947834894) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056315)) (node (node (lf 14765260948) (lf 864777998195752990) (lf 14765260948) (lf 14765260948)) (node (lf 17248559295) (lf 17181597856) (lf 17248559295) (lf 17248559295)) (node (lf 141302345474257) (lf 140750643003460) (lf 141302345474257) (lf 141302345474257)) (lf 3178789)) (node (node (lf 10920724715757726105608) (lf 7822239236948668891180) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8560262138234951729288) (lf 6567779555349635563528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 1153051258119880742) (lf 16175145191) (lf 16175145191)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 878307492667850806) (lf 4630585349) (lf 4630585349)) (node (lf 7852154917) (lf 864793391358541882) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556937) (lf 1062942977795899404) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347153)) (node (node (lf 149538950201356) (lf 1144027568137027662) (lf 149538950201356) (lf 149538950201356)) (node (lf 532539) (lf 954875279510765644) (lf 532539) (lf 532539)) (node (lf 761883) (lf 1153014973027663892) (lf 761883) (lf 761883)) (lf 14093884494345342271550)) (node (node (lf 8191210140077751713934) (lf 6862963506918730334248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 1044951124778221630) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 8781397866791225835556) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 10994736881380184383522) (lf 7600923344060025405484) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535388872717) (lf 7674611221371986198536) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 8560226092389193351210) (lf 16846266603) (lf 16846266603)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 927843788759089210) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 9371900854828492554298) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1044949469739221004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615636)) (node (node (lf 12282159251) (lf 7527028273677414498334) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 9372026969911710318676) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 936838893184614436) (lf 2056403) (lf 2056403)) (lf 141304358904033)) (node (node (lf 95119098552453) (lf 7600896320263237877800) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 87970057125896) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 7674701308757696561188) (lf 7852630117) (lf 7852630117)) (lf 3391821)) (node (node (lf 59926403964941) (lf 7822347323339725979692) (lf 59926403964941) (lf 59926403964941)) (node (lf 990906280989769924) (lf 7231979435594699227144) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307900154029) (lf 7674701319752812838968) (lf 130307900154029) (lf 130307900154029)) (lf 864780749256523806))) (node (node (node (lf 110512261111941) (lf 954868685058244672) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925142) (lf 918839885421969472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 140748226936846) (lf 974871) (lf 974871)) (lf 17248985321)) (node (node (lf 1302683) (lf 6863008537417445982238) (lf 1302683) (lf 1302683)) (node (lf 140200551866551) (lf 116011630624780) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 828760198708920370) (lf 14832804045) (lf 14832804045)) (lf 3375377)) (node (node (lf 12282290311) (lf 918826691282436136) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 1152999579059339272) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1153055656032239652) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 1958055) (lf 8855274924974350483510) (lf 1958055) (lf 1958055)) (node (lf 113813078204559) (lf 1153051256106614792) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 7674728344649111994430) (lf 16175194347) (lf 16175194347)) (lf 878307491728326696)))) (node (node (node (node (lf 1138823) (lf 954870334929666092) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 8855392018564662329398) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223437) (lf 855774093314916364) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792662171728) (lf 1153049061915164752) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671480971) (lf 1008918479804039244) (lf 10671480971) (lf 10671480971)) (node (lf 4228341803) (lf 9371900862525073948744) (lf 4228341803) (lf 4228341803)) (node (lf 729173) (lf 1153052356020912142) (lf 729173) (lf 729173)) (lf 17114816755)) (node (node (lf 10551960982613777399822) (lf 7600977379558972555294) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559265) (lf 950373881590972452) (lf 17248559265) (lf 17248559265)) (node (lf 141302345375905) (lf 1098992669026058320) (lf 141302345375905) (lf 141302345375905)) (lf 3162407)) (node (node (lf 11342766217) (lf 9371765739143089799212) (lf 11342766217) (lf 11342766217)) (node (lf 5302231115) (lf 8781388844198808289288) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 7231952432688632627242) (lf 15638241481) (lf 15638241481)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 927848737836482614) (lf 10000343173) (lf 10000343173)) (node (lf 3825508373) (lf 8855337977568157040698) (lf 3825508373) (lf 3825508373)) (node (lf 1008921229322191048) (lf 936846584397053964) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16175145169)) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 1024059) (lf 9372026965513663807564) (lf 1024059) (lf 1024059)) (node (lf 1007691) (lf 9002839851673342902292) (lf 1007691) (lf 1007691)) (lf 141304358985919)) (node (node (lf 123158188531870) (lf 7600833269868454576168) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907571875973) (lf 950373883738456132) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 8560054952304818077732) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 12550774955) (lf 864785694777147436) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 7674647250169005228040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1153051258388316202) (lf 16040943819) (lf 16040943819)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 1080966176089964602) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 1144016568390221882) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 140751447654412) (lf 134704470204565) (lf 134704470204565)) (lf 2089207)) (node (node (lf 819742003734659206) (lf 9371702681051725103134) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672799) (lf 87970057707528) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 140748495519780) (lf 2056347) (lf 2056347)) (lf 17248821441)) (node (node (lf 8412490009117514285188) (lf 9371783751342576058408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 828737101985054728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1153029267752779812) (lf 6778560549) (lf 6778560549)) (lf 3359055)) (node (node (lf 7315234829) (lf 8265096202707324796972) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472298815684) (lf 9002866866674037407752) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994218402152652) (lf 1153029269094957112) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 927848736225869854))) (node (node (node (lf 109962438189190) (lf 1080969474624847936) (lf 109962438189190) (lf 109962438189190)) (node (lf 1515577) (lf 8855365002464456196160) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 7674593210272011567118) (lf 1777863) (lf 1777863)) (lf 16443580601)) (node (node (lf 10671579283) (lf 9371765731446508404766) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 17181696012) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 855785095008075832) (lf 778319) (lf 778319)) (lf 3375385)) (node (node (lf 8486322021408760414342) (lf 9371873823335123632168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 738678308946083848) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 7674674288259443916838) (lf 15638257863) (lf 15638257863)) (lf 3375457)) (node (node (lf 16040583339) (lf 7527136373262611120182) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125265038) (lf 747675606019325964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 8707800055974254477374) (lf 140203907735759) (lf 140203907735759)) (lf 1008913530189774888)))) (node (node (node (node (lf 1204363) (lf 1080971124496269356) (lf 1204363) (lf 1204363)) (node (lf 1089971177395601554) (lf 9372026953419035902006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965257) (lf 1071946878649925644) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 1153052360450097232) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706439) (lf 1144026468625399884) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 1144024264971616328) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 828750302298963988) (lf 15101272277) (lf 15101272277)) (lf 16846250171)) (node (node (lf 88521357582479) (lf 8265069173412979130398) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 950357389318963242) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 1071986464424575084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506473)) (node (node (lf 101716168319113) (lf 7600896322462261133356) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 6789149491433807593480) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 8781478934883053535274) (lf 132506789159081) (lf 132506789159081)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 1080971125167358006) (lf 13221666949) (lf 13221666949)) (node (lf 958485) (lf 918836586887086138) (lf 958485) (lf 958485)) (node (lf 1080987069898653896) (lf 1062950674377408524) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443662515)) (node (node (lf 14295408787) (lf 1144037463741677664) (lf 14295408787) (lf 14295408787)) (node (lf 8389140525) (lf 8855446074954330406990) (lf 8389140525) (lf 8389140525)) (node (lf 1810643) (lf 1153035863748902932) (lf 1810643) (lf 1810643)) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 774711503206318120) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 1062963868517163088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 6789203550022498926628) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 15772115115) (lf 7822320301741961707564) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939109294114897932) (lf 7010591485112017682440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1153022671622438962) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 1122313) (lf 1144016570873266234) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 140753326931980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880247)) (node (node (lf 1261056275651919880) (lf 7379472335485979164702) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 140200686117051) (lf 950360685572194312) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 140748629737510) (lf 6510321741) (lf 6510321741)) (lf 3227907)) (node (node (lf 10846928731713944436742) (lf 8265006128515753967656) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259970569) (lf 140746615259144) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 9002947946860493013028) (lf 15638241445) (lf 15638241445)) (lf 3490127)) (node (node (lf 15906218149) (lf 8855446056262632734764) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 8560226073697495678984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 9002947957855609290808) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 89620801880094))) (node (node (node (lf 2885804043) (lf 1144019869408149568) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558569) (lf 8855392024062220468288) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 7674647253467540111374) (lf 2023635) (lf 2023635)) (lf 17248755897)) (node (node (lf 12550627467) (lf 837756400431480862) (lf 12550627467) (lf 12550627467)) (node (lf 9371810785588751548574) (lf 950352989795991572) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1827023) (lf 1098979474886524984) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 57727112241189) (lf 1080956277868068904) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 882793497022201864) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1153025969352065062) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 1071961176328683662) (lf 8855301946572114755638) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412365) (lf 1062927584632881164) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 1153049060707205182) (lf 16040943823) (lf 16040943823)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90119) (lf 864785697394393132) (lf 90119) (lf 90119)) (node (lf 1974441) (lf 7600977392753112088630) (lf 1974441) (lf 1974441)) (node (lf 62128917192783) (lf 104464342564876) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 1153035866970128452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 909820593553129611) (lf 954873085252239432) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362543145) (lf 9371954901322555981888) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 1153029266276384782) (lf 2023623) (lf 2023623)) (lf 1108019664322756792)) (node (node (lf 120957017735316) (lf 7822284265248361283614) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691389089) (lf 116012436684880) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 1071961175657136190) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)) (node (node (lf 57728185999397) (lf 7379517379178834346028) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 1098966279136378888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 8707908129171172032550) (lf 62129453998121) (lf 62129453998121)) (lf 3342697))) (node (node (node (lf 7158066364012550996100) (lf 837769597188259894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417829) (lf 7822284280641524072506) (lf 417829) (lf 417829)) (node (lf 123709085573321) (lf 855777391849848844) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194321) (lf 1153055660864077932) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435940873) (lf 1080977173353726030) (lf 5435940873) (lf 5435940873)) (node (lf 1126004372998013082) (lf 9371873843126332932172) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777865) (lf 6789140490831622602772) (lf 1777865) (lf 1777865)) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104918) (lf 1080950780309930014) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 950373882933149752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 6789149506826970382372) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 8560118005452542083208) (lf 9371783753541599313964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710789) (lf 1153012773199069192) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 1153025969620500522) (lf 7315742763) (lf 7315742763)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 878307492936286266) (lf 2617319431) (lf 2617319431)) (node (lf 34638307680295) (lf 9371873833230728282170) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 140750239547404) (lf 1728659) (lf 1728659)) (lf 8389566549)) (node (node (lf 450583) (lf 6346436652957855711262) (lf 450583) (lf 450583)) (node (lf 69823350956091) (lf 1144027563506499662) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 801730904363253796) (lf 2056415) (lf 2056415)) (lf 17249067249)) (node (node (lf 1351717) (lf 819747499480105000) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 140753059340392) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437)) (lf 3490121)) (node (node (lf 59926403964965) (lf 8265060173910305767468) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960662733) (lf 8781478916191355863048) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623630630988) (lf 1153049059901898802) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 878296495940796446))) (node (node (node (lf 4899282953) (lf 918841539252813888) (lf 4899282953) (lf 4899282953)) (node (lf 135801968418983) (lf 7822338327135587500096) (lf 135801968418983) (lf 135801968418983)) (node (lf 778263) (lf 855771899660582926) (lf 778263) (lf 778263)) (lf 16577896633)) (node (node (lf 2080595987) (lf 8855211861385427648542) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 140746615939080) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 1062942981286101034) (lf 15101305045) (lf 15101305045)) (lf 3178765)) (node (node (lf 12282306727) (lf 9371846801737359360040) (lf 12282306727) (lf 12282306727)) (node (lf 114912455614661) (lf 6789041405042750504968) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 8781713118765142343716) (lf 16443547813) (lf 16443547813)) (lf 3490133)) (node (node (lf 1958059) (lf 1144008871808827436) (lf 1958059) (lf 1958059)) (node (lf 131405666967751) (lf 8707908112678497615880) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503521126143666995278) (lf 9003074058645175894072) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 837761900606865448)))) (node (node (node (node (lf 1204357) (lf 918841537910636588) (lf 1204357) (lf 1204357)) (node (lf 131954281644200) (lf 9371864823832450269238) (lf 131954281644200) (lf 131954281644200)) (node (lf 62127843418185) (lf 17181179916) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 105565532897448) (lf 8855365006862502707272) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777753) (lf 1153035863346249742) (lf 1777753) (lf 1777753)) (lf 8523849851)) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 12953526433) (lf 17181696160) (lf 12953526433) (lf 12953526433)) (node (lf 123709890896033) (lf 1044949473497514064) (lf 123709890896033) (lf 123709890896033)) (lf 3227941)) (node (node (lf 11342766245) (lf 8264961094718503436332) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769480) (lf 6789140484234552836104) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 8560090984400371990570) (lf 15638257865) (lf 15638257865)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 900827140072210486) (lf 2483134469) (lf 2483134469)) (node (lf 466981) (lf 9371810782835944980538) (lf 466981) (lf 466981)) (node (lf 132505178579145) (lf 1071950177184858124) (lf 132505178579145) (lf 132505178579145)) (lf 17248952557)) (node (node (lf 149538950201352) (lf 1008922877850550356) (lf 149538950201352) (lf 149538950201352)) (node (lf 4362559533) (lf 9371900864724097204300) (lf 4362559533) (lf 4362559533)) (node (lf 680011) (lf 6789203541226405904404) (lf 680011) (lf 680011)) (lf 115457101795695841518534718)) (node (node (lf 12953329823) (lf 7084324435803647606824) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342661) (lf 1062965523287736382) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1153012775078117412) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 10994736873683535806474) (lf 7822284272944942678060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162573) (lf 8560054936911655288840) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 8707800044979138199594) (lf 15906726091) (lf 15906726091)) (lf 3473789))) (node (node (node (lf 11208302727) (lf 927848738104918074) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407757334) (lf 1008908579434659898) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1062963868517138444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 10671546503) (lf 7600815249972386922526) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 1144030862041382996) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1044925284241702948) (lf 1728667) (lf 1728667)) (lf 141304358904001)) (node (node (lf 125905692598437) (lf 7822257249148155150376) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 738665108095467528) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 8707718976887310499876) (lf 7315693637) (lf 7315693637)) (lf 3440973)) (node (node (lf 3020201997) (lf 8265069181109560524844) (lf 3020201997) (lf 3020201997)) (node (lf 1062963875027697860) (lf 7674701293364533772296) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 1153025970560024632) (lf 132507057823949) (lf 132507057823949)) (lf 878307491057238046))) (node (node (node (lf 92368171745412) (lf 954870336271843392) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076626847213796245654) (lf 9371864829330008408128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 7674584203072756809742) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248985305)) (node (node (lf 1269907) (lf 7084369466302363254814) (lf 1269907) (lf 1269907)) (node (lf 12819325087) (lf 116012436029452) (lf 12819325087) (lf 12819325087)) (node (lf 1810645) (lf 855781796473192498) (lf 1810645) (lf 1810645)) (lf 3440913)) (node (node (lf 15503646887) (lf 9371864816135868874792) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 6789068426640514777096) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 8560054953404329705510) (lf 7449927719) (lf 7449927719)) (lf 3490135)) (node (node (lf 1564815) (lf 837769594571014198) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 1153055654153191432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 8560172060188781084734) (lf 140203907735783) (lf 140203907735783)) (lf 900827139132686376)))) (node (node (node (node (lf 1204359) (lf 1008900885470511148) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 8855446061760190873654) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965261) (lf 936838887815544844) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792662138960) (lf 8781713142954398154832) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 113810124955787) (lf 1080976073842098252) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254906427) (lf 1008916276016054344) (lf 8254906427) (lf 8254906427)) (node (lf 6510288969) (lf 1153055654555844622) (lf 6510288969) (lf 6510288969)) (lf 17114816747)) (node (node (lf 10551960982613777367054) (lf 7822338308443889827870) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231119008) (lf 140751649669156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005191888) (lf 140751448309840) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211559)) (node (node (lf 12416524453) (lf 7084387488397454164012) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 9002749773083725561864) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 7674674290458467172394) (lf 15638241449) (lf 15638241449)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 954870335600754742) (lf 11074084997) (lf 11074084997)) (node (lf 7852204069) (lf 900822188377571386) (lf 7852204069) (lf 7852204069)) (node (lf 1080978823360118984) (lf 1098976173398310924) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17248952529)) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 8389091373) (lf 1144026463994871884) (lf 8389091373) (lf 8389091373)) (node (lf 614427) (lf 1153022669609173012) (lf 614427) (lf 614427)) (lf 141304358953199)) (node (node (lf 303139) (lf 7822194198753371848744) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1062965523690389572) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 8707628904894762926116) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 11611234443) (lf 9371810775139363586092) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 8781451894593591590920) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1153052357899960362) (lf 16040943787) (lf 16040943787)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1080971125435793466) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669491) (lf 7527172407557188288576) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1062977062656868364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023655)) (node (node (lf 3825393673) (lf 6715389548831227346974) (lf 3825393673) (lf 3825393673)) (node (lf 106115691405495) (lf 87970057805832) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 936839992696242214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564758318907584)) (node (node (lf 1026913085091496068) (lf 7379562412976084877352) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 855758700151930888) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8560226089090658467876) (lf 15906709733) (lf 15906709733)) (lf 3408207)) (node (node (lf 11611234469) (lf 8855392013067104190508) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 1153025967338799112) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 8560226100085774745656) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 954870333990141982))) (node (node (node (lf 109962438189188) (lf 1080971125838446656) (lf 109962438189188) (lf 109962438189188)) (node (lf 4362543159) (lf 927847084676726848) (lf 4362543159) (lf 4362543159)) (node (lf 2023641) (lf 6789167509130851991566) (lf 2023641) (lf 2023641)) (lf 16443449529)) (node (node (lf 10671579275) (lf 7084387480700872769566) (lf 10671579275) (lf 10671579275)) (node (lf 17114325175) (lf 950352989393338382) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 882806692772347960) (lf 1040479) (lf 1040479)) (lf 3408153)) (node (node (lf 1384489) (lf 954855488301465640) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 747685508200841224) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 8560118003799113007142) (lf 15638257831) (lf 15638257831)) (lf 3408225)) (node (node (lf 16040419471) (lf 7600923349557583544374) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 765690004797243404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 8781587032269226901566) (lf 17114734831) (lf 17114734831)) (lf 1080971124227833896)))) (node (node (node (node (lf 1335435) (lf 94568939749420) (lf 1335435) (lf 1335435)) (node (lf 1089973376418857106) (lf 1144014369366966326) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7584096337) (lf 140748494503948) (lf 7584096337) (lf 7584096337)) (node (lf 16175194349) (lf 1153055658985029712) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892837519) (lf 954876383787122766) (lf 13892837519) (lf 13892837519)) (node (lf 138001260109995) (lf 7822347340931912024140) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 1062937482922655764) (lf 14564368585) (lf 14564368585)) (lf 1144052310303654074)) (node (node (lf 105014166282391) (lf 927828392979054622) (lf 105014166282391) (lf 105014166282391)) (node (lf 1663171) (lf 950360687853895722) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1099008062188847212) (lf 843877) (lf 843877)) (lf 3162411)) (node (node (lf 128105521160357) (lf 7822257251347178405932) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 7674593206973476683784) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 9002839863767970807850) (lf 15638012073) (lf 15638012073)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 100066497888310) (lf 13221798021) (lf 13221798021)) (node (lf 7852040213) (lf 9371864826031473524794) (lf 7852040213) (lf 7852040213)) (node (lf 696403) (lf 1098979471933243404) (lf 696403) (lf 696403)) (lf 16577880243)) (node (node (lf 14295408773) (lf 131954482577520) (lf 14295408773) (lf 14295408773)) (node (lf 1024045) (lf 1008919574550937678) (lf 1024045) (lf 1024045)) (node (lf 1810635) (lf 1153051256911921172) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 9371720700947792756776) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1062965524495695952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 9002812838871671652388) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 8633913990596238000266) (lf 8265042159511796252716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 7231952413996934955016) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 7674701316454277955634) (lf 68727060930637) (lf 68727060930637)) (lf 3506559))) (node (node (node (lf 73735) (lf 1144021520219095098) (lf 73735) (lf 73735)) (node (lf 135802102669479) (lf 8855337980866691924032) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 140753461166092) (lf 729159) (lf 729159)) (lf 17114783975)) (node (node (lf 1261056277933637652) (lf 7527046288075924013086) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691372703) (lf 1004403881100640264) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 801734202898137130) (lf 8389402717) (lf 8389402717)) (lf 3252619)) (node (node (lf 10847144912192706764834) (lf 8855301938875533361192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874249) (lf 720654014831771656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1153035864822644772) (lf 16443613413) (lf 16443613413)) (lf 3539279)) (node (node (lf 129753983303844) (lf 1008900882853265452) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 8707800026287440527368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1153035866164822072) (lf 1957999) (lf 1957999)) (lf 107212987924510))) (node (node (node (lf 11476787339) (lf 1144021520621748288) (lf 11476787339) (lf 11476787339)) (node (lf 4362543159) (lf 954868682440998976) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 7674674275065304383502) (lf 1728663) (lf 1728663)) (lf 15638143161)) (node (node (lf 10805797013) (lf 9371783745845017919518) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 950357387842568212) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 140749837697080) (lf 2089183) (lf 2089183)) (lf 3522841)) (node (node (lf 31338833174537) (lf 9372026945722454507560) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 936836692550746120) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 8560226090190170095654) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 1417385) (lf 864791192335286326) (lf 1417385) (lf 1417385)) (node (lf 62127843434573) (lf 1071934784021839884) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 1153051259730493502) (lf 140203773452495) (lf 140203773452495)) (lf 878301994438541356))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864785690951942188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974465) (lf 7822338321638029361206) (lf 1974465) (lf 1974465)) (node (lf 6510223439) (lf 114359947362316) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 1153051260133146692) (lf 1974385) (lf 1974385))) (node (node (lf 5167489029) (lf 1008916280780783688) (lf 5167489029) (lf 5167489029)) (node (lf 12953526455) (lf 1080969472007602240) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 8560226076996030562318) (lf 1630359) (lf 1630359)) (lf 1153056760108089528)) (node (node (lf 14765260954) (lf 8265006123018195828766) (lf 14765260954) (lf 14765260954)) (node (lf 141300197744825) (lf 122609506451536) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 140750240350270) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079)) (node (node (lf 57727112224777) (lf 7527091331768779194412) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 140748226887688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 8781695105466144456742) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178861))) (node (node (node (lf 1089541) (lf 878304194132918326) (lf 1089541) (lf 1089541)) (node (lf 417813) (lf 8265006138411358617658) (lf 417813) (lf 417813)) (node (lf 132505178595529) (lf 936842186350477324) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 1153055660998295662) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435924489) (lf 113260637421646) (lf 5435924489) (lf 5435924489)) (node (lf 1126002723126591642) (lf 8265096220299510841420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 9002749779680795328532) (lf 761931) (lf 761931)) (lf 14093884496544902398014)) (node (node (lf 8191210140627843104910) (lf 1144001175227432990) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 936853181668393022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 1400875) (lf 7379562415175108132908) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 6789167505832317108232) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 7674728333653995716650) (lf 7449960491) (lf 7449960491)) (lf 3375485))) (node (node (node (lf 2617368583) (lf 900827140340645946) (lf 2617368583) (lf 2617368583)) (node (lf 93694038668630720082395158) (lf 8855392020763685584954) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 936856480001851404) (lf 1744981) (lf 1744981)) (lf 16443662549)) (node (node (lf 3691241495) (lf 6862945487022662680606) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 1008922873085821012) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 828752502127525924) (lf 1826971) (lf 1826971)) (lf 17249067233)) (node (node (lf 3020234789) (lf 7084387486198430908456) (lf 3020234789) (lf 3020234789)) (node (lf 13893181639) (lf 140753326932051) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 9002839860469435924516) (lf 7047258181) (lf 7047258181)) (lf 3539273)) (node (node (lf 3020251149) (lf 918828890305691692) (lf 3020251149) (lf 3020251149)) (node (lf 130306960629957) (lf 9002839845076273135624) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1153051258925187122) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 837759151492251678))) (node (node (node (lf 4899282953) (lf 927847087293972544) (lf 4899282953) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 1062937482520002574) (lf 974919) (lf 974919)) (lf 17249001705)) (node (node (lf 2080595979) (lf 774706005648179230) (lf 2080595979) (lf 2080595979)) (node (lf 12819325111) (lf 116009482878988) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 1098971778305130538) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 15503532199) (lf 7600977385056530694184) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 7010402333927667777544) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 9003074047650059616292) (lf 15369543845) (lf 15369543845)) (lf 3539285)) (node (node (lf 1564839) (lf 7084387493895012302902) (lf 1564839) (lf 1564839)) (node (lf 114912858267791) (lf 8781695088973470040072) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538450182222) (lf 1153051259327840312) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 878304193193394216)))) (node (node (node (node (lf 1335429) (lf 927848737165393964) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 8855364996966898057270) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 765702099425329164) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 8781695128555888640080) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080497671) (lf 927853686511222860) (lf 2080497671) (lf 2080497671)) (node (lf 1531963) (lf 927851482723237960) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1153049057485979662) (lf 6510288981) (lf 6510288981)) (lf 8389615675)) (node (node (lf 10551960965571011592206) (lf 900806795214782494) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248559289) (lf 950352990869733412) (lf 17248559289) (lf 17248559289)) (node (lf 123709622460577) (lf 1062963872007028816) (lf 123709622460577) (lf 123709622460577)) (lf 3309861)) (node (node (lf 128104447402149) (lf 8855256905078282829868) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 7674584199774221926408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 8707664936990316838954) (lf 15638257833) (lf 15638257833)) (lf 3211631))) (node (node (node (lf 4630618117) (lf 918841538581725238) (lf 4630618117) (lf 4630618117)) (node (lf 466965) (lf 7600959380553625829434) (lf 466965) (lf 466965)) (node (lf 132506252353741) (lf 140748897206284) (lf 132506252353741) (lf 132506252353741)) (lf 16175177937)) (node (node (lf 149538950184968) (lf 1080980471888609364) (lf 149538950184968) (lf 149538950184968)) (node (lf 8389140539) (lf 8855446073854818779212) (lf 8389140539) (lf 8389140539)) (node (lf 1007699) (lf 9002812830075578630164) (lf 1007699) (lf 1007699)) (lf 141304358985975)) (node (node (lf 15100813471) (lf 7379472340983537303592) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 1071972722542493758) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 6789167521225479897124) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 90068884532266470469812234) (lf 8265006130714777223212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 1153014972222357512) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 1153035865225297962) (lf 15906726059) (lf 15906726059)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 954870335869190202) (lf 13355786375) (lf 13355786375)) (node (lf 105015777091763) (lf 1080966173472718906) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 1071971067906097164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800631)) (node (node (lf 12282224791) (lf 8855193846986918133790) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 1080987064193646688) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1062939682751217700) (lf 2056395) (lf 2056395)) (lf 17248952545)) (node (node (lf 774711505958748292) (lf 8855274917277769089064) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893165191) (lf 747672307484426248) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1153025969217847332) (lf 7315693605) (lf 7315693605)) (lf 3457357)) (node (node (lf 7315234853) (lf 927836089560449068) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472298815690) (lf 8560145008904202862600) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057627309) (lf 7674728341350577111096) (lf 132507057627309) (lf 132507057627309)) (lf 900827138461597726))) (node (node (node (lf 109960357789828) (lf 1008911880586788928) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 7822347334334842257472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 8707601871202370748430) (lf 1777875) (lf 1777875)) (lf 17248985273)) (node (node (lf 1269899) (lf 8855256897381701435422) (lf 1269899) (lf 1269899)) (node (lf 17114325179) (lf 129756532932620) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 1098976176351641650) (lf 1810637) (lf 1810637)) (lf 3457297)) (node (node (lf 15503515783) (lf 8265069178910537269288) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 7674512142180183867400) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1153014974235623462) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 1958079) (lf 9371783759039157452854) (lf 1958079) (lf 1958079)) (node (lf 8191291231262545068174) (lf 87970459795468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 1153029269497610302) (lf 132507192058063) (lf 132507192058063)) (lf 918841537642201128)))) (node (node (node (node (lf 1335431) (lf 1008913530458210348) (lf 1335431) (lf 1335431)) (node (lf 837769598262853778) (lf 1008906380411404342) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192777) (lf 1044925280483049484) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 9003074071839315427408) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13892706443) (lf 112161125793868) (lf 13892706443) (lf 13892706443)) (node (lf 3959840811) (lf 1080973870054113352) (lf 3959840811) (lf 3959840811)) (node (lf 794713) (lf 738678309751390228) (lf 794713) (lf 794713)) (lf 17114816699)) (node (node (lf 86441664369572064459407374) (lf 918821193724297246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 140752454975524) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 1062977066146562152) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227943)) (node (node (lf 11342749833) (lf 7379535393577343860780) (lf 11342749833) (lf 11342749833)) (node (lf 15772262603) (lf 1153011673687425032) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 8560118005998136262698) (lf 16175145161) (lf 16175145161)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 1008913531129298998) (lf 13221568645) (lf 13221568645)) (node (lf 303125) (lf 9371846811632964010042) (lf 303125) (lf 303125)) (node (lf 1080987069898670284) (lf 882806686598234124) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 123156242071648) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 8265096221399022469198) (lf 532525) (lf 532525)) (node (lf 1007643) (lf 7674701299961603538964) (lf 1007643) (lf 1007643)) (lf 141304358887615)) (node (node (lf 319523) (lf 8264916056523206393896) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 140751649931332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 8781415881189735350308) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 15772000427) (lf 7527172396562072010796) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 9002812823478508863496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 1153055656434892842) (lf 16846250155) (lf 16846250155)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 102265521143866) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091735) (lf 7600959383852160712768) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 140753058463756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023607)) (node (node (lf 3825377289) (lf 6862963501421172195358) (lf 3825377289) (lf 3825377289)) (node (lf 12953575611) (lf 950352988990685192) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 1044926383753330726) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 7527136365566029725736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 936823494652559368) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8707800041680603316260) (lf 16443580645) (lf 16443580645)) (lf 3440975)) (node (node (lf 15906218155) (lf 954857687324721196) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 7674728314962298044424) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218401956012) (lf 8707800052675719594040) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1008913529518686238))) (node (node (node (lf 1006739467) (lf 105564056027200) (lf 1006739467) (lf 1006739467)) (node (lf 3825655849) (lf 9371873836529263165504) (lf 3825655849) (lf 3825655849)) (node (lf 1777815) (lf 7674611224670521081870) (lf 1777815) (lf 1777815)) (lf 17248887001)) (node (node (lf 12550660251) (lf 7379535385880762466334) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 140751649488910) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 936849888300892216) (lf 778271) (lf 778271)) (lf 3424537)) (node (node (lf 31338833174565) (lf 9371900844932887904296) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 828750301493657608) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1153022670817132582) (lf 16577847527) (lf 16577847527)) (lf 3440993)) (node (node (lf 16040386703) (lf 7822284278442500816950) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 855761998686830604) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 9002947961154144174142) (lf 16175194319) (lf 16175194319)) (lf 107213659013160)))) (node (node (node (node (lf 1597579) (lf 107213927448620) (lf 1597579) (lf 1597579)) (node (lf 8929061901273685835922) (lf 7379562422871689527354) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 936839987327189004) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 1153051262549065832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927828394254614662) (lf 1008919577168183374) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855786745484361882) (lf 8265069198701746569292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777877) (lf 1098966279941685268) (lf 1777877) (lf 1777877)) (lf 8389566573)) (node (node (lf 105014166282383) (lf 8855392005370522796062) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 1098994318964588586) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 140753327358060) (lf 876645) (lf 876645)) (lf 3195179)) (node (node (lf 12416524425) (lf 8264979109117012951084) (lf 12416524425) (lf 12416524425)) (node (lf 15772246155) (lf 8560036922513145774088) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 1153022671085568042) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619))) (node (node (node (lf 882795696851320965) (lf 107214598537270) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1499191) (lf 7822347331036307374138) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 140749836845068) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 116558232961156) (lf 1144046259834699888) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 9371954909019137376334) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1153055654958497812) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 1368227) (lf 6863008542915004121128) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1071972723750453328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1153019372147982372) (lf 1597603) (lf 1597603)) (lf 3342661)) (node (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 7674674271766769500168) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 8707718984583891894322) (lf 68727060930605) (lf 68727060930605)) (lf 3539327))) (node (node (node (lf 73733) (lf 900825489529700416) (lf 73733) (lf 73733)) (node (lf 105015642841239) (lf 900825486912454720) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 140753863868428) (lf 974937) (lf 974937)) (lf 17114783927)) (node (node (lf 1261056277933637640) (lf 7600833264370896437278) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 140200686117047) (lf 950373879711924232) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 855777398426681386) (lf 6241820749) (lf 6241820749)) (lf 3326211)) (node (node (lf 10847144904496058220550) (lf 864783495753891880) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135164195684672269221896) (lf 6051171642093026263048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 8707908128071660404772) (lf 15906676933) (lf 15906676933)) (lf 3375445)) (node (node (lf 1400999) (lf 9371954890327439704108) (lf 1400999) (lf 1400999)) (node (lf 100949364644900102929465358) (lf 8781587002582412951560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 8707908139066776682552) (lf 69826572574827) (lf 69826572574827)) (lf 1144021518340046878))) (node (node (node (lf 13624270987) (lf 918844288233209928) (lf 13624270987) (lf 13624270987)) (node (lf 3825655849) (lf 9371900858127027437632) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 8707691943194918322190) (lf 1827015) (lf 1827015)) (lf 1153056760913527000)) (node (node (lf 14832378005) (lf 7379562407478526738462) (lf 14832378005) (lf 14832378005)) (node (lf 4362592313) (lf 140751649538068) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 936853186835775550) (lf 1826975) (lf 1826975)) (lf 3359007)) (node (node (lf 57728185999399) (lf 1144006672785571880) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013001) (lf 1044923083607834632) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 8707800042780114944038) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297)) (node (node (lf 1581229) (lf 9371810780636921724982) (lf 1581229) (lf 1581229)) (node (lf 5436465229) (lf 90170691190796) (lf 5436465229) (lf 5436465229)) (node (lf 17114718439) (lf 1153052359242137662) (lf 17114718439) (lf 17114718439)) (lf 837764099630121004))))) (node (node (node (node (node (lf 1106053) (lf 878307491996762156) (lf 1106053) (lf 1106053)) (node (lf 16174653609) (lf 8855355989767643299894) (lf 16174653609) (lf 16174653609)) (node (lf 7583965263) (lf 127554087092236) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 1153052359644790852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167751181) (lf 1080973874818842696) (lf 5167751181) (lf 5167751181)) (node (lf 12416639145) (lf 9372026958916594040896) (lf 12416639145) (lf 12416639145)) (node (lf 2023575) (lf 8707800029585975410702) (lf 2023575) (lf 2023575)) (lf 1153055660596461752)) (node (node (lf 14765211796) (lf 8855301933377975222302) (lf 14765211796) (lf 14765211796)) (node (lf 12953575585) (lf 129756533358700) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457315920) (lf 936856485370658884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847)) (node (node (lf 57728185999369) (lf 7600878308063751618604) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 6125057697579801018376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 1153049059096592422) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195245))) (node (node (node (lf 2483101701) (lf 864791194952532022) (lf 2483101701) (lf 2483101701)) (node (lf 958515) (lf 8855301948771138011194) (lf 958515) (lf 958515)) (node (lf 132506252353743) (lf 1044928579017981964) (lf 132506252353743) (lf 132506252353743)) (lf 16175177961)) (node (node (lf 1225023080049508360) (lf 113262784905294) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9224227823600260169882) (lf 8855392030659290234956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 1153011674492731412) (lf 1007709) (lf 1007709)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843072142) (lf 6715389554328785485864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 950373883335802942) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 8560036937906308562980) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 10994520700901422022666) (lf 7527136367765052981292) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928820162629) (lf 7231889363602151653384) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1153029268155433002) (lf 16040960235) (lf 16040960235)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 918841538850160698) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 954865383906115642) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 140750642249740) (lf 64327135043605) (lf 64327135043605)) (lf 16443547861)) (node (node (lf 10671546515) (lf 7084306415907579953182) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 1080980467123880020) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 855774099891798052) (lf 1728715) (lf 1728715)) (lf 17249067201)) (node (node (lf 88255274378863047984037892) (lf 7379535391378320605224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 140753327775852) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1153022670682914852) (lf 7047258149) (lf 7047258149)) (lf 3375437)) (node (node (lf 7315234859) (lf 9371864818334892130348) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898132676) (lf 1153022668803866632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 1153055656971763762) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 878304192522305566))) (node (node (node (lf 110512261111943) (lf 927848738507571264) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653869361651925158) (lf 8855355995265201438784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 1071944681774759950) (lf 581655) (lf 581655)) (lf 17249001657)) (node (node (lf 3959676955) (lf 9371720695450234617886) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 116009885581324) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 140748898172970) (lf 1843421) (lf 1843421)) (lf 3293453)) (node (node (lf 100616656707719) (lf 7822338313941447966760) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 7674485120582419595272) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1153051257985663012) (lf 7449944167) (lf 7449944167)) (lf 3359063)) (node (node (lf 1368207) (lf 7379535399074901999670) (lf 1368207) (lf 1368207)) (node (lf 131405666967695) (lf 1153049057083326472) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 1153055657374416952) (lf 140203907735787) (lf 140203907735787)) (lf 864783498371137576)))) (node (node (node (node (lf 1597573) (lf 954857689941966892) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 927841587118587958) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 828752495148040204) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 9003056057440805912656) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301854223) (lf 1008918477656555596) (lf 5301854223) (lf 5301854223)) (node (lf 4228341811) (lf 954873080487510088) (lf 4228341811) (lf 4228341811)) (node (lf 5973385289) (lf 1153051256509267982) (lf 5973385289) (lf 5973385289)) (lf 8523833403)) (node (node (lf 10551960982613777399830) (lf 9371846796239801221150) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695649) (lf 950357388916310052) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345441441) (lf 1071971071261786192) (lf 141302345441441) (lf 141302345441441)) (lf 3326245)) (node (node (lf 12416524455) (lf 819749698503360556) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1153019372550635562) (lf 16175145189) (lf 16175145189)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 927841589735833654) (lf 4630814725) (lf 4630814725)) (node (lf 958521) (lf 7822320309438543102010) (lf 958521) (lf 958521)) (node (lf 132506252353737) (lf 828760191729549324) (lf 132506252353737) (lf 132506252353737)) (lf 17248952553)) (node (node (lf 10134659219) (lf 116561319788628) (lf 10134659219) (lf 10134659219)) (node (lf 483373) (lf 1008918475039309900) (lf 483373) (lf 483373)) (node (lf 679963) (lf 1153019371074240532) (lf 679963) (lf 679963)) (lf 141304358985967)) (node (node (lf 15101075617) (lf 7527046293573482151976) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 140751649882174) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 7674611236765148987428) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 10994736881380117200906) (lf 8855301941074556616748) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 6789203534629336137736) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 1153049059365027882) (lf 16846282987) (lf 16846282987)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 1008913531397734458) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 9372026955618059157562) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 1098992666072973324) (lf 134705007206549) (lf 134705007206549)) (lf 2023667)) (node (node (lf 12282159239) (lf 756691607138664478) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705567) (lf 1144046255204171888) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 1098968479770247204) (lf 1663131) (lf 1663131)) (lf 17248952513)) (node (node (lf 1026915284316102818) (lf 837761897989619752) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503777927) (lf 765686706262343688) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 7674728330355460833316) (lf 7852564517) (lf 7852564517)) (lf 3539277)) (node (node (lf 59926403915789) (lf 9371873825534146887724) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 8781505937789120135176) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 8707746009480191049784) (lf 130307497500845) (lf 130307497500845)) (lf 918841536971112478))) (node (node (node (lf 900812293645844612) (lf 1008913531800387648) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653868811560468630) (lf 8265069192104676802624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 1153011674090078222) (lf 1827033) (lf 1827033)) (lf 16443580633)) (node (node (lf 1532059) (lf 819742001921966110) (lf 1532059) (lf 1532059)) (node (lf 140200551866527) (lf 17181597708) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 140749435043890) (lf 794719) (lf 794719)) (lf 3522833)) (node (node (lf 127005875298439) (lf 927833890537193512) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013061) (lf 1153002877594271752) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 1153019372282200102) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 1958031) (lf 7379562420672666271798) (lf 1958031) (lf 1958031)) (node (lf 8781650092566125297806) (lf 738668406630367244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 8560226103384309628990) (lf 16175194343) (lf 16175194343)) (lf 927848736896958504)))) (node (node (node (node (lf 1597575) (lf 1080958479508570156) (lf 1597575) (lf 1597575)) (node (lf 1089973376620322978) (lf 1080963974449463350) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510223433) (lf 1062939679260966924) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 1153051260938453072) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480967) (lf 112163273277516) (lf 10671480967) (lf 10671480967)) (node (lf 8254873643) (lf 9372026963314640552008) (lf 8254873643) (lf 8254873643)) (node (lf 729161) (lf 801728704534691860) (lf 729161) (lf 729161)) (lf 16846315707)) (node (node (lf 88521357615247) (lf 9371864810638310735902) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 950373881725190182) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191840) (lf 140753058922600) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326247)) (node (node (lf 15637749925) (lf 7527109346167288709164) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 6272640657369000624136) (lf 13758980235) (lf 13758980235)) (node (lf 16175145129) (lf 8707691958588081111082) (lf 16175145129) (lf 16175145129)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1080963977066709046) (lf 11074183301) (lf 11074183301)) (node (lf 958501) (lf 7822338323837052616762) (lf 958501) (lf 958501)) (node (lf 1080987069898670280) (lf 936849882931986444) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16846332147)) (node (node (lf 696341) (lf 123158389555296) (lf 696341) (lf 696341)) (node (lf 1024065) (lf 954876379022393422) (lf 1024065) (lf 1024065)) (node (lf 104576584825608356753915930) (lf 9002893894868871446548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204578824383)) (node (node (lf 352291) (lf 8855211866882985787432) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 1044951125986181200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1153014974101405732) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 12550758539) (lf 7600959372857044434988) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1153019370268934152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 9002839868166017318962) (lf 15772246187) (lf 15772246187)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 107214866972730) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505339063) (lf 7822320312737077985344) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 1071986461069115404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783987)) (node (node (lf 1261038683465875464) (lf 7084324430306089467934) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115691405471) (lf 950357387037261832) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 1062940782262845478) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 1368103) (lf 7600923341861002149928) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1062924286097981448) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8781587017975575740452) (lf 15638241477) (lf 15638241477)) (lf 3457359)) (node (node (lf 130303739125925) (lf 9371900847131911159852) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 1153029265873731592) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 8781587028970692018232) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1080971123556745246))) (node (node (node (lf 2885787659) (lf 107215269625920) (lf 2885787659) (lf 2885787659)) (node (lf 466999) (lf 8265096213702441074752) (lf 466999) (lf 466999)) (node (lf 1728711) (lf 1153014972625010702) (lf 1728711) (lf 1728711)) (lf 17248886969)) (node (node (lf 12550627475) (lf 8855274911780210950174) (lf 12550627475) (lf 12550627475)) (node (lf 17114325151) (lf 950349691261059092) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1062950677867495480) (lf 1843423) (lf 1843423)) (lf 3473689)) (node (node (lf 22542605918217) (lf 1008898683830009896) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 855771899257929736) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 7674701309857208188966) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 16040583311) (lf 8265006136212335362102) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 936826793187459084) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 1153035866567475262) (lf 17114718443) (lf 17114718443)) (lf 1144021519011135528)))) (node (node (node (node (lf 1335443) (lf 1144008874291871788) (lf 1335443) (lf 1335443)) (node (lf 466995) (lf 7527136375461634375738) (lf 466995) (lf 466995)) (node (lf 123709085573325) (lf 140748628738060) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363537) (lf 1153055660595642472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1006739465) (lf 1008919579315667022) (lf 1006739465) (lf 1006739465)) (node (lf 1126004372998078634) (lf 8855365009061525962828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 140748226986004) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347548)) (node (node (lf 105014031999119) (lf 954849990743326750) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 140751649718314) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 140753461575790) (lf 876647) (lf 876647)) (lf 3244331)) (node (node (lf 15637881001) (lf 8855274919476792344620) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 8707610875103090622472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 7674701312056231444522) (lf 1925227) (lf 1925227)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1144021519950659638) (lf 1105927) (lf 1105927)) (node (lf 34638441930803) (lf 8855364999165921312826) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 936853181466918924) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 139648916504700) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1080977168588996686) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 747687708834709540) (lf 1810587) (lf 1810587)) (lf 9445881518900173848766)) (node (node (lf 1400995) (lf 7084369471799921393704) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1098994321514725456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 7674674287159932289060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424585)) (node (node (lf 3020251173) (lf 900814491796176940) (lf 3020251173) (lf 3020251173)) (node (lf 121510062301381) (lf 8560117987306438590472) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 1153025970157371442) (lf 62129722466349) (lf 62129722466349)) (lf 878294296917508126))) (node (node (node (lf 335881) (lf 900827140743299136) (lf 335881) (lf 335881)) (node (lf 135802505322675) (lf 9371846814931498893376) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 738678309348737038) (lf 729111) (lf 729111)) (lf 16577781943)) (node (node (lf 1261056277933621256) (lf 7822194193255813709854) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953575583) (lf 1004417075240370184) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 882798996190953514) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 9371810772940340330536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 6124958618387998687240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 8781695104366632828964) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 1564843) (lf 1080958476891324460) (lf 1564843) (lf 1564843)) (node (lf 100949364644900102929432590) (lf 9002947931467330224136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574823) (lf 1153049060304551992) (lf 69826572574823) (lf 69826572574823)) (lf 774711505823563816))) (node (node (node (lf 11476885643) (lf 927851485340483656) (lf 11476885643) (lf 11476885643)) (node (lf 532537) (lf 8855446067257749012544) (lf 532537) (lf 532537)) (node (lf 2023647) (lf 7674701296663068655630) (lf 2023647) (lf 2023647)) (lf 1153056760913526968)) (node (node (lf 10738679956) (lf 7527136360068471586846) (lf 10738679956) (lf 10738679956)) (node (lf 175926223028280) (lf 122606553661476) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 1044939577892864062) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 57727112241161) (lf 6863008545114027376684) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 1062937482117349384) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8781587019075087368230) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 1974445) (lf 900819989354315830) (lf 1974445) (lf 1974445)) (node (lf 62127843434569) (lf 91270202834956) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 8707800059272789360708) (lf 16040911055) (lf 16040911055)) (lf 878304193461829676))))))
set_option maxRecDepth 524288 in
private def p31319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c5d48eb9049e2e6c1268bcb047a3a045c68133034e1e84384871d0b891b5e2ae8299053616b475a85d68d0f3ae41278b9b049a2f2c11e8e81171a04cc0178687175206fc2e287090f42069e388871b034d1a1e75c824f173608f47548e81171a00bc09981e303c22f745b3856b008a058438887a10e121a1a2e3ceb9049e2e6c1268bcb0a3608441298251047a05047408b8d02662f6c2a681cd0dae1c2438587a10f3a1c4438d8789034e2d545d48ec31d822f541e583af134e078c15b8bdd0b42171a760c23d062e3b440db8ec09da33a045c684511d913b0e7408b8d02663ae411e8bdb039a1b5c38487a10e36093c5cd824d17961c440d38ba90362146a760ce81171a04cc01c8023007e3b040b085570ad22f6236bce81171a1b5c7408b8d039a1a1e34382371d862f62767c315075e0c92766c1410c720862762c1410c7a086275ccec502823a045c682371d7208622e2c6870b893b1e75587088d0f3a045c6854702661a1a74bc1410a4a0862343c1470d0e3a5a762ce81016239da74bc17917351cde1868be08a373aa47408b8d02661cdc11e824f17361c7428d8bd90a8e15a40bc81471d2e1c22760ce81171a04cc56e8adf067a0dd45ec856902f2056a754ce81171a072c5aa41a7852206a40d3851f00060582715c34900452f7e03b808896db004c10e47858b4a38aa39bc1411d022e3410b82150c7202c45ef823b16d91c767408b8d0daf00ac5aa42318c0a174202ac0771d022e345e5813300aa0a440d3405580aa2e6c38e86d70e261c247408b8d005608c45e545c597b2146e33b8be084633a045c6813304622f7c2e28e270a36151c0ad8bd904821e122e2ce81171a05d40bc8ea91779152624d848884633a0411b8b8c80ab1cdc3848e81171a00ac56e8adf027a3b045ec85731d8a2ec47638e2702e608c45ea854917b617145ef823304762ef45b6824f02e238a402980550c7619ec24445c597aa05cc31c86270b891e163388bbc8b8b154c18a859d06a60c8c22286488a930c547408b8d0e1200ac71381730f0a1cdc2d185c5075e1524302832117be0d4c2aa859c9d970dd42ce42319d022e341188ec9846e2f7a118c5571d0208c45c64ec79d022e342a0854f0aa22f7c5ea82318c7219243388451177a08c45b64ec59d822f647408b8d044208a45de8ec38ce22f7a760c7091d022e3401585471c4e060c3438bbc9d7f01540b84e5f8072397a343c13d1d022e3473b8223046e2ec45ef824f0c7238a233fc67f08e61a1a75ec5a70ba503de07c80f700453aee38f86db1cf93ae631c8bde9d6f157c2e94eb5878a0ef426946fb81ba1b8637086fa9d6713341e64153827615640a94eb18276054a757c05109110cfe18b833e8b8b168c09b85c49d5b158c0a7c13b029d171603b83af0b893a1609d8e849cff04ec73f46d581623a3a2e2c5c50f0a1b5438d81aa9d571e843884ea98ce22f6238ac13b007615940a945498a920c5401683af064a190c2e346178c2e2f8236dc6db0e293a9e2d181a89d4b1744751c5a90b56134a0b7c53f004605bc29f80230cbe3a0e067826c9d0304ec7408e829d431c4c3d1871c9d3f03bc15041558276055274ec203040a24aa74dc3d10dc53a6618b803b0aca0cea74bc6d50e22056a748c13b0ab2053a1e8c7a10e350f2e1e884bb07953a0609d81d903a62f6c5aa8ba91d223a045ea856503f6054a3c5ce59020d1dbe2e380890f161b9e3b786e69d2b126c749c4eb08ad1cee372879d0e753a065aa802d03b22f6c1d7854b062a074c5d48e9100ee168c09b81bd027607ec0a985250ac62f7c34e85c70f0a1e2436a86db0e361cec0d68325051a0a542238bb11d022db2748c0770b4604dc0de813b0016009401d803717aa2db418a854b075e022437186e50daa1b6c38d873b035a0c941468295088e2ec45ef8e8f8c72086a746c077039202220a6c13b02993a2e09d803b0aca0542744c79d0e153a1e2db808103753a0e7418b6d045a2ef40c9814f0ac608e45ef4e858ac618e410d800b02a93a0e01b814d02aa064c2b18bbd045e2f7a740c0b1043539fe10a8217001614940aa45d989c6126428a45d58baa148c2ec4e7d826e01140ae4e7b8dd239e63d986fc9cef2e3411a8b6c9ceb050407580ef043538967128e1e9ce7010c2b4815c9c4b388c3038e249ce303b4737c08109a51d063cb87409cdb13dc21e8499091139ae27b84a10d9a145a734c4f7083e0e4c1f6412181d20482733c4f91c950dd61ba8365091139962d886029cc70a94730c6990d2e14fa1c6c0f1025203ce0798022870f0e3423883869cbf0c5c2288561067d397609d856502a916c62d885af09a5396e1cc84d30b5e0fca72cc0eb01da008a72bc7731cab1ea43af4e5381e6020a728c39107651d661cd83f28d5b13ec24486ad09a51b7e36f875888c711a423186a49c9f13e41a28393083a0fb2726c4f70846392e1a283f09c930d1427b842307d9391e34a86bc9c8b13dc21484e50a25390e27d865d0d2a1b04720c1f3054538fe06e8e3d8dfa1ecc3784e3b8d4a0a7e382877b0f750a7614f84d1053938e62b385a50bc503c606380f1025138de07a81229c6b13bc24684d70a0938ce07481229c6303140874e2f89de106c24a85069c5b136427784110a0312542804e2b826e0a440d44e2981620862713c133028d) (ReplayFast.packedGroup 6 0x24bc49d868b0d9e24dc0958931124e0b6e07482da925724bc49d84f312563d3c24e893312722f4446182c90c861d7a5e8cf4f093a24cc71a877d0e6a1bbc251892d08ea11bc074841700c22f4415e81291e7b022c0554bd19e9e128c4968061082e01c4497893b12721a2c24e89331c6a1dd43cf86f50e7e1dc43d987b109163cf4493892b09e61e9c23186a501b211941ae8447055a2f4417389289ea311042694eef85ca0a8415182131ddd3d3e49783050f4e3cf449386550d0613fc382862f0da53d3620b8f4180c21e2279ecf3d12553cee06682f11c653c5e04880228e0b0c143d3867f0afe3cec76c89351e8204ac461849501821c1449386550d0212742518f17126624b4038877500c2105c3cf8beb0e7e1bd41b0844701b11c1679d8f4102561c144614f41860a1e9c6908f41124e1954340849d1266190c49c4f419e82230c79d87059db224d4497870512753d0679d830501d20b6c493827719f53cee18287a712563cec49a84f70942139c34085170caa04b449388c304f63d0279dc92b12723cec49387a7060a195434084a3125a01c4030827f178d3d2e32a86809de71a2c77a442d89ca10b42894ee780c20362498c4fd09e6193435286a3057a0b342f08929126203d404d8124961313f4584429f8d160a7c7184b0985ae38da383cee701821df4087830f8e6a1c1a182c92f127613cc7798285124e193476c893516120c3c3678305126e24e434584db1e521dc43d987b11dea1a8c46185e109fa03a4092809b12612c267798ed9126a0a14493892f12762c2409588c30e0b0b443824b099de63b6449a8495050a249c06182710f4e3484584893909b6190c79489330eea127427584570f3e02d437a80da9e9308dc69e47258f3e1c927a3c0db1e8b1dd47a1c79f0de93ce6329864f0a7d1c16497893b09e63ce477a87b10f761ecc3bd87710e0a3ca42548e309e8324bc49d82c912721a2c77a87b10f663cfe39582fe853f0a7c77a4f3d92723cee497893b0d16136c7788efd1e511bf639587310f661dec37e8779021e12a42824f39925e24ec27984b5094e38c47828f289e631b341054ee9816a02dc798492f9dd224bc4954f3789f60b8c7194f059e0a1bf279ac6930d2214fa799c4410d2218fa798cf2d12653cbe27d869505de1b02796c43d09d2115a76ac6431da93cae21e845688a70c9c2294f2989de3b9a793c5530ba53c9621e84529e471dec3bc4f218162085278fce3d01b53b760608edc9e3b13ec17b8f1b8be61afa78cc0cb00e70d24244407180e2001c0394f17893a12842518933126a24b427784d70b1f105c28045898b1e162278ac27b05fd3c4e2bf8f1184e21a12787c6450c8e3c362fb85fd0a7d3c2e07781069dcb10ec7724edb89ae10ec060849509ea3b6a784c6850aaa1922497cebf12520ac449c47a792721e9c49d8ee912563afc49747a78f4e24e2783c27704913be62798ef89e0b1ecc3b84ec389e63b0a16dc4fd05b603340914ef98a0a1dc43d98ec38dfa1ec476147a78f4e24be15889288ebf09fc3af47a79df224ac13f87a712663be4495892f11860b2427986410ebd3b4e248843b1da53c0e3bc877b0e611d7e21d8491018202dc06d86f10de61ecc3d486fd0ebe043c254844c9df31e9c4998ed91df224d2780c4a30b2a1a1276cc4f709423b6277fc68b1c6a3bd477ec7711df71ecc3d8492f925e3bec09689349df71e9c4998ef98c823b52778c4f30c9a0b1c352492f925e24e2775c0b5020524be49784fd1c6e033406380f5024a3b340f0829c925f0b5c77847a789d603bc0828ef312723bac49a84db0d16191c32284f30c8204ac4618495018214143b887730eea1ecc3d4879f0f621e9c37a869f1dea249c77b8061125e24b277bc0dd045a036277ac4f30c9a0b44352492f8fbe1f841698655050a24bc24084c304da0a8c0b58eef837214fa497c2d3087a1f7c3f08eef050a195424e843d0b160d1c34284890d9e033c49b85bb125e2d9c19380bb00d60e22779c9391de30adc4954eef9cc214fc26985b705453bb617380cd1c6d3bae27b849d1dd224ac76cc12f1db13ba615b89389dcf12542824ee5816e1132771c4f709ce145a770c34507153b7e3d487a69dab124421d84d71da93b7627a82c101ce043a76dc44d0ebe1ea437f86f30ee6043406c80a30a053b5605b8ed49db3139c36885168ec31e7c3b04ed78876123476ac44d1cae38d2769c44d01b63b463af87a90de53b0e08784690d493b0617686ba9d7f1a5432884fb0d8e0b6435d45898ca213ec2c4853f0d26179c35c4eb9811e02aa754c43d0c8e16c429f4e778ef61c125eac6fd0f661caa1cec39d09a5176627b85d8973712743404147805e051a5b6c49b09d611525b3c4e9064e115256fc57b0af2122256ec6950cba1aea3d0c13d0af63afa37cc77b0df11e2602a8bb11d02088c5c6415b848215ac0ad473780fe134a02ac0550e3b2ef4740822b17191c6e0a0863b04c62db40b847118a66174a36ac1410da91c2e2d286868daf013c244468780f206aa2e3c6550b8b128c2cd868282b704cc0ba815a8a3702f40d3c4eb0209015639b8e811cee3ae41278b9b049a2f2c11e8e81171a04cc2e3851b037a07545d48b55034e1e8402a451b8b8e146c7408b8d15ba2b7c3438bd50dae2ea40df8adf15ba146c2e3868717aa)) (q (ReplayFast.packedGroup 6 0xe542e9479f87620f6479887468f3b191475446fd89e23e52277c4ef0df90e3627e838c8b131b0c2c4479789ae3b5a3afc4f50ebd1e3e27c8e5a8f0f0b94721458f89de163a0a3c551028d1e0e27e8f188d0f04d4343477b8a963b3a3b6c17f1ce504de09b8ea6822313d40884159826a0562283c4ef0a0d057609a815c82c304d40b041ab826e06aa0d6c137035906a609b81a8835f04dc0d74321862a0c82191c31506450c9618a832487b713c41ed444d88761132224c43b08911a9627986a4822b13d408a410d89ea0432089c4f502251a9e27986a68d4713cc35146ab89e61aaa1f0c4f107c10f7e27883de87b313c41ec43dd89e20f7236ec77b0db91d0e3bd87428db31e7436c47398f461ce23b5c7a30f0d1d363cb874c8ddb1e5c376446b8f3e11aa25bc7a9096d1d263d487488e531ca43c747698e521e0a39ec7290e7912de3b684b688d71da423546dd8ed611aa002c6dd00091b6636c80049d271a3c0738e929ec715a40afc13502bd3cde062810f89ea043a799c4950a0713bc2814f218c7202cc128821888a7126c27484528d5313cc3544e8f884a3d8a743c12b1e6d2db60a08f208e3710f45b645798af21c6a385c1370e15171e14385c6824313f40904e4782823a3a722c4fb1c8d1d6627c8758866f0c5c19b433d862e0cf231fc4410c7d054609d815082e304f40b8451989ee146228bc4f70a2d145627b85148a2713dc2894459887a116222ac43d08a90e7e18d839e86730c5c19c433b862e0cea1f6c4f907d90d4618c8350837704fc0dd43ef89f20fba1f5c4f907d50fc627c83f087e713e41f946c189f61b0235cc4fb0d711af627d86bc971b3a045c64bb180aa2ec210dc141043508760a0821c8433050410c42158282085210bc141042d38a60a08e28824f13f40934e3389fa38ca091c4fd0245049627e81248d7713ec35d46bf89f61afa71dc49f1ef10b9e1738e3a85b704ac16d46578cae3cca571c13f1d0d1ece24f8e4481e313f4078475186560f220c4c18909ce13dc18284a104161b342168e6b1252144c4d3812d134a01c41fa842711ae017c57189a906860e4404783db0ea21ecc7ccc6e901553e267cc868488af00d41e4418988ae0c1414081888ef303a438cc0cd0deb0bc4094c4fd0251141604584fb0a0a235c07482f5019a04a2282c4fb0116023c4d482f3068a18041f984cd0d810626182805f135a1254277820b03122f1c03884a30b2a1a1432a898101863e2406e4189935a082c182805f092a13bc36189b11366136c28287790eea1dec3cf87190dea037406b80bf08d2030c13389810caa0af41368157060a017c11a81889f3319544c04f898dea1e7c3ba850509b626c278dc4fb057a3c6a7bbcf7701b52d9e0608b669f0b17542dd8cf696cf02dc06d473f863e0d7222bc9ad1f1226c426d8271092a13bc18285050eea1e7c39f86f5051619547c289ab087a13ac22b89a500ca035c06e80b508ce115418e841706b9115e275843d135a12544d884db09de14143ba879f0dea3e24138830500be035c06e80b5017e030422b8b6716da235c33689a7065e13f478c8411091201ac1b18be09f2f103c2dd8e169f2b043425983da9f270e441d84f91802602f27c7c9811f1b030c280c49509de03747a285009f170e4c1e64f89893a26ac18282711f093e1e37d877c9f0b38d405b87750f3e1bd47c1c05f01ad3e0627c834509113dfe32086829efb1a0c7bdc57f06c13b0627d86511d813de627b84e5085214527bbc0c313011d8e3b187ac9eeb190433f442d89ee10b27b9c6510d863dc627d8ec18d2a3b027b7c4ef0a093db627a80c1021d3dae7a180dc9ed31e7c39f4f679e8a035a7b2c49701b93d8e2fa8e4a9ec31a3c27982cd0c9a1a9277ccef908be117471b4e4b89fa026c725444b8876112a5e8c4f517a13d7e26384889ebb1cfc3cf86ea9eb70d0c1af427984f20bfa7acc6850ae212227abc6510d013d5672789a88e0f13d43834f538182036a7a7c05f01b938c627a82d11c612b7627d8adc9e77061c5ca47638ef61d8a39ac0ad0ddf1cd43774ba19e861baa5c8cbe5172205e45d04f318f661d4206fc03100d5035e06f845f01ad3c0e7a1872e9ddf10144e44453887a114a776c43d16cd1e563cb87949dd311d424386809d2b0ba407a8e431c753a4e1678e3789e638da71dc4fd019a03d409447df8726134a133c4ef09b61a2c3ef426584ca121c1334e379c76043a5eac4fd1dd92b761748adc97a3043c49dcbd505fd24e621e8e948e471ecc39149358bee24c2499c3430ecf1ecc3b3846a9263195c32d853e925f3c0c17f492d887a3a4a495c4b51de924a627b842f093e144a493c22319891cce39a873291871ee43abc7970ead1f8603080dc853f13d4168829e8fbf1a9477e85048e0b13f41778e36860b0c1449a8ed91e621c123d8c4f7025a3cea182c93909b63ca43ba879f0dea24c4461849501820c1424e84a3126624b403087a7816e0362182c92f127624e434587a709b63ca43b887b30f6224c44618bd1125203bc77a89270caa0c143ef87e10d0624ac49685910b1624de7308eee92571c143d3892b1272136c79489311186030424a86cf126e106c3ba879f0dea13fc1a9806100e203643c48ee908713b0e276810497a30b3c0738ec292631c14495893909b63ca43b887b30f62) (ReplayFast.packedGroup 6 0x19047df859b0cfd3fbe36f83f503123efc2cd8fef1fef120c3424fef892a1b7c1fa85030ee639540c48fbf0b3619fc7f783889dcb26b424a86df07ea26c426d85030ee639540c486d309463efc2cd8ee49fe7200c40383471e6a3fca768ced101ad3a0e1788e829fdb12c43514fe9896a1a927d6c1b705453ea63788fa19cf23bec495c92b1c613d56045808f1ea9396e24c8e5a8f070a6c26946df8f061b7c2738fe69c9303d409446df8dbe26ac4d781891006201c7248419082626947d089a69c9326c43c186df1356126472d86c513661a2c21e812d11ae139c27b8e49134a018424b87891f4a260432a8ea91fed3e9677a90010dc21ef2724c9b10f061b7c4d584991cb61b144d9868b025a235c06089af0312200c4038fa10b36269c2ea85bb09c23e94724808b0f52260414385c71f5a191c0aa8f9e9f4b01a41978fa48dbf1e0c09688d7135e26c436f84190826101c4d289a713521ecc1a28e4f0116127c26f8491018206242cd86c507160e0c4d98059063a1a2c3d489810b8e190422487650dc23bda7cdc60107dd1d5623587538e021d5437e46df9362137c2228783025a235c06084e7135e13dc0c484a10a261b144d9868b1f36269c2ea85bb1f522cec2cd875300d2392404587a913020a1c32a85c71ffa1904244869f1ff21b7c3d64e49934e321c04789a9068a39247338383071e176c18e83b10e921e4c3084f9b8f06139c25085130d8a26cc4d8812d11ae3fb47f486f11df63bcc4c0865503120a1c3798e5509be12447cd4fe9934a01847f44fed936626c426f84910312402c37886f31df639547798981050e19542e3864108920c747f6500b935e137c4d9875300b23fa624880c10f4d1ea61688fe91de91d4e0c4859b092210ec06084f507160d041a289a90bc2023c1ef87530eaa395423587a90c9a40261438980a00f119c1ae500581161bd27f9c4fd090a0d0423b834509a626a41c783d907b617840458ff31365400e4c09001818609dc06e4fff8c9619447ff4e51831201647d2838b063a0d041a289a90722394404f83da9ff30d041a28ff89fff099c4d94ffd8946121424383830d06158419f4fef8c823fba7bfc39707911e0e7bf87829f1f062413882871f1d3e8624e84ed064e3eac776806900ce3e827fdc06101553e8e1a183da9eff06240b98e9c8f53128c7d2838b063a120c7bf84488f0726b44d884db026213f424a89af0836140c3b88f310f52269c2ea85bb1c2e2cec36986510f0626ac24e8faf1f46321c08c84891f020d047fccfc513513ebe27589ad1362136c24a89af0836140c3ba8f430ee23bec4d280611f5e1e227d1c4db092a106c28187751e8614144c080c304ee3e8c06d831d016a1c6a3c1c651135a26bc20d89a70b762cec26d84950a061dcc76f8e550ee23cc409884fd03123efc7d4859b09461e0c341808b023219042448f810d3e0d044d484b107b53ea622289a7134a018418f87891bfe3b5e01a83388f07194440188070b36128c34187830c82112434f831d1f521a341c1806913261214177838c8f5326b44d884db092a26bc20d85030eea3d0c3b88efb026213b43d489a500c21e2476b89ab1f5f3ebc4d2806101d212747fa8129008e3fde767806c9feb02fc06680dd1e7b09dc4c04ed78f52269403089ad1362136c24a89af0836140c3be86ef1e7a04c44d689b1135e136c24a841b0a061dc477d8faf01d23b5c23a81289f5f0bdc17882eb136626047b089929daf3fdc4d689af08363efc3d489a500c226c426d84950a061dd47b487711df604c40748ff513661a2c76b835f0afe1a14243864b1f5e04a27fbc9ad135e106c3d489a500c226c426d84950a061df4377813101d21b4c7fa847505ee3cf40944ff58ca226b44d7841b1f7e13b44d884db092a140c3b98e5503123e6e7cd8fec9fe70bdc0944fed87920f2c1ca85d30b26156c34147a99fda1ea44d54ff18ab6174a7f6c9ad1362136c24a89af0836140c3b98e550312166c2518fbf1fda1b4c342867f090619041c18fef863a11227f6c4a31dcb194434186411dc93fae1ca84d29c87033c7214fe98f7639dc0894fe789421b342894fe58bea0fba7f1ce351fc3395c2244efd9dfa3dba7efc44b1caa1dcc2814fdd818e008a7edc68b0d493f662dd86109faf12542834fd588ea04827d8c4a30b363ec41c44fd3934e26c44d785d50b762dfa7e8c0bf0182048446b4f85934e26bc7c289b09f9f15fc3414fcd8ac20cea7e5c39307d53f2625084e70a293f1e34782cb1c6d3f161c883da9f8712cc1ed4fc18a8e389a7dfc49509ae02dc2818f451eed3ef615e81289f77155c19d4fb99da20362741c16304d9059e0b38e829f6f3edc06e4e5d807639727dbcf430eea141a7dace790ee2141a7d9c39107b13ec624186829f5f0af41334f77831209c41438f769f5b26c44d389af0baa16ec6ea4fab864e3e927d4c31d063e3e944d24fa78776134a7d2c59b070d3e8e26c8f330eea3d0c3b98edf0e9212542dd83b109621a7c11c822f01b53e6e18e8f9a9f430f2405c839700453e7e1158d549f3b19543414f9b816e112a7cac34507053de613e8f8c9e33190434f4ed7868211941a186a31352176c1f84ecf806200d422a4ea9819e3a9e02684889ce70ccc7924e5b89c6144a721c0c900451ea627487a3864e114c1e583c90ab6))) (q (q (ReplayFast.packedGroup 6 0x400413b864d0de22c043b346df936201cc3ae89ab09d6141424c85170d8a26cc345805b100a326c05c80bb016a269418e84510dbd326e275807302112016039875d135613ac28284990a2e176436c805b135e26c471d89a70baa3f4c2dd836b06e6346c38d80b50f5f1b1433089b31cda1a2c05f869f01b21b843d7450580b61d744d584eb00e626b428187750efa3d0c37790011302127428289a5100a0c7422a80b501b203047e888d71f5e026c21b48058a061dd47a18f6906ba119c77b4505893626b40c4859b1f1e195434286d30a0a02aa36cc05b0eba26ac27589b100e619047ba89a5093a3cac79280b5017602e418e86d90a2e1b144d9868b0dbf1b7c400c8d701d201cc28d46df831203047d280d913021bdc14386550e823df236cc9ad0a063e3c3ba8f551ed23dea02dc75d135626c403089a51eea1b644d684db00b51b6603089a5135e26c40398e3b134e17542dd8d1b135e26c40398061134a38ec4d385bb0baa13ac24d851700b206247e3859b0cda3e1406a82771936260405d816302aa068a02dc061134a3dd43ae89b1135a140c3be86ef0eea3d0c3b98edf0e921dc473c89af00c2269402c89ab0312166c02d88d701d206242cd84eb1f8e01cc36c80b501763ddc0aa81a303ce079409246d989d6040a02dc9ab00c2269424d805d00b6201440080c10dbe043425a80e301ca1a7c36c85bb0dca02240544f758eba26ac24d89af09d626c403986411e563c9422980bb065a269c2ea81550b7608dc666475d936201cc26f875d1eea02dc32187550eca3954060877311ae3ccc07489ad201b139c0824123890e048a7bac4df00e601844d28f751feb10bc7f7c4e7093e14527dcc0e9019a0bc40914b078686023c80787528ecb3ee4226475d960e26c40398fef09ce128428b86c513661a2c80688d701d202dc3aa875d0eca3bec37080d91fea11a409182bd0d4940460668120a01f3da41af500d960e26c4805c0c1200702dc7dc87549fdf26c426f8f759eea26b27aac67f0d0619443694f3d89621a7a583cf3d135a139c4d8807300c2269471d85d500b21114039849f0a2a108c4d48517135e38ec4d385bb160e13dc0c486c50b3626cc2f08d191eaa235c07485b10c0614841a38389067e00e40804f5580e6023c0f78c649e7b26c426f8f749dcb1dcc3b0ce550eab137c77246df80b2023c7aa809f1352269c1a285bb07120c741dc407393623cf44d2849700c201cc36f83f50eaa26ac2758761135a1434213812d1352235c1a1808f01821d4c7b48f4306ba03647c4c31d016a11523b0c7551356136c3b04dc588ce03723b0cf3d134a125c36f83f50a061dd47a180611fde01cc0c48597093a3e223aac4df0eaa1d844d6475580e606242cb843b1e7a269424b8fef0dbe0fd42868427025a37144d488d70c9613c41a1808f01821d523b0c0730312165c26f8f3d134a125c7f786df07ea140c3b087749ffb13341e74f3d80e61b7c2178f3d09d63ff44d54f3d80e61b7c21789ad092a0fd421589a709b2140c3ba8f43026203a40c485991fde128c801805920123ddc7f9867f0d0a397c32a8f3d1965402605a8106a007128c03986df085e26b424a83f50856269c26c85030eea3d0c0c485991fde3e268008f8f1f113ffe32a86849ffb26b424a83f50856269c26c85030eea06242cc8fef0ec302dc3b04ff9806a01b27f7c6df0c6601ca7e3c49b0c8e0cb47924f758a0e1dcc72a8ee5816e190c2264ed78b36164c19d476189223d0c3b08f771eea11326e2c1891fde1a140619008968f039c7e346fd81821bd604786fc80e71bd4096807290070bdc285c6950d7501ce03989b10dbe1bd428685110a1613dc4d788d7100626a420f89a70baa16ec4d389a5092e01845a38be9100e26ac767806d069a012424486550ca226044d9868b1f49201e222831f1dae3812401c0c100e6269424b806113621b7c37a850d0a220fd41a1808f0ea63fe47b48f4306be3c4c06e40738dea04b40c4859b0dbe1bd421189a90852269c4d884e1135e16ec2ea850d0a22142c27b88d70182023c7fc86850cfa3fbc14389ab087a191c40180ef00e5200e77289b080fb1d5c3814073930226a446b808f1006201c6478073013a006403e80d11d9a134c2448dc5068e083c730899280e7013c0394ff98caa19444c089b30d161ea27f7c6850cfa09c43208fbd816e3b4a37ac131135e1b7c4d886f5086a269c2ea84390b763ff47f7809b17d20dfc1be89ad09b604c407484950dbe0fd47c78685090e3ef47ff4fef89460d1402c85bb135a125436f83f509b6140c3bb87950ee63b7c09881890b363fe47f78389136626ac345832d065e1a7c0aa82371acd3ff64d889af0dea269c36f89ad092a0fd426d85030eee1e5409886d31ff319442dd86110bb63cbc772c2b113251bd636f89b11dca10dc36f83f5026226b424a84db0a062694030809b0eea3d0c07490011fea1bd44c04fbf8d161a8a772c4ed135a125436f83f51362136c28187751e86062477289ab09363bb42298327016a3efc2cd8f771fe61a1402c865520053fce0c4859b1eee3fdc1c44fbf893610f44d684950dbe0fd44d884db0a061dd47a187711e6204c407484fd135e062436986610b36191c7f98489071201647fa4ee5935a125436f83f51362136c28187731caa062477280b7089a) (ReplayFast.packedGroup 6 0xa1426b84490eca3c043b047658d9e1d864f08ef9133d112632a8285094603bc22486851e0216442c58817103224da224c6cf1c6a3b944ef43d780b604ac80783d711c2237c7f988e487af0c0c80783d713aa27444c489d70c9a0b4413343d7818213d4251830300b6403c36e843b137227644ed898b13ba1b3c2ca84df0d161934168876111ba2674780867f0bb2039c24186410dfe1c0473b8e55096e11ac3dd84490d560c741eb8383084a272a3b0c9db09be03048078765084a272c0478761022526e606084a30dba016c26b89b90d9e165474e83f50eca2374780867f090619041c1831d1fc51d962ca86cf094603bc1858f010cfe120c32083830716158401a8059067e1d9427690089d3b165402d86cf09ae128c80c90331e0219fc3b9877d0906190472a8edf0dde112418e838907060164212842b1d3a263c4c88987130a1a2c047869f075e029a74ecf791d3926e64f089df1dfe2632181c05b0256403c36e86510d8e0c0c16e86bf13723bbc2f988e29ddf194436386bf1dde17cc4e94eef8182194436386bf1e123d5c20b84051ddd3d5e81c90329e13276c7b589ba9ddf26f42f889b69373194436382dd0d761a442518f088607016c095900f0dba0c0c4dc88df11ca405c46c80c31ed526e602d8ebf1eae27544e889b91312266c26d8eef10013d5e0608f57131e260c7b5c06120053d5e060805b0d8e3afc3288f57206e3daa7abc0c11eae40de40086ff0e0239547a19036a067135c281500b8be20faa7b5c995082e26727abc995133a38d43b88e791e62410a777ce790ee2163a46ec0c105123d5c182900b131d1d863b086fe86071b1c328812b201e3bbc7b588e111c6135c78090190606101435f85f111b93bbe363865113aa27444e984db1e0240641818eef0be21afa7b5c0c10d8e19447b5898d131e3c0414483052017017c8014f6b8182128c3638ebf0ca23d5c7808685133e166c40083050e02017c13e8f6a9eaf03041388289060a017c06e86f11cf2200480189a08dbb016c097903300b6403c4e889db0dba26ec030812b20162382784c6c7050a19747848f56a087030437a904712fe261c0738f6d057a410a823c8011332411617090438c021afa820c56d1e6940fe2438128a0671b748079032a0531aec35f9029207b1a1434986910ada155429f503380b604ac81988df137238bc06080610eea40ee7a18ef6a067016c0958e350ee639548198e3520731dcc72a87751e86030481bc0b70eaa036481ac061137d40ce3aa88e4a03309c4144901906091b7625186dc9c63030405b827701b63b4c37884a91cf238c2393c7270e4a39dc495c7b712553be607382cf0d1e3be236ec05b201e1b744e88e2f02561dd446f8f43018240c677b902f840240b602f8304a0531b1c7ab46dd80b6403c185902913b6135c71a812b0ee61dd44728e551e86030405b844d01b6036432082810dba0c12814c05b201e0c2c814502b89da041a814c4df00b63fcc0958643016e23840608ed3050209dc182898b0caa166c1888684a04f0e4c812c1ef07d5408e34a82a0a043033409481f504d91d76047875d07b9407e2cd8684a03b043480dc0e1020d406602f85011ef2030480bc12b11a540560dc82a29f63023c08646dd80b2035436e8fb0a02713b426945d981ce1762807c491092a27427f9cee51c693fbe02f8f788e1f1cf43874fe580be136c7bc4b47818a2d1a7d1c08f1f453f4e0628ef30c9a11ac3db4805900a04327e8cc370466304a7d7c6c51ead3eae34a86c09f4b120c1c54f8f82c6068a7c2c34507d53cf62dd8f3d07613df67918f329ef7160c03183608c7f193c31f4f77899e0f327bac08f022139461a18fb29937135c2468409063e3f7a580c33d0aba0f324d9c129012f024404b8022936310841c98fe48deb0d0c37a49af8d86194434249ad8ca21ae24d5c2130c7d26a604d8128934f19347ed49a58b2614fa4c9c39307e526062b2833e91af1d5c3bb480588ce0f6a400c2cb01ce3cda3d7c5e10ec70f7c1ee84670ebb12cc08646df868a10d236ec31d08951b6677d8f310d161784351846507bd17661678f6c8a0b18f471441898ec61a7a039c4f30186193436e87bb0d45016e02d8189135e01cc28289ad0b33139c735450587ea105c2088405134a269c4d48345072617d41f5418987ea01cc20d8419135a3fbc4d2405b936201cc02d848b08b611742488497092a26ac4d289ad09d638ec2ec8ff50a2e269c21189af0d8a26a44d983910bc21a2c090c3d911861a8a02dc9b100e61d744d584eb00b604840c48e6b1359062626d85030eea3d0c800898100e63bdc15880c113262f5446b412193621d744d58061134a01cc02d8ff5135a136c28187730eea3d0c3a487711e62126c0c4859900b2326c05a8f770242269c72886331fe6114433f412188563eaa02dc75d135626c4039805b0242136c27089ad134e176471d841f134a326c4d480b5017602e41a18f55100104863ae89ab00b6141424c8073100a326c05d80b509d6145c36c89af136204844d385d51fa616ec036804d0f5e346a090c0730eba26ac27585050932145c36289b300b617644028c9b017202d44d2841f13520d0c36f8f250cda198458089811eaa235c0668bd5024239b4723805106a215ec1354f558182023c06c87539e861d4a580c4f30186)) (q (ReplayFast.packedGroup 6 0x137422548f1857e0b0c4784ed38c863b4a801c49120051ea606287a8a1f304f487c50ed858e43b2886c561221944063458ef0a18b0c2c88050c389ca4312839c04920e5024e1cd8092a03300cc8614faf8da240627bfc4ed1efd1d562508fae828f12443aa41338266051a3bdc02d0ef53f7e24684d71fbd444624c9110a13f178484f86a6a14f0fc41f7834d214d152621e85488f3f0e443cf4de38ca212226b2cd65045e08dc6a14d859016207444b85bf117535966f1822b1ac9206624e90b09017202c2dd85c11031202e44985bd101534be2768d2e9a5313b41e74be58932138c7924b9197ca2e440bf81851a51357e34d84d29a5f0c5c18d83ce97cb2f946c281771abd30a66978c28a23f198c244511d859e1a94087c469021d446e02f8500a233050c0e68c169eeb0b3c7ba500b86360c64805503b862e0c6481d5117893a44562758454a227127422a4c61811e31827ecc863063e21aa26fc6c31359113686c85d10b521ae20c4c4df031211327cac4131fb110962128f94a223138c22a510f82c60b94136510d88a20cf24d2c58d134916be2b685af0a7d40f625086c50ca23ebc35f903d0d75442e2de8610a213129c25a8706a20f0c3c3de86a68bdf257c46382d1127d17a62f785e90a7d44160a0813f05491db609a876ca207012c03541a98b4a06a2880c4f709fa04c287fc0e71ed911fe23f84fb09ee11bc369862f0d0543f626284c320a143ee1c8868b1ae543e6297816d004543ae875890aa1ef0b3c4f250f5809605c271cc3d51c712d1e3268b46a1e7136c77c48e985920b1c16188e8a1e30b3c4af50ef85862342876c2d1059a23ca872c04321c943ae1658a2a82bf010c0af50e98b4a06aa873c2c912a143962b5815ca1c7181486c50e18b9214fa385ce7d1d421c2a819c48d2065091e0ae85850ed21c5a122c24708d2091286fc0271c4d43760158e269957437465582351a71437611282231945436e059825d043143662d385d0a19b012486645ed8bda0d2c1f545cb89d20e4c21085cb06660f1a049c0931ca5435e1bc8557006a0cf286ac5530ab619f2869c4932159434624985069e0b116c23385031e0a043a6b9c4030bc2349c351845d08ca140c46b83d89a4f1ee43dd87571e460f6422d85028b27164c3414b9d806a155c1bc833a971f2e746a08d2702f62e3a5cecd7302ea06045ce4d73977e05dc6b950cf8f2a1dda66acb7d19aa05dc66550cd806201ba699cd331a6e072c6164d33838a06fc60d4d2f838a06fc6094c29984a072c6974c17982e07140e58d32982f30a40df8c169847308c6d081c51881308e0e381d11845432e00a80171261432614a8da2a18f1bbc3be50c5883e144a600cc01037e2ff2861c195029943062af814ea17f138c24c8516a17b03d414e81e1024942ee09590a2a1730f7485bc4a50a05196e35e86bf0cb63cd285ac4d90a050c8e26c840f0a0500160028322a16700dc01d8454a16313ac7924ee59dca3dba82bd0570ee542be2759078a15b136c28150ab81de041284fc4b107b1049e09384cf090a0fca78bd093213e38cc07481250176032c78b50a9897a12fc151416582ca15f2853c39b004542961f883ef090a133c0944eed89363bb2084c4eb01760422851c0e90209141615185050539069e72c81a681e7424c0938125019603ca850c9310d7d427e275909081ff03fc25f8108a13b3cd449ac6bb126a1af2834c41720d1426e07a8124a133151c7138ec702b9425e7828f32a12b089c1244b098e1e0c82063c0c71611424e0638e32a12303a408143e787ce10d2847c39107b93b4e05b8ed2a11b06c414e508b8bc21aa27eec0cb1fb9422603080d6a10f12fc25e82e30246421617186ba926713c4499508381360492840c05907093c2605b8f089ed73dac08a507f8bb641f617086bea0f703ac081507981de040a769c4df1da53c7e0628f1f1e6d3d561a18f54a0ef1a4c36050759d121b92839c0af01a13e460038f90a0e300dc837c56302a9006600480190179410e82180daa0db030478f8f6ca0d700e419f506980c214027aac0611ea9419e2538f6ea0cb0dec1b48488a0c715c42b7848883ef07dc1f6506189ae11320fbc1f707d5415e3a483b69e9310741e44dc79b8e089c7a44dc79b8e35a282ad057044e415282fcf471c59417606180daa0af415c676444b863e112a82dc63b1c51416631c8e289e13137c78450578446333a82ac2371985371e1118dc6a0a70b54828c1b10545413e24f8516a09b106c799504b81de408a824c32f01761c6a823c2850caa1d82821cf430eea38d281dc4a30b2a0e0a784c0c30c863c2281cc2130c9140de004806ca033128439ec2851e95001639e8004a02f017c055500f8bb60e4c7f9c09b07e53ade2d68eb68607016c09783029fc7197446e4f6b80fa0f7a7abc5f30d793c2613b8ed29e03176481d87009dff02dc777c27701b53b967d087709d3b10841f74e458822105c4da49cb9c52041a4dcc035067d267e18d84d291bb17cc35f46dd8be639121ebc06301550c0e02d812b201e0c0c1eb88e111be239446c84d71dca163a1ebc6dd00b60f5c40bc20513a50f5e02d86dd201e0c0c10283d68ecb1df4224c6ef01550f5e06089df1ed626f2181c30300b604ac80786dd07ae0a1432a876113a6276422488e28ec31b3c78044498caa) (q (ReplayFast.packedGroup 6 0x4c492680b5228207f41409250a4a708bc34f52518576493e1008304a49b03bc815524b8216492627f82050261491e22184410431427e3548465213d49063788f431cf21dd492052458726455a91cc05f24713d5e3658f56a4873c8c73b92419e5212a47b64e37892a0304168864d1dca44242548e36a47f193471b49ed8caa165c4f686829e5b1274796523d892a45027becf7d0f7548ee7f883cea47309f406e501d81821dd47a187711cf2407291bc08f246b125406087751e861dc473c805f20393f0e7988e79011e044c08884671f8548ce0608112a387197417991e7238548c604f8bd2a45f36f402d522d8bb6442a915c397010548a627685cf079a0f3c1948436933f10fc4cf52279c6a141c20d8ac6a44b106c283522388362a52910c40514a9487e20b841b14b548761e783cb072610da90dcd371ace072460d5219855e28a21edc40507b5485e1c983eea42b46ec20a89fea37f0e4c8df83f29d3b106c2028a0c8bdb0e4c74e45cb887a13e41c984210bda172a3efc4f90fbd2536100894ca427176c1a08992a39b0e4c20e91cc9f6f105c0308fb68f5f023c3d752118362076a907c20112e5483634e8e16a2a702548a9520b89da482a4bac5db0c21252e4a585d912e9482e26783cea40b120c02b475da40a10143ae5209811e1d8a903ce4304d9481623383dea03b407406c445788ae041a901c06306bd48061c9841d1f0942de3818e790eae1dc485b83daa35b101426c85030ee239e479891fa8b97172c8d64f518a7e39847a851ff8952140a8fec65d05ba1afa8fdc391100b023c40251cd89da47328fcc7711e6547de04791f5821a42e63818e790eae1dc485c51f3a3120f228f8cbd91aa605dc6bd51ef8afe183a7d6c0f71f5a008a8f6c55d067d47ae0779104a21b00e48864415882a141a749d06d1ea612a474950e78582439a7e6c4551f9a3caa3c6c03702991dae3b5878ca3d303141628112a3cf050409e826ea3cb07bc8ce48f1859223c28f1d0cf0c2547860a0813f0539477e01b89389f37022c7cd51dd897a1aea1fbc34307ee0d728edc55d0ab63c923adc75b061e04328ecc55d0ba5475e1658706a3ab14ac2e9445789da133c22b8e58a3a7133c08251d18a6e174a8e7c0c11c7e04328e6c32707911b5e02886d68e0f136c383514189b6450279ec4e11e792c0658083c8a3970b140628bd0a39339ec0555197a32e04428e2c52700450cd619a91c4a3270ec48c9869ea38f0cbc8e2cecf216600f2728c3f71ca1470e786919ca383058c32e82f304d946fe23b84d2a0970bb482551bd8b9a0f328ddc4db1edd46e6798875ca36f18048ce4fc587f23f1287bc2d121ed39be73784d2a35f023c1c891aea36b19741748faaa3670b946de4fa38722023c7d151a58826021c8d29198a363127c2118512a35f044c03e8fa29cdf1a5473782a30b6f16dc1cf51ad9cc2134a8d5c5db1f553e8e1fe83da8dbb10341c88fa284a3094424446c98d920bb436e51a9893e0d1421183849c570c6471551a799f237642888de6a34b02a43a7c6ef0e9d468e644851118cd46860438c58a33f1cbc17f519d8cba0bcc36048dd8cba0bcc46e519b8d9223728ccc413010e16fc1db51979cf602a289fc1fb00b5118627a8391011e0ff489f810d08c2465625b86fea3270c743208be4a3230c741d8518f8cba0bcc35f518d8d161a34515518b872244aa8c2c4bd230946262678106a30f03b4269518589a2041a6a2c2351a89460e26383f2a2d314848b44d5f8a7214d418d8d5e8c3f0fcc30f83ec930300ec4c05181867200e407f517f80c22e125d0cba1015545f639382d104912e0e06a8b82a2b300dc8ac517b8a46149434d51798162086a6cecd47037e36728bbc34d086545d61a48548a2e716b40dd43b9844635121dac3b5094a0ee28b8c2251b7145be8b5855d09a61a642e84fbb86e23eea8b6c0ef0d2a0a8a8b5c55d0b5617428b4c52b0ba1459e01b80bca2cb1a7470e46378c6e1a6a8b1c08f07b54586023806aa2bf07642ea40c984ca09b4064821a84bf03047d8425d84be0974244446f88de134a8aec5250a6617428adc4131a1945662af81549e3f0b4478f49398ac63ac222cc4eb12721162495c7011255455e1a683f2a2ab13ac26951538132008a8a8c2351ab5453e54c85d91465453603089fea29701844f3514985c223728a3c05f01593f8e16e86cb1fc5417e2e08087076d20e6061905e906f20dc41c80228dbf0e2436f8386a28b043404583f2a0ef157483547358efa104439a4fe188120c7c7f085029d33436483b85d09cdf13ec34a8e6f0545116674c8458a287104485a501d818202d480e51419ea63a4e7a28f2893db11cc23a910e91f7030474948f1858a0b044f648e991d223c447d4ee1893e108c770493b9276044a678ccf10a22372289fc391011e043403e83da9e3f030c06d8f1f0de212d477d8ef4a277039c1608bd099ef44ec67b513d817202ec011513b9bca14446ea513985da1a546dec0ef20a1368607681049b1b36346d082951b793636148828f1b1944de18c843f091144d62df8610a26707a40f286c09ba337446f283af187944c687c8170a25f03b41cd808291e30b04478512d8aae0cfa895c43b09ba12da894c0950eb1449e3ec87db00454496175909aa247127c2118514a24316ec2e088e28897) (ReplayFast.packedGroup 6 0x1d461b0810b09fe04c424a84ed148620bc73c87710ea2212425186510d8e13ec17086bf0d7617f426684d10d2221fc1fa841b11462284786832921aa0f1a43fc5032066136c55b88a5114e1e7422948498ca21b1c4244751905e290c1b08651021613fc09886c7092a1e8c3a8884905c221fa424c08f080a41fc85c482f94860d84328810b09fe04c436380c10f462534251884901ce200487f810d057a023c35f86bb0d2220bc25186510d8e22944538a0f1e1a0a142c88684905f042c27f813106c21b1c3288a430f462534251884921fe0af435f80c101ce043404786bb0d22133441782850ca21b1c35f86bb0d2207a4064482f90020d8408584ff02620bec2768831105e3c341598fc724520c0a424c6510d8e452c5188a4109b63ccc3bb879505c228fc425884922961944363849509fe1afc35d85db099a1344348910b133248a481585af016a1a141389140929b290c1b08651021613fc09886c701821e8c52280e721fe043415e808f10ff1afc35d887f0836105c545487f89fe10dc2fe887f129a2a3243fc4ff086e21fc4a6c061129929268ec83c890ff133427f887f11020acc79a9229136d291627f914b14620b845208a3f1092212c35f86bb09b6176c2fe84cd1e663cd43bb92290f2a442c4cc47519cf21dc493a850309b629043a88a329487042c27f813106c228f632886c7229128c6060808f021a044c25482bd1e661afc3b885db23712546140911a929b0804038878892930b3c073808f080a3dd478290b6927b0c9c8248eed09363dfc05a80b91c56420406c485188ca1aaa3a8c417011e49b21b0d24b06c21d4442880e7018224f44a48e2f0ee239e4086808b011e393c4a68ac292932b2471a87711cf20434045808f1c9e2b0249ec0c101ce473449e8e2f0ee239e4086808f05622b0a49ec2b1159d214677c868f059e447426d877100fa490c71787bb0d4e176c9008abe8ea3042c27f813124960d843a8893d10a2030424a85070ee239e43ba8f430ee639543d1894901b249644a6c2b106c12526030914f028e2a4249ec41b082e2a5a428c4950a0e1dc473c87751e861e8c87f82bd10021254060885101ba036413880b51e5a19141588a1b0caa0324140816312f92146030805f0402258a3a8d11d0ee2434477c84db1c5e2a521b0d24b0f460d843a88a4f1c5e106c3b98e5510a229240a38a5090a31dd47a187711e6239e424a80c109461e8c27691cd064e3bb452180b50dfa48dc06c834112a201643f1c59b07111e9e31c86488ea328c408584ff02621e8c2768e370f4e0fd420d914b10a621444f48a450726393c90082850caa38d42ed8771021e0af404a81f504da1d4472147a79c6e12540608a31021613fc09887a30a0e1dc473c8efb0f4e393c900808b0bb6043425a86a30c961dc473c80c11c9e022c08982bd083a0d149008495094613b480e923500b20e141c583170656166c49e87e3050a02540fa92068f4f1e8c24a85070ee21dd47a18f311cf20304276894d0f5e28f43d3805f1291253651f9237129928c608584ff02621e8c8e68eed016a28c48a5c41b080a28fa518c4950182141c3b887751cf23cc47a180d900be25343d78949840225224a5c05f128d0d863d1924b14623f5c3ba8f4322961dcc72a9277021613fc09887711cf21ddc3ca8f690402030424a806101b21e8c51884ff016e01842768a451296160c1b0921d0c29452e3d1924b14623f5c3ba8f43229628d4060849524fb018477b514b8f4628c47eb87711f42042c27f8131018249f48a54a318836105c518527d8caa0a1424a80c10eea3d0c7b4849d0f4613b418886850afe49f4030836101b20c7405a9112a4fb28cc15d81fd132949ee26d84950eea3d0c3b98edf0d3e494c11c8f52a29712543ba8f4322963bda93cc2811e9d3fde2388ff6a4ef28bc0a38a32a4eb101420b8a2ca23b039c77d8e790d1e4472933c7731caa051a91fcdf31be2181c6f75163818a48fa03ec08f080a499c28384a9094a116c088807d22c549ce22f875aa4e312a4799475b811e1d6c1ee521d863a16e490e526f8c02497a3aec08f080a499c79982bd0ee21b0473c8f310bb61d728fccfa123f149b61a190b6a4d717341e744638222044c25a8462a1a3105c8685269880a3f0a933c4051e663f0c3b85265868e0e0a931c27f04ee27ea930c49d0911497e1768faaa4bb165c34247a38f4613fc0858ebf0261496e17d8130821f39e477d86a70d5212d408752518c72489e2b18648a44709c434149ed850e27b2826cf23209948563298684a41f018c8a6c58317cd4416010800f0179418605891668f47493405a9251249613fc08581310f4641827a3cf471c5d418624a8acf1c5e1dd47a18f53050208044be47a3a49a494492587a3021613fc09880b5092a489c3b987751caa3d0c7a98281241e08bc83047a3821613fc09881fd1c6e042c27f8131016a125406084ed220a036c7a187750a0e0fd43d19222a20b02d406080ef09da13fc188914d220a133434c923aa20b441490a514d893a114c39e914d142d4856138849d087a1144323864520e2496c4cf84d3072a3fc429f921d0ca6162c342514d892a453490a8f459e8a036291dc4512475496e1158b14a4b302dc56552578ab61922911c4951f6e488a92ac6970d32269473086530d05494624a810b09fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3b9e24b8ee6a57f125c7aa528186864a023a9c08f08020d0c06087530fc142ce859906e9fa3125c0308b06937315844dc4c4f9fa2313a95ec0b501fd249e4938ce8a57709dc6744ca38052328a95cc0170042034489b52b7893a1a1295ac6510946290c34252b384fe42e2820c6512372410435d4f6580ca3d92958c2a913414abe2658104a55b0bcc170828aa55700c405e4ed1816e3b4291cc495139f030c91c45cb939e13a42e548a182560b7c78b412385c6228478e84d102454aa62088feea54f023c5078f98a39f039c8e74ba180c22e843f052a5816a4172951ced313ad3fc63f089be8c37169c30d8ff0a54303545bc526d837a49b294fc1bd02994a760de8e5ca03306f480c529b809201aa123c1790ad201141235299888e342294bc4830cf933060e281cb19814a560de915901fd4a4e0c9867ea5230d4c036528f8c7a086a945c2c9021d0f7618787bd0e061d5c04785e107b94a262518655050e407a387c70f026547ee164810f1e7d47d622e80dca33f3f742445147868610041ef505f8722417a7f6c65504d53a7636286510a151e0e07a84d285330a643c14e1f8cfa1a044d2828a94333c0c06b4a17863a0d72509c651100528460368788941b166c9444a0788d23f6a4fcc3fd23f527a67f68f3287ef0c7c1fb47078e0e285a4c6c4a10a2a166c21947078e0e0adc4fc49419e86467a476c0c10506387a383d28b142e250415e8a1111da1c1c07382d513d125064a08a190ca21b1c35f86011419250650888ed128204bc5098751140e38b4208877d0dde26324a0d28b142223b40608495142e136c8dd8ef90eea1df44f48f430dde3a7450384ed20f202d406c805f0402250274ec411131b07f4100898d1282021c8a34a0d942223b4506808f01823b6475f91b9142627a42ed84951d3a039c8fa528d8a4215b4324867c9423285c9468a111db23b54509528d89d642ea7c0c4a31f014a2e76c8a12a513128c1c5528789da42aa942c4ed23a60f3a941d0a92155477632891dd152139f60a0813d04c9328e2a28ca28d0f03d434a82ef0545000e2b585a50005147e75583d11cfa147c34351f1a50634940bf91f0a507050c0c291f0a5030b2406091ae975336941ac8ba8a4ff154c2e845898b1218d28dfc4f909da46fa93bc2f701361b0426684d107e612140944f679ece3dba39bcae30b5a1cdc0dd4d039a02181c681527585520adc47c40898b4601dc0448e9b9d3606aa939c441043547560f583f28e771cec04451658a4247522b7c56f20c60dd471fc49d0679387e02f84911c7e43fa6a2d1651c3d2b0656082391a8934e611b8d38a4e3089c1dc526d832e3a427b5c3430802023c7b55269880e283a30ec61d0b11057e013815f1d8e389a92cc031033a4582925c5e1080e1a2c7ca87911f673cc477d8fb308ca1a8a134c2850caa09a291bc49504cd48d616b812b062540a63639028873f026c1cf5229850e470290ec4271fcd48263288f718d8a3dc27f5cfeb0a7d481e20f9216a3ff04b45ea51d98d9a145a8e6c4a10a2f139c09685168b13162434884de9fd311747f451c784fe0bfa8a5c2f12295471605780bca07f40fc36051bd8aa619fa75dcebb0d0d46e632886be993b46e464c822f193946e6116823919f13376147829519b906b62d181aca3031e840b88053091137ce1f984329a7729642008a6e995b34ec11a8237044632b269dcdf3044a08e469d4df39942089c6524c17802200240354c0d982e07440e38c0c8007057400181aa9a0737cc68185111bf945f62688128a0bb09ec82e516b818a044a8a7c49f0a251f8624b87e0a1070b7c841514b819a026c8a4c0e9025145161d08445063e46045bc4ed19da2112a85cc0b71da2051a85bc64d22f9420680e86df0871415e82b8ca7044a34f282bc235044632ba80ec4a3094210e21ccc39907e523362f08f049193233c46685bb11913fee1c883f90b76415c7994feda18e02a27e9c13b238a3ac210bc639042d3ed62768393084246f23b6c5450eda0c8439c87129eeb06740354e6f880a2662233c69509f639ba1afc45f08ce0d7a720c0f50d2a390479740d3892e119c069835e9b6f126c8e343b9877234ec1158db68773087c1dc4f5789fa03a44cf4f2d8caa0a1c8874f059e623bec1ee4a318942139c28949ab8b5a16a41514805a2261922125c64d049512967988e7910090f663c887991e623c8c7998507094a116c1ec48c3887a110432446ab882e3fea1eec3df07ba11947f643e1880a283c3b8927113550446089811108ce11a425984b507c2230c35549cb880a49a44e58771146139ce0968e329c631a5435c4e2b81de146a651c35906412b260278051091212747c84ac1996208dc6514a9189421b1428b4a8b81ce0b0408844638592118a527c0bf090a4512522c6c70ca24112521c5910b163cd2231cefb1cf2118a51fca2b0bc2289a518c1130222117c8ff4a0f9e6239e490449cb8e0642e43ab845b07bd26ae7998507094a49ca4ccc4db1e651d8e0478e791e623f0c15e86bf0bb61d8a4a6c40500fb3f0c3b8807c8ea30d8427f810b02621b1c32890450ea123c6323849d1ce523a67da90fe914b23c447448a185c23d5a32cc6591355123e1de916a8897123c225487f9cea272a403c353100d069e08481a6909313cc7e946f588021bd2417c4911c61) (ReplayFast.packedGroup 6 0xc5c05b8cb1196e0a043f785c711020c7c44682db20561f440708eda9153203444d8f09114d212e05b80c304ee410a406c0210a72203410c88311db2227c18b88a719ae212c13b849509d6444c05a91410fa2228e16b812b2179203676c889f114e335c4258ebf11521a2c26d849d0caa2c1c3e8820511463ca493d85bd03fa2032747c655160d335e15888a6960f13f4066913689871324261848893c71394289472981823f42390c7290e41277e7518f2693b71284362867c93ab066449c45e58b4a17924e6c0b5138b030c77749bf8bc23eca4dacf610f6e1c944c6c2cd0c9a26324cac0c31329268617f8f030fc12656030849704f625064a080dc931f0b1c4de8f3e8e4f03047d0827b0e4d24f60f6920691cb3aa4767806a8e1701847684449a3d63eb2204c655050e3a72124c6550b2e0a1c34241138e16043e124805b127a0c14141810f131e044c20488e5018244ec4da89a0881324f4124805b0812277c087898f060a0a0c0898495019a03a420d82f50a0e04a43be805f0116112249ec93d13420924154805a927b092402d810f131e09fc08982871d0626d44724249821e263c16d88e5018209244d0820513be106c27789c509b220764a8924e903713ac0778107227a06dc04a912e89df03bc20ac7a31d850926087898f103a206c12489e3082a26fc16e865d050a1b1c95a86ba882b043c4c7824913c6197416d88e501ce030424a8fe313be10543b88e791f62273436390448493043c4c782db11ca030424a881b1df2447426c84d70de21dc44e289d50a0e0fd449e90351ded043e4ca810f13b60924472827709dd265612488e5021e276c71b89e305960b144d08ebf00b50926124870b821e276a124c277103a206c24a824900b604ac85188a109da27544e280b71071092613b870b13c619341638249083610244ef470b932a0afc4d08495103a206c204865113be3cbc71787751e861c2c82e4995a5620bec13b8994935f016436f498d8186083c78349838ca23eaa46ec4eb020d1c9e37887e084970314393824a8813043c4ed827f081219443618f1b09de3c7447245ed8d862372204c9e3021e276c13f8113131e38dc47282c70c9a092420289cd1d1e17d404d89bf0bda10244e242498186125428387710eea1c8c7a18249044a4172089c9e3021e276c24a811311ca033407482f10252452c04589cd080a141c3be86ef055226847968599a05a02aa089c10f13b60b24277410f8942166476c84e7025a016c47280c1021e277c366842d12523f9c4e289bf07ea109c24b8061139a1d4c583928104e215fc4d789e2821f166476c805b19ae04b4472810f060a0a0c95889831ee20bfc4c689e2821f166476c805b19ae04b447280c1021e09c4143913b131e26841628f710226278a66bc599025a239476c805b0caa19444c789e30da30b1c7d086d0821f166476c805b025a23942508ee30d0a1b144f18cd7021e1cac8e34ee39db2016c2cd89bf00c23b8c13f81a1178d3b8e2cc859b137e1064030851103421e2274ec4a10d9a49724c6c10f0e551776203898c8b333b6402d859905f6139c2ee8a9111ca278c66b810f0de20304671d2bd1dcd17762738e6b13be2a444f185dd19af260c16189a08bbb1814250812d1f72139c28b898f1522278c2ee86d18e563c522eec6d113be3bec4de89cd021e239409685dc821f016c087827f1281177604d912520221772087c05b04fe03040878ff0937b3bec79885e1080e427a4c1c2bd1d3a278c4c186d100b60b2416388e523fe263a4c1c2bd1d3a278c4db91cd11ca0b244c149b789423b8a4dac0c1092a207440d865124be17cc30089df139a100c28387751e86036c385c0b70e163c3c4ea499580b619447b889db092a497c2f989df0c022734201892f0a0d260e097805a8227260c02d84ef13b603044a087e1137e3cfc087ce79021e044c2ed808b011e39344e6498389de3b644ed44ef93060c14277820100b513be24a80c109de0bfa4c1c495018249047a7470b816a02dc4ea85df893a24b22eec9a11ec2263a1eeced900b504462f083dd011e04422ccc70b0bba16644de45dd8e163b6402d85dd136a13942ef88d913062704250851507ea107c4c689b693071c2c2ee89b509ca2a422efc70b0bba26d42728a911db2016c38585dd136a13944e084a10a2a26fc1fa841f136e1784156899517aa177c13d89828bbf2f54892898301160b1c7828f3e8bbb1c2c4df85bb0c0a0e842ea8ed900b6456c68e84330a12082c0b98a9113823c5c46c82c91a0207ac0f681df03ca319468c8ce319ae177c2ee8eba9e2f026c89282ad1329345604d91248e173fd476c870a931b030404782c907ba044a385c6051c76175424f84e722464b0c78b904f0b76340410581ed03be07940f58173131a34646718cd718ca34542b3870aa09f016c273851507ea2734827898f1f722394060808f02262a441ee89e2a09f139c13d82ff0e563bec54889e30bc219343544f1789ce413c02d8f1725461b144f152a3858e0b244c78fb911c93c5e15e8e3b09ce448c961805b0c0a17542dd820b15224b14963827b01860b1c1628821103e239c78b92a2a58f261c9258990a58b139c24f851507ea0a1c13f8cf6a5872714960c2b700b53fd676c8ff500b60adc4ef4e83819a19547414ed184fe3b425b3c27f16cd)) (q (ReplayFast.packedGroup 6 0x1b44f682cb0f110fde423884310521dc43ba8efb1ed23d0c365884d091a1d9c4128e8f0946211403083f68ecf4404433885a8d970c5c24e84eb1d1e444c4128495254905c626c90fa82471f442028123062e003c0108017092a05c43d1806d09da1b2c7ab86890ece127479287e31d1e3b3405a88a30a0e1dc43f88efb111620ac778885e8fe301840108ecd06321dd47a18ee701ae02fc2618661043e2eda3b3c171024612543e884050fe21d9c173808b0a0e1df437786aa8ecf1f441a1812302e213c486887731caa1b2c276849510061d9c41e814710651d9e3ba8f430ee2030c3f0876704f610ec4354767818609ec3b3864d10f5200e07a812b02091fc620288831112499c81947a3824605c425188031d1e1fc424a87d1080a1b2c09585070eea1ddc7a18795249a13b418b831b016a0f3c2dc87a310a2178430848518e0e417443947a3907e417443d436191760adc439417182462144943800f002e01b409186cb0fa2101427f87a30f9a018444081710f860aec1b048818fba1f4429a852f0c0610dc3eb85e117b9214609186cb0fa2101427f88030fe21e8c09887dd0fae17841ec86cb0f461f742f0840506c2442c0fe87c28fe34a1c09146fd84fe035a091c4ff021a1f44202812310a6124c42286fd0ee21dd473c8f4310a21f1c1f080c10fe23ec409880e11d85214624a84a3062e0c64747882524721f942cd838900b240023f5c5e10c9a1a8a37ec99910ad124e27f87d106a610dc1a98405001e005c0308a10824704343e8800f087e005c401884509da124c421806d00c21bf427e80e90256048c6af46fd821a1f4400e8017013a1f1c047875116b5124e40188450fd620a43b88f311cf20d0c20286fd092603a43e348299cde215a249c493080a3d543e387750efa3d0c3778ee720ba1aac05f900510491fae18b87ea900710ac81d47f384e219fa3f8c5db0bc2335c42d47eb816a1f8c05b884c8fd3160c7ad47e389d2444a153c1b105da1a5429c8021054d1d8632886c310051b2e34a84fb063610fc0779012854f086415341238d96048a381c32311ae3942171c0630f11090e066914882e313b418b831b24d504361548851116204340b8887709b6090c3e884051e661dc473c82e3105220043e588670fa20aa44588171021a21dc26d84051e661dc473c885104860b8c00780170e06128c036888d10bd1c0e26d8f330eea3d0c24a8703062e0c6402c80610fc6217a381d00110510b8e14391c11d0602fc3e580e71f61090e3e884051e661df4377800f002e01ac3f4805f1ef220a43c485ed086e128c0558e8f011e1f2a0b8c243001e005c0b8806d11621b1c3e8810d080a2144146853900420b8c1448a3d05c247043818437043a01844158df71bb608fc6e042e3801e005c03687d1080a1c0c165c06100be1faa121c8b102e21944363824308ea1a14100852f0a4e28f42ce4243817e05c43e8810d080a22c442882710512090c007801700da1f4420284db1d3a1c0a121d11b20d21faa0b8c8b10d8e194427d84a3226e05c4010801723fa1afc17180d082e322c432884fb094644dc363876110a20c6418b8017001e05c40358385086a0e242bf87d1021a176c17086bb097a02fc202824305961f5c1ec86128597125420280e723ed090e202831706363a3c12188bb0fe63f94383424387b2183c2dc83ce82e3128c121410d9162194442882a9051a1f4400785390042005c43786c7021a0b8c84291b909a20b2c10e8881094605c403582438512407a0b8c4a3106a0c5c18c852f002e0e242cd87f102e2017c5d18bd304862eda3b0c4a3062e003c18c87610b2a0a2494d83889103214445882a910de1f44007801700da221420080610e0728f444042cb850a4082086c6c70ca213ec83f87d50182039c047810d0e061e543ab82cb050a451c44284a3208e1a14459857f080e184a165c7d50182039c41a92b90596128c7b5888486c30d843ed4ed1891a3f8274ec061111133ae3e885350a5e18142f08603086a3862630ccdd19d52636047868f131922c615888b0931b101c1ef4949892e49f2458c851116e0084146853904361f44154885111620c5c29a801d002e21dc34d84951292135425484d909ae3d5c44b88af013a2c1c1b09113059e318405a821f20d9252624a8405001e008400e80171e6625243b891270e460b6c4c6883c916322e44608405051a14d429c84db0d363ccc3b887731cf239540a388b109d63d5c3ee825f81ce097a69cc4e1116d335e32886c720f9303688c8c0c87730ee469c822f077132de7be8f6099631b1c8dc4b07801e008400e8017224d22a60f686ba90a30aa44288ed9051a22a43e5485185521f444288ed910ee1186073868d09c20304230485181ce042c15487d1001e007400b808f013a2c1c2168ed910e621dc06084070d1a3ec41ef887b0d8a1ecc0368850960f3b64431485190be01845b443df861e1ef438187570bc20b3c42883de933f1b1436688bc9153128427e843f09ce03a428b86c51abd229e217903a885b1284366842c913f0a1c741489b8d1e1784353488d80c2220621b8788878f0c5c18d84ed078d219e32886c31e3920c627b84e701de267a3e8c8a70fa20adc433480d81de0be23f7c4f7094244da3e8c80d220a22a441885270a7220343248faf113e226c4538643050a) (ReplayFast.packedGroup 6 0x16da405c4e911e12026805807c82df39f40b747af880e1eba403c49510711fee1d088068fef125474947f1818a42da3f2c4951ea51f7616490f6864b00bc19247db8a4214b4329858d256e19223ebd1cb05fe12a482687308fa305ac13646598d2e19623e3c4ed09d60cfa3b3c0770e751d8e2a88b0902651d8670e8d67030a2fa2399cd4102fe348a19ac4e906691c165e381771a8d1c0e29985230c9105360a7814d0a4600240dd454d8a9a437a36ec3fd20bd1b2e1a983508d93347c68986091a3917b638284871e5d10fe3009276881313a491d43f79c22385c3038e1884f310047aa412385ca20d2086c43f1abd01f603e8ed9021a048c3e582b70fb5043613c810d08120fdc364887a881301f427386a104f201f409187d10a6a0074297801707ee102436688730c06178404e808f080e468a204c3f700fa128428983f50bda1f4413c808f002e048c00e809d00fa0c5c204842d114e217c7ec8c828bdb09e403e81230fa20c5c00e8017222202d404e808f0812229c95f885e88131a843e885350a5e21cc30185e119210fde76c807c821b09e403e810d1db2210a13cc07d021a1f4413c83f70812216c36585ed10a51b2e3628655011e101c3b186e90156017c03087e525122112204c3f700fa09e409187d10a6a0074293801708121814364809d011e101c46086cb113217442dd8c87191e144463246cb801e005c27286cb0852222c036806116b614445b446cb862e0c6c1e44409933e2b7445e88a70812222c3fb82830ea50fde03e87d107ee0adc45d88a7085a225c940888887ef17743e8427980fa04343e8800f0042007400b8279104a0fdc41b86c90bba20fa088c40702211b26904807c87ef0fdc364883e87ef10b441688a7250220aa13cc07d0246043413c83f710ae216c16284f7087e44043dd8e7709ce357c0708f3687ef128427b8651257109e603e920900fa1f4415b88c104f610c43a988bb114e222203ec07d021a213c13c88b905da01f4086884f04f222e475f886f116e1a546de82b9102909e603e81230faa1f4429a801d0a5e005c35083f710de09e43658603011e0274648831118cd1b2e03e83f7040a21ba13cc07d07ee21bc13c87d087ef01f42854123824601f41fb850b856e22da281c08718950fde096812307ee140c15b88c08a071b1417b91dc87ef1a842508e8f0fa214d429783f70c0a180c28184311079140e00780172496140c71d806d0bc22e0403084311055140e416843184f6263a1fbc2fb09ce39ac1b0412382463b64153810d0fa214d42978527108621cc096887710621a5443d86030bc24a1c43185d10b763462153c4a123b1048e03e886f025601f4086884f1d7e22e43e8812304f3178413c412385ae03d4092808b1d7e22e40fe8815024609e610288b28247101c7828791221622da087c5bb118101f6091810d0fa2007400b810f013a09e4153807d0bb60fdc1f087c687ef176c3e8840507ee1944361850b057a272c3e787db211e235c73743f78bb61f4420283e10f9e1f6c3ee868b07b101f620283f70fb6215c24988c1040a21dc164807c87ef0fdc21887c70fba124e32886c31c6110c624984db080a25344cc87730e9210c2249c8471ee62262218d05f040a10c41628493104a17b442d44939ee607fc41044319086016c89c887a87ef136c15384050d160fdc03e89990f520b243b887731e621d2421881ff0dba417c40487fb208e016a218c40500fa0b24102886287ef14d429387cf03fe1f0c2eb85c1010e2fe2153c08f0f9e1f6c15381ff0f8617040438c590d9e0ae43e543d989b20e446938fb30d461dc422e8502854f14d429381ff0bad09e615384ff086a005c00e809d0fa2101408685350a4e174413c83f70ca21a541ec8c8708621f5c44984d90eb910c6202843100fa0f8415e91aa88631f3c2dd87da87b3101404787cf0fae1f6c92f85db07b23e521fbc5270a6a174427f8435002e007404e87d1080a1b2c38186d31f2e322c04787d6854f13fc21a8017003a02743e88405021a09e475f82a7011e1f3c3eb87dd02e21f6a153c5270a6a17442028c8703fa361213cc5270a6a174442388570f8e214c04785bb190d043e09187d1054e0fdc07a849304f210c420288c1112e22ec1c884d90bc235cc1ec91350d12414c0874431854e225c1fb82a709b210c441e92a904021fd213cc123054e21dc091849307ee0a9c3e8840509fe230444b84d91e661df43998703086220f4163827904061fd2381c8c10da633ac45d449387ee0a9c3e8840509fe0c5c18c86510ec23cbc21a88bb112e176c24a870307b2184c444857f09460e0a1fbc2a7021a215a153c4ff021a0c5c0078319002e0fdc21a82a70926211425183850706166c03542a78a4e14d41fb85d109fe10d43e884050ece2f54686880b03fa0a9c3698d12854f03d4153476782560adc1fb84db0fa2218c43981711ff621ec043869505ee48ba365c8930da633ac44c43f7840a1f4426d84051e661dcc3a483f710c6417c0ff805a87ef1f44086820507ee136c20287611e661dc421887751e863bec18b83190d9612543b3883f018609ec95487e101ba1fdc44580590b2e1e8e25183888ecf101426d8f330ee61d2482f87711df644040ff87fa8d972264880882c88631f4420284ff001e14e429380171d1e127425186490862))) (q (q (ReplayFast.packedGroup 6 0x37022e0c5bd0b822ab266dd1db19b51f4632f87d09c8339042de85bf14d1390654285c114cd38ee2e08c589c730b448b146fb8bc21bea6e5c06100be254a6e2cec9171928fe51f8a2084931b3c1244dc1a00e3b9a039c3ff092e1934039489b87f6226a039c5e1068601ca093c2df2106026c093485381ea214a502c5e114093616288878887b30fe41ec4d73856e044a125c2d10495151e36185469abf2d6c8534d418c1638e2478c4b9255d13c618c84f08bd71b1447845e78bd6179c2f8807d0a7d15be290856e9a731944814458986a645121efc68f07bd151e5ad8588848f151c1234d2780b247c2476c2c111d91ca6200872881f303e41cb8f509a47017c3c44a37a3e21e22278c5270a7213c249ac319063628da349c6931269347e754806c9a3309fc3f24cf180be2dd23ebc27b058a1f5a50dc2c51435239621e88e4887f194421f4ceb88323d023d9c4a10f6610a419384530c8a19a49328cea99db017c14180dc89bf17c426f4ceb887a202c2748e611fd533a621e91db1d4933761f6807c98a716ec6294cdb9d46174a278c4f106363fcc03e4ccf899604a2662c475090e19f2212c59509461092661c641244515de2bb8e64995f107c7e54ca59f9e185264bc0f505d6414264ad05b0911324632085c69917173c8704c6789ca107c7c54c6581e2086235ec6bf0d7a121c8be4c619e6a26b2069cee70832034a629c40f0c2130de16389948fbf33c46e546fb87f6423a032c7df00ca1bec3a24bd58b7e044a226c65121aa1132555c2811f052aa626684cf05412a9e33f864f0c912a962f092a6953715b43424a63897a13341e448bd8ab222f251bc3f300f928162018f0492cf1944360491387e6121472444d598c2319455584d5146e259c48982db140a0b343268c5318ce2a924b3c4d5146e31945558c53154a43cc55444d598c2298c6328aab18a62a94077896712262f548518a0509aa2aa424a864d0d163dbc3b88efb040a420c3518a9b154d259e6298aa5040a2a9c20d80c11552080426d895112cd298e61b8a6319220a046454c9198a62a9461b8a630256244c24a80c1040a2a9c71787751e86037402f8c8b8402259a423c8471bb608ac1168d5b23be32e2633d2371551319661b8a6318ca3afc51b4c6585622aa2630cc3714c5314e61b8ed914c530de15b8aa89537178454d47258e4a07340e88c148e4b314c0e58d5c895705e45cc41218d16193406282d11dea1ed43db8edf0e4a1a7c929909480e7048425580729137178434584e10b760e447d987470f4a464a3f4c2cf11351f7e24b80650fd11c3e27287de864b1c3c192478389fa086410a92470c7a1e0a61ac141027632b25f9c27f04ee24fa1d5c3ab10712f7624a8f66970312fc152423b843e08b4657421799a233bc10b8b6d1a4208ec64f4b73816603425adc31906360fac03e4b33841e4aea2f4c471252d13c62fa807d0bd109a6278918a81e7025c0794265a1663c920c6c269031a09947428b3284d3195433f86851d0a11d41344b338caa3ba41364b318caa09b20c6c18d1d212c7e07782a2963b2dc40bc8b728ecb106c3b28e2e9633106c30a4b09924e2c2458686d516312c265848927924e087c58e822b045e330c8ef8cec924f33a44938225044e32648ef8cf8963b33a41168c9696370a7476282a292f725ac4bd85bb12f92c6658c8cc5046a326258cc22b045a3252586cb0d046e08bc6624b0d99f208ac6674b0996023274723800b12712c0601b91790a4a3ac257ccc6119ba0a4466d46bb8ca21aea28cc4e70a312bce274849d1e492b9e250851495ab033417889b295830a244d2867e86bb125c7b48f431b8a0d72418c2ef1061292603b8177038220ca1bac55706ea38fc2444a3d8d161ea2508c255091127b62ac81970b39276e03e909d0c051a4e34886931e1a42824eac5bd0e0d20168ef88049397476c2e8498f893a263c323867c933f039c8eb498f8aae155479248f18ca212843aa85550d09032629f816b0191201638a85631009235e52485d49163110c939485385d626ca428c85110a62cea428c3a910a1186630c90d89103066c0a9487b91022c34220844311ae064c58d887b0436087c58c487b91622b5457384cb099221ec15148d789961324220844311ae23c410d8219049a0a8a478cb1911022c34112822715f2477c58e48d79636235c1178b1c91af220458684cb0972477c08348bd8ac61a0a458c881161a2234019843d088602f2453c03523d9228e1a98070912707b41f94881846e2202014c359005122064408b1c911b132c25c8106910308ac58d866d163d11be263843d097211ba43dc09f03d62bca237cb01067111b6236846e90e713b41e6485b97e6028c612418989220622429c3af166121461d58b32909b10f48aa446388c61dc241fc83f188e380c1d58e0487d313e423b83e909a5211e6ed822f1c3520fe41f8e170752316241fc3a7075e314241ccc3718720e9c61a4837881a296a1dcd2710771057e560822d045608bc65241598ad6057a09bc1591d4204da419c5a521ca3a840d5483181ea408a311c08b22910f9e31183e68edb0bbc720402980521db2416c4971f6d1d8e01787628dbb138436e4279892e09e2415c4d92551154626c8ed0864b154419241d783ae3ada414c4d91a71209632889da8b6f00cc4ea40818102) (ReplayFast.packedGroup 6 0x204c40a84eb093a35cc02d828502260ac44ce80ef05a6059c3238201060a0a0449b87d100be12045ba41679ae6016c08982b1133a0b4c142849d09d619544098815125a3c9434180b90176155c0b78281060a49540b3825682df13ac24e8f251ae6016c14286550d06155c39e86cf125a02ec05c81130562267432c82d301de099440988151faa24dc2e9816f134a162c6b28f05205a40d22f6cc930d3a323a1eec6410d3a3292063cd73018d049e09684e72145031e06383dd13a1031e08992c1101e207446f849502560b5c84d808b0bda275c16d80c701d22c6c08981f32376049c3b889c91e6e205a407c99b103a237c154805b05b6262440789b513ad203e40e88df0552016c16d8989092a044c8dd87751e86273c1828289103a237c74384751022203c170481d99de275c40e8e371311207608980c11b06136c15b805b06060a1416983130d9e274c20d881c9b07044c67789d721e6266a677cd7300b61b1c677898923fa176c1f08a45139133be6b9805b1d7e266c363823d041e0c0c6778e7f042d357690d81bf039a36c212bc2d50891094e12b825305391006203840114b52f8e5f381771b0d182630586091aba360c0bb8be298db181c3048e1097f32fe45f781d118d92fe60e681cb17f1302672e81cd0396302272ecbfd03a23332660c3950799099672e826498033304600504383c6078449a41cf99a234740e78c0a9ff3136c7a2822d1ff140ee25d91d29ebf0fec4df85e10f22183a650cf5f07e5087e655822b045a087c6504a9b8ca62a6a81bc98d21fd32ce5d78223171508ee11d8cb2a02347249194249893a0922780c0c11e01032673e80c896eb23948088b74a06b1a745e24e3d9c7a3b9a37dc08f0df5062632180b7031135d6061827722e2036a5d1cd751746060469550299ab6376c0ba8d808fd313d43f490fea0470ee45b6815ea043163490a4cb3a2e232ca553caa70d09407e18c83170705405680a8485069a0e3280ac75907e6133c74d501382ea2e52808c311178d377e6b08ddf03022f9a1ebc41907ad402e26c84d709a9401e7d489cea00b03a43639087020928e63a88a389f0f125402f8f871c5d3cf63208f3c842b2db483d82149fff43246df4ffd868e0d2c2194c5d98b21a7462e4ffb84320ee27fcc49501823e1c7944f45892a03047a28f289feb169c3014ff3a3c63dba4f4c41b13d13fc620b922085bf37dc1488dac81e70b7c0794feb96b230f40c38c549fcb017c3b24fe180b21d927b5c4171b813d6633690568bdb17b47b58686937f0fec4df44a587f612920e1c17703853c1e3278f0689e314f427840f9803603e23d9c4f70f65019624b8064831b0a140c64d398ca63d623b3c1c90ecd0b861708d3882b305dc0ac41918322440a04bc09b00fa025a7eac69920293bf677e8f609fa3105c2088a5284870bd412144a5810e023c1c880a9234a1ba425484a49f9f18048c74c6585ce31927dbc2811da51d3e04385bf01521d3c1da4fb397ae2d641d78be89c77021c71d4faf82f22e8a64fcc9f25323482789c49700c2103439f48a584fe47ea394c7531e261ca23eec8a50fb93eb6030841917c13eae5448a6914522a1453d8a7304d2242273dc04d1cd12a962038aa484bf097c73d8eb89f071264767804900d93df613f87529ef306cc89741658bfe0592024c049009a39b27bbc9f104fa25527b9cff907913ae62038eb88a930d9c2a446d98db21e42134c0e704d13dc6209841914a509d613a89fa824304844f74f6384ee27ca681c27713f933fe6818cfe99b7231c87889448fbb1f7487589fc85a3242416889fa87bf10f466d411581ce0f7c08a47dd8fba3d8a7b5c1f3213503ce84980f29ecf26342ec4f63a1da23aa678c28319e13c762dd8f1c9eb71784203910a9eab166c7704f4f880e3f0a79fc2c7059223ba79bc40711993c760308b7e9423095c5084503882616fc2814f1b89ce04b473984750a293c5e273812d1faa145278ac06112c52fee635809f1825216e42d8bfb014a322242dc0a3013e313212dc85b013e029463a425984b2096a059c0b304293c3627691f29e0f1274322867c901b03a44064cdd86320c6c66e4f05802240da237c379006a167423790cd0add115e27684568a3f147c07f4f03801a007c05e4ef58ab646f228fc10701d204c20e1c1c30a3d3b8e24392049db70d4c21c451f8a3e1c242a64ea780923a9a759c4bd1d6522a632888a913593b4625e8ffc9d9312fc7bb4ec58aca00ec758820702a93aee03b83209d6f1e3418580fe9d5f10f4930466f8cde1222754c52d0aea4a3253bca8113ee3c2453b4ea189fa467a74dcfdd0251087614d863d04393a4e1438ffe9d23390c1354e858caa0a2a027c09d009e3aba741ca791e122a1235cc47909921ae2737c0eb0179013e027809c9cd70474098400387a2000a728c2770e0d2f7e1a9843286770d4c19d415d838205725eac5a303923aea5b3c15d20ea437239dc5a51d3605760158bde800300040ae4323a19e0c8a12dc25b091104ce28f870902650c86016873b064127660b980708bab06f42ea46bd84823d8a2f8c49116cd124e2f884928be70bdc2f986bc841706f410549c391fe16ec48447e981ce46522e0c5c1159a2f5455745c18b8227642dd89c28e23149438842698d1e09a43da87e89b83018424b8f691e86)) (q (ReplayFast.packedGroup 6 0x26bc104416780fa13e418b831b1032190434f86890d1a213407781671085048e03e8317063613b47a440d5894612740ab80d510de21ac42f84d70b1e1dcc72a814710ed035625180d5110e127445688b309ae163c3b98e55028e22ea06ac4a3093a055c03e831901aa04c41048123110a106c71a87770f2a083c69785b9201e1842107c00f004214f480e809719b9048e24e84a30412055c06a8131001e005c036847500c21064091901d17c219e438e41238a7a003c01084ed1a5e3d5c2dc820f012e01f418d85350a720c641f99149057a1adc4ca81230d35083e20c806100fa0c6c18c8e350eca1ddc045879512ea0fca104c07d06360c6444188ab00c2106471787650eee022c3ca83f319ba176c21c86110b7234ba06ac00f002e128c036849d03b606f418b80d51106018420c917f16f22dec33c843919e20e84697832503b22dc206ac00f002e128c03682090c8219ac339917f170a33ec44280d50f2d082624e9105001e005c251806d062e327c33c820904fe3262104c209088e4a846794209970633e20edc00f0a6a149c2e981da82af07f418b800f063614d4293820102a2055c2eb85d309da18b41e441db82aa055a0b7d13900b5059e15482b710ad055e82180c6827333740f78b5a822701f421085f516b5031e0ed8c0d00b705bc3ba8f4302de1df43778139022608241078245018e13ac0b3881f104203bc0ab805b05ce0a1404583050b323f94208840513c2172c4e3405b80b6059c0ab84ff11ce04c47758d18850b227c09c424580b6059c0ab84d71c6a1dd47a1827f016e2f743cb8aab00c2190418285c71381083e0ab820f022613ac8558167041204e416d88e70182055c24a8751138e38b43ba8f43206108260898ebf02ae0824107c803018d0826089813902ae13fc74a81311025044e0898157092a46ec3b98e550c9e04e46b9805b041213ac7f1865d05ba1b1c24e8285196229144c78a9b1cfa17dc4ed420982ce0b5c4d1416f82ae12543fc4139841205ba09ac13502720912104c28902ce0b841048991200a234a104c2890412083c1818157092a114a107c157092a083c229c84b018d09963ba8f43042f030c77f420f82ce08244d1828909d6127410a8265041e4154599866d042d0b86104816702ae114c17086cf13450b8640780c709d60a2410486c705c1114e144820902ce055c4c8897f0d8e114c0638e350ee239e487f829119ae078c673445382ce2644181c6c709d60b8624e826519a2088c10b42898412055c24a816708a60a244c8897f01ce1d444c291ad148a261a144c2fb0606055c24a81670ea20b8472285070ee21dd473c8f431002273c4d187ff0ffa0c1424e828885c3055c0b3849b0f8238b44158771060a39e440089a30ffe1ff4144c28905c11f060ab89970d9f267c08944538256082446a82d78562044a104c16705ae08240958ebf11cd08260ab84950412044c8dd87730eea39547a184530c9f051c06344538186055c24a90af016a3bba16bc11302ae12548dd87731caa051c063820904ee48f4124c0b501de2372104c1671d7e26420b3c15702de059c40b811282cf0b5c40780c702ae125410488d900c243443b987751dbe3d0c80088d308a6044c05a84db0d16035c555816724a609fc18291210492016a0b3c2d711b6055c24a820911b2018486887751e864004469841702ce203c06384eb087a3704555831d064a2bcc889849d0caa41c405d8b7115fe347a104c2d702ce203c06390490412236c776811301720ac471588d484130b5c0ab84d91c5a1dcc3ba8edf1e86114c05a8aab060a171446985c70c82044c34582b70d3e016c10491208b8b09dc403445385ae059c40780c702260ac485788d482cf044c0ab82d7102a125440780c709d646ec3ba8f43093a09940b384530c823cac79280b5063a2aac1dc8f6b060a23642e385c50c9e21fa229c167101e031c27582d7102a055c24a91bb0eea12741328f430f82057c79280b5063a2aac7b5830511b2114c2e2864f0d9d1f0616b881502ae0ac446a80ef02ce203c06384db09fe04c43e087c30c8e2074471841b108e08043e88305017e2542423c81505ae055c24a91bb0eea3d0c27f813111a6273c927416785ae20540ab849523761dd47a184ff02620a14144816711a5207616b924902ad1b3e0ab82d7102a125434591bb0ee63b7c26d869f101e031c24e84ff0262236c20891210d9e207432a828504921a143188846903b205416b88db02ae12548dd87751e8613fc098880f018e13ac469887f105635d41448304902b044c40a805b02ae205e8178ff8902b055c16b84ff24b5204e27590aa8ff346ec08942d7901e031c0b787f905ae478440947f982de0b6c40780c70ff2204e09580e9210601f445047f98ffa26d43fc47d185ca1f4449b481184fe02dc84445f1891a135c7b787751e8617c2407c157100738d43b98e55028e044a39ec4e7215517062ff8cae84af07b46af424b9c9e480404585db220e48ca0b3c9cf0609055e0b78ed90226055c158899c82af05bc0ab8ebf13b9055e12b88e10182059c4c582771f421fc412586f102ae089411387e11e3e035c555882f1376122c02c8305018e0a242cd84eb04ca068a12bc803022613ac276868b018e062410285c082df4b04089416782ce031c08980c104023edc18241678caa) (q (ReplayFast.packedGroup 6 0xbd4066826e803f047c362801e821b1a548f5401f823e007c34a815701a30adc1548854803f043424c85171cb642fc27384fb027e04ec00f80fb109a031c1dd862d19d1007e0868e5b003e005488886510d7626b41048e6d015a095406842098a6200541f1836306a1055e053886d023e139c0ab82090ca228c41258285094224a42138244850b14dc09f813b0a521744063424b894210a420f824590ba1ca44324209814e047c362886c82af139c05387c9025a2a4208fc0a70412044c08f8157050a1f2409d8141049603bc8f091eb09920b2c12290570cda02b2122c0a7050a139c09f813b016a09143e48871022221948f082e503da07ac4138e4d04ee3c7c24b885c8597139c27b813f027614a40a08dc70d9a07ac06388711d4a044449e8864821b14ec294810c84971f2442082cb10c21a3c216887111f611740888f0110ca0184125885c8597030447d845d08ca3c048d7805900be018443287e71eaa2172142c0a7050a0a2617591e0850b210405389b50f62209a104c113024e082415b87d8848b3f9c31680c68413055c08f827f0276050417f806d016a07ee6568f591955076e0fd805a82af029c43c8123856e22fa08fc0a7027e050415e829d023e21e41548858823f04fc0a08113057a0a74053811f10820b3416788270f621f2208fc13f02820af414e82c9058e0b0c3e287b11045044e053886d056e22d2086c6491e0630d2056c13b0282087a053c1fd00b604fc0a080a7053a0aec1578854814f029c0fe805b06120c0415d82af116a215491a82d905a61f6445f8e371075029e29d813b0a52050418383010772192418490be80fb36f402d407589ce04b4848406d8e5e3d0c3958efb1cf23db47f48f52803b072c69840178646314a007c01d022601d40ab80a710de00740ed8885092e0184007801700da01f427c83170a7214f418c85271122043405688b90ca21b0c26f85e70d2a24d48dc884f011639ac5bc831f11563abc13f811f239e1f52086c075014e22da056c0a7105201d40ab801d03b62214007801700da048c4378061081a1e2434583170c5213c43ea813105921c9c5bc8ad116ee2dfc41a82e507461fa442740a7803a008403e4075803a13c400e81db02ae01d442f841700c202b426d84ff001e005c036807d062e04c43e58b7916f63d1421080b5222e3f6203ac10d02ae13fc0078017003a076c0368075014e13c4098917f0f99029e24a80ad021a46ec03a877d0dde00740ed815709e201f418d83190c3e022c27f800f002e01b418b81310f9a018420b81131e9a029c5bc87cf0c520ebc5bf410d815a043400e81db00fa0c6c18c888b082e434c3be86ef0412187c107c08b0d5508260ab810d003a076c44584ff001e005c0368123841e45fa086c0ad09b613fc0078017003a076c036815700fa14e429e85270d86137c40485e70d2a0fd449a91b901160af47358f330ee239e4919810d22fe0ab442240ad815a13fc0078017003a076c03681570a7214f429388c111121b0c2f3917f126a39ac8dc40ad801e005c00e81db00da01f4056842111123a745ad83c7082e185a056c0ad062e048c24e8b07112e3a3c88b883d016a1712091c123092a402c7b787751e8600740ed820910fa204426a4209815a007410484f10fa5082627f800f002e00740ed806d02ae0c5c1048061063e2de4107c4f10261082600e888903b701f418b8424824702b400e8157021b13c43e540ad82ae21dc03ac4950592490c88487bb0d4e176c5ad893507ea022c23185068043139c90e401d80fa008400b807509ce082403a84e700fa13e400e80e9025a3454086401d815a0c5c03e8075024646a40ab85350a4e007442f806108321e2420f88630ba221dc2dd813996fe14445f4401d815a01d4091801d03b5043e3459106803b04e418b807d235214d429383f5083e083c28885d1003a0a145bf82450592043c44c428583f60b2a122c07d06360c648088b770116224a00ec00f0042007400b87cd0f9e3c74893420f8a5e149c10787cd00c207ec2ce914d0f7d083e060820f126a022c13f8ba111160b2449d420f8bb6083c452888a841f176c13f80c123f61f8444c86f70f2a3e5446042098ca22a4436287ef025a3f3c068416786aa2f32091c4a100fa003c00b806b00da108c2cd901e81ab02dc37e407580ea02b60ab836080eb059c2488209083648943b987771caa1e5405685b900ea184409185db126a022c3b281471d3902b669780758412059c24892250efa1bbc26b841b03b606f410782450bb63fcc2a180d5015a02ac045807519ba10e41a9828906420a12144c3af050b02dc7ef40d58412106c0b3849109ae09142ed8ff30afe083c06a831700b2018436f887d0b762222122c20f0412035418b8b5b126a10e404587651fca016436f859b0fda16ec3fa420f8412059c24892250eee1e5420d8317163218442bf85db16b624d4840808b1fc108260ab820882cf055c0b382098a1621ba0b3c495244a1dcc3ba8edf1e86083c69781230b7208240ab83170fc602d40b388771d3a1bf20b3c4db02cd083e0ab820f10c60adc44b420f892a48943ba8f4301aa055c18b820f10ee22bc88b827f016a1f944038b071d1e20f2107c829092a48943bb87950efa1bbc3b98edf083603540ab83170b76059c58c86110afe176c49a808b0156) (ReplayFast.packedGroup 6 0x5cc84580b70f19040602c828301ae02d40b980dd1eca122c22e84910d4a3f6c347810105f601c4271c4e3103601d448e44e389c6444476783731cb61b348b08f1712450bee24a849115262b148248a4b116a248407782eb182e458429f410188ba1aa47ed84950922422c3c68abb092a1244038810106e61c6c562410180e2176c17d8f851c9612ec26781008f1b176c038878d09ce01d4038891f123636dc8b08e668f1b0dcc2119111156d11ae06082c905fe2f44395872f096a3bec7a191f50d490316062846a8a3b138c7c141c1838214723a7c1c116cd16be73e85ae8baf007c2eb410d8a46043235ec4191ef50ffe0c983fe8c6b05f435e42178922085a2e2c13f0b89016e04a805a84270b948f0830305423f5410982e089e7050431c82e0895f104c3a74115859e04521ffc78d03f901961ff8064831b06340fe44ad8abe156431a446b88d612bc2568e3888d713cc326846b1255206e15a81fe902f0304164828305fe2f44395872f096a3bec7a186a508ba33b240ac1ff0c5a048a1cec303073a0b82408c4bd1701203e31580c69013015c0114807900e34b40e68d96900f06fc0e38d4290072fac34e8be88b4b07f489f895c835f169403c81ae8b8b15b42e2446f8aae11ba3ffcdc903be364a3fecc05039633223fcc4e506a60e4c20f8ceb1ee6011c73d46f59d721ba473c8f310de91fd66d58c25075e36923f7c0cd016501be1a9806e8fdb0c5c36046e586b20d545de463b8c7645e2132c2651e651476015807702ba1b943718e8907a2389c28e81aa8fd30f0c7d347e78afa14ea3f1c65d04dd1f5620884130be91f4627587d08fa7076c14547d1893a0c6c49646d9880e1b647ad47cf892a23a219ac0bb06690d0e1a18a168b0b150c2b4817f0b091f3630a90cf0a0d1f2e2be82e08f8b29cc3218a6c8f87127467447c181d23b0a3dfc28112b51ece0fc873703a906f60de8ebc85bb06f416e405b9ef2016a3ced08d00b507f60fe805a8f2f06f48b243df837a0f7a3c6c1bd1d6d1c460de87108a7714ec02d478b992e016a0c6c1bd03191cde0de87368e4f06f4793471d837a235a382c1bd22e51bf60de89de8dbf06f43c6461b837a186a367c1bd1d591b1e7da805a881306f420446bb837a41ba35bc1bd22b11aae87e805a8d2706f48604689837a41c2335c1bd1d15196e0de8ae28b93172402d41d983b2016a0a4c14900b505560de815483a7074c02d41d583aa016a0dac1b500b506ce0d9805a829f06f40a74151837a0542103c20700b507fe0ff805a8b9b173402d41bb837a06ea2e7c5cf00b5052e0a5805a8ba706f42e9464f8d1e1fa230ec061152917d656685f50c2f07f415d805a8bef0e8c49645f5959a0adc53f45e7a366016a2ebc5350d05172e5d681c516b100a65ac8c47183e00a462a40039d56000a2e2c5b305c116be32a838d04d9003e00787d08193003c064459d801e454a2ccc00f202903ce00780f288af003c22b4597801e196a2c7c00f1d2115260078ea08a7f003c74d453d801e318229dc00f191514e600787b28a6b003c79c452f801e2b02293c00f15a9142e00789b289e3003c42944df801e1a4a240c00f2569118e007881a88a7003c8204449801e3c3a213c00f1fb91096007861c8843003c224440d801e290a1f1c00f23850f1e0078f508747003c89e438d801e390a1b0c00f0b5d0c9600789a48647003c81e40f7801e03da0d3c00f034d0c6e007879c8633003c4984317801e3cd2184c00f0f150c160078e588607003c7304301801e0e3217ac00f1cc50b86007853e8047003c01142dd8a52474216dcb4b02ea2d3216cce0b1afa05f46ea411f823e07340e88c1285a7377c1698183030a2f1a169cf3b1a8d0b2e11b8de6836306c402d424b8596408c0af83b9016202f4077824b08ea13ac6b282d300b604142438683090e0b641888b9a85b309542cb926304ee2752169c24b05960b4c6b242d783c6031a169c05b059b07340e88c0e8597092c9089022851308ac1178d58850b1c1c4fd85bb13e109561408bf28497408c0af83b9016238a434b80bd090203bc23a90b10a66149423d8eb50496175c8ae84eb03aa18ac31682a3020a396c08d8130849714cc29281fd0bad03e600784ed01f109161a9859c84670aec15a895c820304c408042298ab61e9a110cc1b1ab602945ca4209841230ec1148c2e841308841198c3283f736d465484471b4d068e5d1870502f6404a0abcd35039630aa091c123183607446b34123839a048a0a6c07f1d85048e0e58c58823f35540e58c4a8227074460240d383fa034a086c533222e192206dc49d222e15247e640d384020532056c0d1015a0ff42028aac81a3101c209841b153902b655c8411153d029e0078e1f003f029c06880ad0f92007c43a813b0282036c069822d03f5036e06880a7015a1f2400f8875016a034e24a91bb0ee21dd477d8f4301a6271441340d3827a050432a811f019a21e413591e704e20af450380da815b0344053801f10ea136c09d813d015a02d4794923d1e8a1dd4138828100b23da47a187e7034615fc2cb859b10e2034c42e40ad90ea02b40608ed310d21274496813b02823d6409d8141195502b613880ac81a3034400f8289021a478415b87d909de225426c841123f20b9441d410d821a048a00fc01f0225047e32e813d0282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d6530808f11fd091e52983fd14a9063e0ff8717059a206c0ff82050c0a078c0f081dd031e189c316827502621ff441e853d06a612045f68bff048e2ff2240c1cb0901129e63480a118150e9e05180a116ae07345a542cd81d20b3431086330c56203c09f81e10e32151c0a242cd83fe03a416683a6889b219c0a243a78be61c640a242cd83c234ca13ac3ef026240ea0c7c0c7040a07fc0f0827501d21c640a286c30be5057e6ad81cb18a105160ff820504060e9c0a2862b051609541664145828a0814101815f05163bd20afc44d074e057c0ff820504060a2c12a82b5100e063c0ef84a6889b0e9c39c848708ea43540a243a7828a057c1d3820503fe080c0f081e703d60a2c2af844d10390e9e0a28563040608140af8559095a077c1d39148895b080c0a2815f0ab2158c42584fd0a4212b48a48475090e19f48c0862103f112b60af82eb07ab07fc1028868874f11d4243828b0d0506be098828b0d9d057e0a2815f0abe080c0ff81af0a46081438d929f0dbe00241d391851d3d09d60988c0882bf05140ff82050406057c2ad8275059a19b4091415f828a081410185250516057a168c2d11511057e0af8ffa874f06ec2f141af857a077c43b8879040a0be414681ed03d605142a081ff0406181425686330c5e21f433585630d8a0e9c6cb8de11bba31f40d78dd4874f071c6ca8d9b0ffe31cc6cc8d910d3a159c2d083d5074e170a43ec205040607fc0ef887710f209d440344ad895a18c433f85631ab912b62568d5c90f305140ff862b0abe1b146ce4877840608141454875901a041a3b5c1ff0e2f203c69945e385f21c5a2e1c5e30ed6170a437cd67046e388a436c13d21f20f1a434c2b5031d21965a881c51749207e6f281d11879207640e8d9703a2308240ec1c5103920164028d6b02ee2eaa402c18502f22e5a3c0c18502f22e7a3b4c1df03c24522119c17f197d05161028203051605120d7cd410e4206ba0a2c1ff0406053c36282050ed20ad415d8233028a351c366862b1502201c208840503c229a44d88a728ed3080c10281ff029e1da431682cc8ed334fc0a2823284eb0ad415d827504651ce609181fe8e2f1f746114713903e07440e68c108d8b08141018254858f0b1c16288d08bf70bac854407180e2372c3c445eb9ac234ac0bf8b948b0b19f4742867e8a7b3fc469d44818142317a22fc0b7155511361388255019a2cc2224c17d030e2e1a212c12918ca1fba191c7170ed21c4c39c8359194616fc2c241f18ad2161c3c08739010e328a032ced9003e109436286510942139c5188065218611348d884490d0a0c8c0f588650bf607c44f680c68893128432886c500ca3f3c1458847089a180443786be881b3b4c85c80c100c223f2032c40d003e1b1432884a100ca1124754887521aa158c16b844980ca1b14206845f0d22192491392570bd6194435f81df10da4ab2204ca2314523c244f2418f85764862032c4e70d8a28c41fa84a10a2e103400f84250ca213ec21e898f0c8a102435f8e3108be14f40c782bd03d6134424090211a722194815851d100a02fc86d80b5231e09540328dcb1965019615480648813103400f8448831f1b14212840d10ee063c338852b1462194422f8869099a1344815840903b521de14585fd231d21d618b88a890df077c436cd5d03b5211e0c9884690d721ac57d8235161d21ae112822315ed21a67fe857c90cb117c266801f084a1b1432884a10bd61a14240853d0ae237ca226c6c509421094861844c90c7030471e923290bf29741588a1c904b0aa4519475580c2252a206c6c50942109441288a9097a144c20684cd0eaa155c2ac865121aa0f3c21986010d7e077c06347558eaa20940cf801f0d8a4ab4229406590c6217c47a88c500ca23da431c9a11459217e13c8fc3011e251c3749016881b209400f86c5081a22a242cc05f04bd109600f84250ca2466c10192ac90af3d0c10b431382a20c4a42ac4cb1d4e0c12404c1e1101121464288ae915da0e9c575485383b6477a349c69303b1213e0ed87148107020c011484b887a110c8b3888c908f065c3424843837e2b92414c1fd040a1752410cb13162a134a0afc15f01620ee20abc157038a06fc60c481f9a96072c62046e58c1a182c410431186b61b946e6430d869a02641f6415184020c440fe882902a220a4188830d103e20a410281fd108621162d685d290870c4460081fc907b332c0e58c06905320f441448419d4e01aa41ec201062207f441dc6df01fd20d601b80fe8d9f1b7c3678c9c90530c4460481fc901311ec23b84431011208e07f8ec300620c120a8c15101fd207e2ad8b0c82a3157c01b8150803b00740e2881e9043315c0e58d62903f06fc60a42cd859a30e40e58d42903b071c61c478d838e3162398cc010e6e302200ec01d184d1c6e94f814f00163a5a1fcc3f91f251aa616382ff0e561cc477d8f2320ce3bc2271c2b902dd1096361865109ce12847f384250d09129e0f08e4888bf1b144d642fb94320bfa080c05902e60a0c17f872b0e5e1cc477d8f431e46035c080845f08d2030c3528fdb094e3dbc17d80b7158a13ac4908a15093a195427e88e485f70a0c17f872b1df61cbc7a1810108d23f6c02c80d7016a05cc4ec849f05f602dc27142fb85060bfc3958efb0e5e01647a180d7016a040423486a91fb6) (ReplayFast.packedGroup 6 0x296c10188fd094a021c8cc861713d20e3c7cd420381a623f408a877f0406487c09c86d309de10e40988d12848f034c09c80ef11fa045420a877e8407034c52e80d3022a1dfc47e8ff90406372a09cc0d311fa04543bf8a1d0272297c77c84db14b904e60a280d3022a1dfc52e84db11fa2874073921f13321dc473c8f31100227bc32e81390c2e1d744fc84d114a61d447614139a36e180426684d1149e48a4069813100e23b0c21c412181de13bc9378466822b051406981210c2e049c47e808f0802091c0328a5f14a6030452d86fb0bc204543ab8a1d14ba1ee42068fbe8243034c0328a5f14ba1a2c2008a5309c2049c47e802114b616ec3c68a1d0242034c52d84011ee203bc5298a5d0b76139c27b865502711036069840114a6297452d85bb1ee203bc34584e709ee192c09cc18914ae1f0c28e82bb03b6372c09c8070880301940698a5d14be1a2c200812711fa17e49038caf011612141a587a913de103442f478d81a60ac452e440d81a6297409380ef1e5a084c4a9880b0502103452b45f981a6297c52e84010726049c47e80c109ce13dc42e85db0bf217fc0878a1d01de0f1c0f78e69090a0d044058a570876124442489ef1e5a372c801410f8bb20b3c087440181a610040328a5e8803034c09388fd0c2e023c216840114b603042f0811524d2287437881af016a1e3455581db12a51e36069812711fa10b452d86170bc249a43c88f5b14b91aa63bf8a9504e627fc354890d05ce022c7f2889f12c11aa6085878c84e709cc24a86a88f1b1e34275827f121a0b243fb80b51e151e3615b890d0be22a3a3bfca9301a60adc52c46bb89ce04b4573469390ae1dd230bc0d314aa0adc54645cb8b06106490145c18182101484b8fb08b0b06c40634307860e0bd2297c00b097b391c82b44ab89420ffa0a9c83502a50a2e06980e90e320a2a1ffc0d30b090c4e074853e8617034c0984307846e08d465e42f59ad208e46534091812206cc72942d581a613b428f425581a60952157c0ef05e909560988ec28483034c53b420581a609520fec1fd128508061a585c083fb034c15b893e83e3034c14541d181821f820e7c2b7055202dc5234151803e00440048019061104be6e68dd5075e20e2095c4bd09a20412069c151025e0c2c09581fd039e3b6406980ef1d8620a2097c20103e204ac0fe8d5d025e07420f8c12b040220a40fe8d33085a16b40f84201840a034c09581fd02a20b540778fd5024607c677a85d283a3077c189418d8b962d640eb81d117d105363bf82410f1904ae09582010d2504ae0a881fd203249b494e84ab03e1034e06981fd01e70aec1578a4a81a7185c0a880f301a620a40fe8751103a053438240d383fa0abc07980c101a606340958a38831b073c0fe412b83fa0abc26c841112a208044a740d383fa0abc069812b106a0ffc1838277031a27aa095c01f03fa055435d929f0a46149429740f3803e207c421812b106a03ca421c1fd055e23e240fc81f03fa0544091481f905213b440f90bb11f1207e15781fc903b4a54600480780be233a39ace2d010e1cd21ffc1fd07fe20723bfcdfb03a2310a399c397230d18b666d90e70c5918d643d81c5108505961a581648c1303b491545a19722182451b434f869e1224029857c8647482c81541378522090409b40018ad23a2436d80011f8107c60fe81f103ba1cca0f8c3ff03e105fe5f48e1d02fe36220f8c1fd103e07c47f581d1100e2fa20f8c1fd03e207446238c5516b2307c0218323181618d41838c4285e70bcc2d0402b80563f022c3c77f0b0d21de32a848890cf0a34723485386a6443241ec55509e520ee00f82e08d9f11e4367478d983e07446c447339b62074461644ab838a1e32224c449171e1ccc2558b8a8e670614399481b97822eec1d78b50902b0d646d741f197d2381470e8c5903e23622403c1871c391ffe01b888088e711cc7d242518caa09423f1c0ff1cde04123e5c55b10891e0650d89248edf018412f4361832e4a4a028c05109110d5e2a9836082cf059c5e58de906b237ba0b3c16717920d6c6f5416786ae059a3b4c90913f62a0471b8a888e732aa432d471b9cea041238bc6450bbd1b7e66a8b910c0e1e0466643ab806221021d4c83907520eac6e741f18a8a07c2367c47708821f2a362d18d0d1e28a2224cb8f03061122361cc4b1892181c626469b892a3d1a335c4d5028e29a2317ca2705622a12316d0ef11890f961f2860d0c16358a1f2cd550c0e355a1a8c5571d950146028906507ca0d42315c3190d811716016854b075e1dba26bc2e9236a19642e2916c891b078c4b3426589ae123413246218d1616ec7af45f3856a0aec54245e398b2323c04f8be883e30d640f845c3818e1a2442945a1871a1f8a2cec38d04dd082e0a2820a8a8f16a434d42278a8e2e4c1138b888a8f088c11b8bb48a832ca45968607165514f668081cd198d10062008a7108322952226c59d22ae008a1eac4a11e9507fe32a80cf22ea45dc7574145840607fc0c7814507aa1b7c0d7c4e71e1505160a2818f03fe081410181af0a7a04c441d41af831e07fc1028203089a06ba29ec0cd0ed1149e02f8f14828b07fc10282bb055e0ad4514818f03fe080c1fe81450dbe0b94256d185163d1206074852687fb0bb48b642cd849a093c0fc418f831e139c36688151fcd)) (q (ReplayFast.packedGroup 6 0x210c02f89850a4e03bc24c84e709ee33a403890491f8e3ac42f9858480e32264421805f130a149c3df849910e2139c27b806d106e01c41ae843312561c1c0ff8462930b23ec22e8f0092a7119c26ec85f0576076a233c46709b917c615482b71499119e2f882b7056a09fc0ed846712f11f960ed89788be30adc56742498ebe254c567885f059217d413f82a90be249043f28a4d04922b1a4a9c75f0bea136c15b86a91df23ca429387731caa051c398830b10251d7e3c684dd856e248a08ac0c10ebe045416484dd156117ae4a98be0830b17ac5f181851f5d25fe23b918292eb166c036442f885e01b24b1c42900d9258662192311901257e4af8b5301422d924afc0a3014a2fd24aecc7f187e027c5e5495b819e0c224accd53046e383a1f2c3e502f235f43038d7e84970ee41258c9486b72ea41aa835b174d255e1aa83590f1125561728e288b1f03b43d98ee30b1e2032480c90116ed250e1e091ec870f0e1c4a1806c92a738441ac8e0292972fa41ac8e04928f11ec6674181830234946ad817b0cee34fa0c0c18102ee360433b8d709287251c4a181c51751251e62481c51b5125166a981cb1891250e6228b55189223fe1c388fe840308041814423884601b21aecf4306ba3e2406b493f8baa048a49ec9b50a3d24ee42e8f8d116524de0778303109a40e249ac2771f1924c603282f8925f207c4458839206e2092494c0ef0549059e0b384148f471e8c03648c5919e0ab4462490f89f6243a48ec2e9236a078c8b64389871201b2487c69501de1fa2215c42b00d924368d8806c8a9b3b1c2a646298c521b4a485c9670da5242602189078ad205e484c49058826101c4b24903828a2112480cc63013e300a47fc35900d923f60d885c291ef21ec1488b2691eb0bdc0f081e3207d23ce770806c80cf019c03648eb9c9a01b2474c1d90795239e33685de91cb033400748e3925e3f5a1a2c34500d923867c0806c893f127c03648dfa29e01b2201c403140a1dc47eb423f97862ecc5e7823f051e0bf440e43118622374a317c14503b6210a1d4cdd302ea35ea097c3a9025d034e069862e85a3034c16846c581a61b12335c0d30cd517ce06985f290d3034c434476981a61da22f7c0d30bdd01c6069807090eb034c43a440981a6102213ac0d304e91efe06987be8f8b034c3e240a781a6029a142c0d30509236e0698faa91b3034c7bb47dd81a61f72316c0d30c59235e0698d0291ab034c93148d381a63d8a406c0d31019231e06989c29183034c74148bf81a639aa45dc0d31c8122e60698a3e906f034c41b447f81a611fa438c0d310e122de06989588f93034c3e4420b81a6082a45ac0d313f922ce06989fa904f034c41348af81a629aa456c0d312a922ae0698a60914b034c47f48a181a627c244cc0d314cd225e0698a6490c3034c430489581a629b2449c0d314e122460698a749117034c4ab488981a62882443c0d31201221606989f29107034c537488181a629f243fc0d3144521f606989f490f3034c539485f81a62a1242ec0d31501215e0698a7a9093034c534484381a6256a41cc0d3118d20a6069895c904b034c4af481f81a6251240ec0d313c920060698a1e8fef034c51246d381a61b4a3f0c0d315111f4e06989048f1b034c483478781a623aa3bfc0d312051d5606988f28ea3034c484473d81a6242a17cc0d305f11cc60698a788d53034c543461781a62a0a2fcc0d31455157e0698a288a4f034c513451f81a627da119ccd5030a08ca28ed20d1c3513be2518e3e8927132c26284d101de1cc2240c0d30fa510e60a285d4882b0e1c036440d8a222f9a200c393048f3e1403642439eba0f5a098cbcb051e2ec2090cbcd05222eaa043c55f0ba101b620081450242021c03682b9152901b6090806d028a05bc54b4121848610540b78243081a091c0438121018609ec09888f501d21a6c05a88dd048e02dc5174415856a021a090c121087227fa206c0650efd04c60438243024210343bf841b1c5e04c43bb87950fae279c176816f13fe48b44c1440d80ca090e206877f09ce090c05a8f0b00da021c20a81211402030c13d913b1469090e043806d082a048450082c504f6090c17d81db0a4d1056036840d0efe049c487440d80da021c1218121140209ec0618f8703b6258a121c06d15320ae40434121810e01b409082b71531048604382b7024104c616087ce82430194098890d010e2094043877f0cba0ba42f88a8f087a13ac09042038b72031a098c24301d21e1c123840c80db10e40a2808708021aa4036873d080101b6098808704060b24200841505fe01b405a81ae8263034c101810b0261080e1018439856e021a101c2030802021c21c86050d51119e02f846a8873021c15b81451529105613f8086881b1dfc8a58719113e185c0458755080a02ac8638fd68803091c04382b71465091e1548086840704b4486411584fe3ef2043c0d314ba034c08a877f010e13ac76a8a56810f034c08a877f092a46ec3ba8f43010e27bc4e280b50a3d021e06981150a3e034c08a877f010e12548dd87731caa051c52b885d017202ec24041398a763b42043c1390406021c24980d3022a1dfc09c820314ba091c7e889990ee61d2452986170dba05ba043c0d3027223f408a877f09de080c09c816f01a604543bf8a531c5a1dcc3a484d90872) (ReplayFast.packedGroup 6 0x1bbc3ca840907c60df44448eb90ef21d521f1c159103e01c408a84ed00be001440e8789079a0f242dc832b06ce184403583ed07c622e2204c4cf20761c64185426789764622116c55f00ca17e436c808f024e1d520acc86903b5030e2dd8314800b051406182b7000a23e4061815900ca01c40968a511f9210c461b84231481030e00280710eaa11542af84db08363f5c3ba8f430ee63b7c3a48495047a102449a89c509d612741338061016a0c7419385df1e7a2002002c071018608f4085800500ba056424a855f23761dd47a1841b0616128c40084ed19c608b2251c55f0b76125411e855f23761dd47a187730e92136c204927b09d6127413384b123210e0e2148106845b0454204832704cd0016038810b047a01943ee80050bf23e840888791111208b421183450abe0e0c3d4808b1cd20fc440085db1f2908b600280650bf23e8437880c303a208b4773449b84fe11aa249c715222a477c858448d92c6237a245c12b236d0f8e194865d09f6033c10084c3091211041f14473872602da233c03521ae0d1c72d92910cca0122206c063083210343c44463822a130a22ac12700b910ee2d3871c87c315fc1f0440586b20e221dbc5cd00e10ece1a0873f0689056602e814502b10c560a28070826b0d141c0405d80ba1fda072c1630701038e2bf838080bb0adc5254005858a09ec17f872b1cf248cc0468723026a1cbc7a1872d0e92472c07280e3096612a407089950da2042c11e843b1ea60bec248805d0146027c002840512c624c461f4005876e0ecc2a58315000910ee2739008880b019451d43db868a0fc20acc0c300e209ec34d80b509fe05640e7c30b01fd0566038827b01861a6c05a80e9039e041a0a3c97501a704541a2806c80e3034c15b85f302b21c1c03883db149a03a40a385f507d2179c55f84051fae46143ba80b51e862aac3f2415982b2034c0a385f5087609cc567443b856e034a1f4c09b0e3105660ac85f101a5073e27581ce87c30c7420a43db8552034a19ac27b0186017c4a042ef80da44b41bf415980e2034c34382b5036103d62a7815881a703d40694147824e01c2094c397012103d6177812900e247fc2fa8495019a21c427e865510be46ec3b987751caa051c398843d093a13ac757898f01ea0c0c0b18d3900c2105c138835c81eb01c427e8129019a195442f91ff0bea12548dd87731caa051c3988eaf068213ac3b88f3105ce022c07a884d07d20e3c1ed889285df0cd40948e9500e104a609482ef066b01c409386d282530bbc354807101ea1c1c8e685f5066a13b442f81291182030c24a8e51237620b43ba83271e86099e4e684548253193403884750916127408a91bb04ce1cc43b882bd0876030c09489330136224a19ac071239a17d444c87d5066a127408a873100c23b6c2a8831f17c2380c42f88a70d3a1fea19ac89900e247342fa870701ea13f419a873109d633a442f8e3b105618ba19ac071239a17d43498e2c85df1c1c34a80710d0e0bbc07a8871087e1e2c0db885f11261944032876d0bea04a429f84db092a11d47b787730e921b7444c8335118102de1a283ec80e301c432883e110be02dc2fa875f08c6149c233899f0e0d119e03883e10ca2118c2938467112618043af80e7016e17d442f84db236e133424a80c11e521dc43ba8e791e86293c91492791085119e3af80e7016e17d41f0885f09b61702231c0b70bea0f8442f84db00e21d7c34a926f0eba224a1f0c2b707c20aa452643e180e21a5415b80b70bea1d7c2318707236a176c1f091b7157d118e0388651056e02dc2fa875f058a25349378abe8303060469343118622105209bc1c7026d10de0ef848c886711f42bb4429898a215220ec8c5107108ce02c823287f312fc24941c98f021f82044c1c9011100060bc8000871713b4399438589b20fe21c1c6a10d890d4e1a98436866f0d4c19b433d86a60cf219cc353067101b61c5806c87030e0c036437f870a01b2197c32f00d90df620e806c86e30dc4036437386e601b2193c32700d90cae195806c86d70dac036436786ce01b21b2c36500d90d8e1b1806c86f71654036406980d201b2196c32d00d90ca6194806c86630cc403643798b1601b21b6c36d00d90dde1c0806c86df1644036436986f601b21a4c36900d90d1e1bc806c859f0dfc036429f86de01b2135c37d00d909261bb806c842f126c0364201869201b20b1c34700d90456251806c818b0b3c32740b780ca01c60388467124501c6233824900e2124408a8217088a02dc02c805f0c3a25e4214859b141a11cc2428341018a1c1c2e38163050e3e3c928826a816f01c41008217059202dc55f808f24661c047a180d4816f045412480710402085c05b829f240102de164806d1efa2afc05b808b240e0a7e2ed928b0de2035205bc06d016e218a10bc467159d045608a870700e23c2410b89231f522b3a08ac43300c201b414f820100e2118c233892319220452233c2b70401118e10082b712f110ce100827f040201c421992b3159d10ce100807108d610ca14fc20100be01c414f8433a566248a14fc20100be0a0c14f846b159d0a7e100807100be4aca100c0710f1a217c06084dd1f6e210a0ffd01b053d01c612484670f1a1cc435489531086017c21e88710f7e261429380ef00e2202c29c806d0ea6224c100870e80e3))) (q (q (ReplayFast.packedGroup 6 0x51449f81b081eb003c71980fd01d2452473980970012002c01b803104a613040638d33053a1414114823d01361dac0f781e7086a02b407a42cb84560b2a1cfc4550829094e27e85c104a614fc269821b0a660e7a2e0d28f0a7f00140f084638b823ffa007c097006200dc01c8e73229203a40f0800e84a70014458853e801f031c69985cf0b9a0e842dd809b03ce17ac3c5850514c60c0c007825306a6058c23145eb80e234cc00285cb05be0d4c2f58291188635345e98d7902ee07022f5cda71a6e2eb46b681770ec5172e00284070836171e1588aba812f45242e380050b76078404b829c8b8f16ec2e381e11b460a5404b8dbe8b8f078414782910b76363c04bc0b1012d16ee0a0813f23c200142dd85c185220a3c6c745bb828204fc8f08fff000914fe590828f165d142e03887d50836223a274c5270009130607480b90176007c285439780b21064254828f069f31e404f8c3081eb386c6c08be11c3203d46ad41498a5a14840a4864909d23b241e58451020d05261e581490a5a0d3c00f852b064905261cb929d069e0524295852109de064c2eb4397828a01c41cb846f823e1c9416b86e4872f076c1a7c14504160f2c38a80c71d663b24296801f10e640ac26384c1072e00e40ef81e103c607740d8853f22f200e4290865309de259c2ce834f0fba11bc254434f807214842be834f02c60e8c19e459b991232143038c868b2b2ef404f8c7a8b230c2c3f1458b8a2240ea2c2c345084611cc0f78cae86830fec1c883b10f3e1d241a0879323de01b22bbc2ed0009157e24f834505dd153e0b780048a9722447b088848a7300c4948452785d61e7228cc32717c914560d880048987197417880cd0912130c8f28946806707848b08033018d13762898fad093d12fe3128573048912ce5a780a116c112c601c87e28953257c4ae44a38ca21a0c9488114892718cc369843f0ca20d4c08a868287bf1c441ef925688d7058c0364455883217aa21dc28d10d1105e23a84850701104608a8380881b15b412241f7862a010c20c84130836146420381f7153a0d1481d9025094d07de021928709da1f04605903b094e00146d083c9014a07845c28ce7008e0d9c148809d03ee3412204c47307c70d1481341c5848a15c42b68fca8087344c0218cc9046e08ac688866d19e9061e57386d282a70af41488137a2da0012089c2910009010e0898ce1008607146024043808606540898ce103b234342d18c0500ee03fc8ef8d110d3a171438a8d0680870764686811319c22dec2048cf502a6342c1f181870e2a081c0c5807119a6181c0218d0f026e07b467e4153832e054a204c40907c61ffc07f440983261c521f1cd0b16f623fc683411387c6044c18a43e38ffa06c40ea81db03c605146868d0f00e21b243038d0b0cee2c22089c60503a6044c0eb8d0c86f7181c18a4351800a0d2e15482b110510d0e273849f0a290a9e8da800484871a7469041f5855a00120accaf901cb0a74002405d86f20392002c05d02b2017c002405d82b20174002c005056e253a02ec1f500ba0c54002828308363e1c01080c124e907d60028283024e019493a846b056e2942010c49505063f5c47187750efa0af47a186ef19da405c05f8622800b0014153887e800b090c0fa88010042017424a91430eea3d0c20884d902b2207c02f8005103a1954275849d12a22aac14080bf018202d41ae8755222e13f41b18eae854f07d4400802100ba12548a187751e86056422f881e848707d4400802100ba10440ac881f00be1e240fa8801004201742088005103a19540ac88a3022a090c5818b051d4e01ac01880fe84870564451811503ea2004010805d092a450c3b88f31103e001440e8655061613f407480cd045a222438c808b22c23f947e2803500e20d041bd8380845b228c107834500622234244402183ea20040ac881f00be001440e865509ee139c03284a10bf200847e48fe7025a01c42af87550826030492588890f12083c767900310fd083e451834522c201ac1f684c71d4d00860ac881f00be083c010842300e2228c2c1822d081a2df2116c159000a207440f820f0846008403887b10eaa030424b822d063a1af43a286e124f108b60ac820f0846228c25081f51002207c02f822d063e21fc40c9117092619c436a8281196508b60ac881f00be083c21188a316f214445eb420f80ca17e40fa88011112083c21780712496157a107c889094207d4002881d0caa2f7c36682a70e521d520fac159103e017c107805d085a01c40938755018207d44b1841f0dea22220fac20f00ba049c3aa8159103e10b403880650bf213dc276805f000a207432a8aa511120e4c1e481f5090a11dc1a2834b06a2228c20c858317b107d611684ed041e017403285f9085a01c40ac881f024e1d5402f8a31154a22241c983c9063a1284002881d195e39a40fb808b03ea125c12186bc83eb07d4276839307920cac8b0806d0cee016c2d7422d841e0174216807109da08b444487f90726107c1a283eb083e0e4c216843b18cd083e0ac820b07c60d0c868877d0dde083a1a1c3e302b2228c7a684ff21a21ddc3ca87751ed2105c24a881f00be001440e840908aa01c436385cd11120d0c69444558c0a160c2e583532426184a1f1c4ff02b2207c02f8005103a05140388fe51c5e106c045877d0eee) (ReplayFast.packedGroup 6 0x77c0d881e1036a06cc45182450a6a0e8c032852d20c6033c3ee80a70a2224020d5c0c7024e007c0d592870256078c063807103b607740ef81e1036a228c29a89010d821b7c31641ab893214440ed83fe834b063c24c892d017200e421e884f06763eec5ef80c703c606c4032801f09ce13dc8bd8e7103b611342c583fe831f126410386330c620ffa0c5c41308362abc0b0c2b7112d057600980b90611053617b86d2824b13f4092414190220012099c5fb000900ee1748004805700ec0228b5103b22f040e98ba50b4600ac5e2869d00ee17144278bba808b00ac0a68bc4807700ec5c581cb16a100ee432820b032e2efc0eb8bc103c604ca015c02b178200ec5d28045041607345c5819703c62efc099c37b1785033621b86d2808b00ec5d281d3171608d45b58cb303621b5201dc0cd008a158401d8b8b046a1e9c2288b6a819b00ec6594045843a2eec015803b17820abc0228633178d01165df8b8b038e01c43038bc303d207bc5cc844902662d8a01dc02b00762eec40d8044807703340158bc116a2158c01d833b12723b144ba8173031601c45df8b990ad2181c5ea8bc303de2d8a066c02b1782071c1d08045177600ec0ed8938808b00ac5e081c716a201dc01687671d1a1dec371844507a249440c781ac805700ac0ec81d710c900ae2ad802b174a240c0ea402b99662e2c5a8855b00562efc0ae852b0b4e16a42d58bc3019a07940228b98819b06940668bb8808b01dc0df856b21d21c7c36d804520b206da022c14115b608f449b8161000a0114148835516c505763138b8b037e2d4403b855b037617445e183a10e7500ae31c8b8b037e2d442ad8adb15b215fc0ae802b089208d41148e7516d6127427590591d46098456f84f282bb2e2c0df8b5100ee0694384870d07a21b9c0ae83a1178e203c2e8859f03550d560f58bb8855f2ef45df8bbb06aa10520ebc14503ad0a6e1578004843b19a45e341bb8ada2e2c11b8cb3107a2f120dbc23516d5063e14a8bae829b08dc5c5412589ee0c2a066cb1f0225024e214851a80a300c4214400f801e12140288127023200140a681b7012620c4554861f0da5024e0db80e9029a049407e8093027e049c00780cd015e11ec27e821d1ce2109c01b818f03c6242a0dbc119000a024c09f800f090e121423d8475037600dc0db85488377024c0a6814502320014028800f090a078c4898993099a24fc03e414d8136014208cc0510136024c0f1828d02320144007848508f603a409280fd0f1e024c09f80cd0eb216640dd80370062077424081db08c504660288093029a18cc08c414d83c6429208cc1270166014205fc09300a2003c242809b03aa078c3ac87048127049c0488051001e007c0498427006e203c059c43f0da5024600780cd01d2141405983de80a305140288127086a02b4040800f01960334074812902420244254825b052214140024091824e04640f7812b1216344a040c1e1001e11ec0748051010213f409280fd09a616d405780cd043a04fc09380cb090e11d40a28071015a10d409481210122082c05f819703261a242c985d68123003c24284750a4e02440028427072e00e41bf4129828a00c4035819503b602fe2ea811e80a3003c06680af08f603a427e80510282049c3e08119017e109c01b87ef084a141414d85250252051447a86d2825306c40a28845024502fe1c5821d0c110146028800f08ea145c23d8485090e03342dd83df09da02fc07484fd016a05140ee81e30d7e04a42138039006e00c40a681db0a4e1204002846383460d2a0a6c73902460f2437e8353071104a603884fd071604a40db80f3000a45ec15582b3108a22cc0a6869a87bf118c07242538aba174a028c0e900a20494096800f019603340578487090a11ec23a83df03b6051409484c109de003401b80bb006207c436982531da21a4453192570a760d4c1bc868284a705143698527000a13f448588f50bfa031c29d87e90cae19a412944ef803e1522260c03909fa1524898813b027e07e406386d30d5e3ad2098c1310952124e148825a87bf04b40a286d3209621a2028c00f02321f02007d14900a24964007914900a2011c018929112ea4582007c00f00a24524018819522c1003e8a48051008e00c49488e3322c2003c07e8e7301d213f40a284c104d607840ed80c707be124a260c051229200c48b0814500e20d6e0f081ef03b6055c00e860b1851094e20a816705220a3c1ad8d8a81eb132407a8ea480a305148a4809b00a1058e4ba8388812f094c0384051a29213040f781e100a2007c0078e3301fa39cc07484fd0da6194479789670d220014434917903b6025c07a843502c608fe031834a82c7133426486d30ca2115408a8163062e0dbc45e841520ee031a07ac4cd09921b4c348823f06a603d422a423f8992298c75980390aba14ec19e84ef0ade11aa028c00f1ce645240a281ef0da61944797886900a2259a090c0ad086a1e22028c4cd09920514038914903de079c0f0809b003e003c71980fd1ce603a427e86d30ca23cbc34880050b9645e43c4809704de10d41a98051047e1154090860702c614ec6c644558da6045435642538faa106c1548896827316740f840518cea1994831805081eb0d8c0b18138812f45240f3826f0901003e07491491c6603f404b8009001600dc007825301ea)) (q (ReplayFast.packedGroup 6 0x10744be896912de09a44b940cd8072213c004814500e2461401a823d066e10642ae8789018e0334110423d83b6213c004814500e2081c01a823d068a241409082210da605bc1a8421b829a086a110c035004a00244278220847b002401a8229822a01b2110c2211b0224247084207807200d451b841908260cac19784d502ba0d1413383ea82bb106c203841311562a740d78127000a23b44884113863215f400640758f8e0c22029c5350911009e29a842880470c0c03e400d86321fb2004c02302ba009c0068511001201d4217807109ee0dc41b1829f07ea076c10381e503ba049c0898cff02b2014c24482630af207f40b7823c840f076c0ae835103b6008c013800d0a2214240ae8da1001201d4217842312c613dc1b1829f109e05bc09390791cbe081c1148ccd046e346a114c07112f62324088822591160adc4b7420782de06c415e81f900fa027426480cf055d05760ae8075004e0034288837106e6213c0f4820682bb01d4013842f00e20034288800906e20dcc42786df109e00240e3400d801201d4013842f00e20dc41b18373053e213c006815d045206140f381e503ba06140b984f70ec20b4c16383df04b20194112867d198a38942bc8e490d3a09861688f3f039108a60f4818482bb076c0138075053e145c004842f00e20dc44278023018e06c40ef80650c5a0b1a011c009109e0b5a006c02300ea0a7c0138517001201d4013842f00e20dc40ed800d0227132423c913303ca07740f48541163e18b2011c009099201d4013842f00e20dc401181e503ba07a42a08b1f022621ea011c075109e0dcc1b88184801b002403a8373109e22340638039027e06cc40440098046250c0048027024e01d42118007013a258c83b80ff0a2200340d791850466139c2ae84f706e20d8c14f81db02ba07c4508825904521eca0aec67f0d0a1c0c29a4023804e01d44b1855d085e008c0da85d0804701d414f837306c60dc40138963085e08cc197802303b6049c11984e709ee01941ff801f1cbe05741849185020e06bc1148e4704c207941ef4261803e0f7c0f582f91422163a011c12709ce13dc2888da1201a03fc85580eb003e008c0ea806522ba033c71482f902b108ce2ae81be80a7014c1308b72844b3c8488f40cf819e21da10ecc6f172a027c60d41cf9006317404f85ec8387110c92380bd10d5069610c8cac82d3090442b82651165032e2d383988167302c5c2809f18d1015e27581a4804f015c013807506c605140f081e301960cc419580b30449032e01381e303c2077c0a28057036604fc03a83630626010421a83bf0b21015e013813f00ea0d8c427832f064e078c0a2843503be0784174804187e60c2c81d4027909e087402b83e7008201d41b88373028a07a40f684350c02032c3698d79004e37ec6408bd303863532065c84f043a08a202bc84f0666032c427814500ae08cc10e906b039d032e427821d028a10d402b8099046601d419784eb003e0c140d24057803e01d41b1884f043a051421a83f3099e12ec89481db06e60a7c0b4833d0166015c72f810680af3cac1d180570196033c18581f116190cf642783338aba031a0b4c07506c6213c10e8145086a0fcc266807100820dc40f281690aba242c163cdf91bfa181c6fd416980ea0d8c427821d028a10d41f984cd099e079415184bb01660cbc174830b02b2069c0b482148167133c25d906b020d010605982c7109e087403a837106e605140f781e9086a180436980279a6e2eb46d78c771ada009c02089068167007c427821d0166031a174c14504661662059c07506c6051421a9129057a15740598039001e41dc0db87c702ba0c2c28d40b38aba051421a81db057a02cc03a8363109e461403e85d10aba051415e8399121608cc26f862c858f0a4400282bd163e132407790a90d56213c10e814522de031a157c1fd047b0b1c2f742298aba186210dd185121502ce059807506e20dcc427821b0616081a059c84f00ea0dc41b9821b030a18cc119822903c6087405984348467078404d821d086908a603a837106e6213c10d81850c66053403a837106e6213c10d81850c660d8c0fc80f1027e06cc05984350656008c2138056844b0fcc21a421b80ea0d8c0ee81e903ce051410d8225086a099c1f9421b828a086c0b9807506e20d8c14f81e703d207740f282251cbe10d41f984cd12160ffa112c84f043b0f04063421b843601d41b8884f06e6081a10dc17300ea0dc41b9884f04361124185800f05e207c210dc1e50355081e66a82331639071e0ee80c6837f10f4835888c837703c43c141b7899e03ac2264075828a01d20d6c0ef09d63c2c08281ab801e0c2a03ac075109e0d4c76d83c1077e031c09f81df03c2078c9228993090a45240d28305007212148a481ce834b0c2c082418f95de2b8404f8af480eb01d42ae83c106760cdc08485110676139c01c8f0b109e0cec19b8499007214bc49640a798aa323404f8be680eb139c42780a70ac2214c03a80c701fe04fc2888f0b03b607740ef81e103c6228c2cb89610c5a061433881a2814f01940ed8145014e139c4278127018e077c0d881e1034a14440c741a5896203fa0c7c4a111460ffc2ab8245067a14b4005803904362584316806316de08945db40a789ee213c21e8499125a007c0c781a50666049c06381ab03b6) (q (ReplayFast.packedGroup 6 0x26c0db8056808b0114004814500e2000420c8407083600440f081eb004603340ed884f064e031c24785c9080225b444e86cf0122044c3699161030902463e3884f090a11f41008367060a01d40c280f509a50116022801103d6008c0668009109e1f1c03e80911b4207dc33b86690b5e408a048c01103d600040f0814501460c2c048809b022e40ac05640a3808a051400881eb121501160a28071000210641b2801103d6002426684d107d602b476181ab2055000600881eb014601140b7800500020514052c30b0232086a051c1450da6000600881e103d6008c004884f1ab6360470c8df71b5a1e1438f86db0002056c7088ddb0ce2012611b8e1a808b0024021401180120124008804501430c2c0214045802201240a2807103b6002420c8413080e106c1ed888312322a744b68327156a01140b788ed000901160a280710836101c4418817157900460228049019a051403881db0012042c94d80110832101c20d83db110625b48a482bd05ee040455e401183b60334022806b03b60334022929b0026005427880050696076c4278009028a008c02480cd0022005418982f705161b4c8144045909e01140638009014201bc2ab8049019a051409f81b50366077c189830b0256344c31586d2814301140378557009203340a280710012213c20c8413080e106c1ed8a9d0f8e0f3476480c704ce0954047c1df001d011603780490046051403881db0012213c0478419080e106c1ed896d008a02840528bef02ee2fc2050cb6916ba2d7c33b817516c5011605080a305b6011433b8b58811f008c0ea8009109e1e2442d825b0292060403c406f8092008c0a281db0012213c03781d5011e1e2451b80a990b6096c0a48079906601e403b8bf6811f01c420c840708360f6c4b68883030a2aec36984e303e901be0248023028a01c40ed8009109e1684037808f080e106c4b6408f8012051403887890107166c04f86c280df033400483f107b6485c02d8471069a01ba024c0cd001201241f883ef07b6485c238834d073601be19c833b0a5215842fb404980123c5c0418023019a051403881db0012213c02481f903aa01bc054808f0f1205240bb8bfa829331c404f8c1c81530f9427b8a371c1a354c1d48e0b18da010c287817d1ee9023e2ab8347173a0524122406f804601240fc81b1000a07540d98083019a051403881db001201bc047923f0952228c1a3408f800a04fc15f862d03fa0bcc8ce869122f24612037c023028a01c40ed8009109e222c41c808f04be31c46358c89190e153487240498106008c0a2807103b6002442782bd03be01bc024888b015220e2037c2290093213c00481db019a008c04184f7028a01c425081810f120964024806b00de05f60c183a9166e05f20c1c18302f22c5c6b8817d8cce3a9a037cd53162234940be8ea70cce34fa024c34721ae1994024806e84b3396c6ad8d811c32278c86b817918da229c705422983b605b40ed81df057a020c011814500e2002442780a904521cac4de806511a108a615e82ff04f607f4172841c81533d3c04786e9015231c46358c8918ea2924808416d919601944b8896f055a1b4400282e503f9020e011814500e2076c00484190826101c1ed808303f20af478b815d000a0bb4172816d0442232c4b886d103f9088614182ff0e5e3d0c02f80d7016a493450189110da22a8a0b6c887111622ac4488885064e401c248889482bb01c409ec40705520ac443c40838012077c78d81b1000a077c0ea81b5027e0514038841900120f6c203841303b6020c443888b11560ca41938ec91d66017c0608895205618ac24880b51122036488e86f0810706c415480048047008c00281e700120514038808308320f6c0ed80710832101c20982a9111622ac193805f0502225485c8878804700240a280710106106406681db004615cc2bd91030451008e0f281dd001205140388083083204f406681db2206057411485570045057620c813d109e08043d080f70666084a041c84f03ba031c2ae81e503ce04f4066814503b600240ae808302da08840029103026105b60ee81e503ce04f4025816d0952081c01180048107213c063855d027a00241e283bd0b92440c2548207000a1aac14e80b101060044077886c810703dc041423da49a00120aec1e7001207740f2815d019a213c0ee80c70aba04f402580748443157419f843d0d5642a407b916e82bb12a410384ad000903360a2807103b6002401a8039019a079c0f281dd095208840ae8207035f06bc002415d80721064209840706560cbc1ed84d502ba2592110c035001203340f381e50952077401c814500e24614133807d07de00141038419065602b2103c4930f11033610380cd00720514038800904ce088420c8413080e106c1b2832b07d62a72110c03901fe081c0a2822104360c2a110c0090072213c8a88cb8840f033401a814500e2076c004820704420cac20c82e28443213c00481db028a0334103803900e2099c110841908260d9419784d507d60572110c03503021e22103c039006a01c40328267035e049c316800519d60d941f5823c819b00d40a2807100120334675832a819b00240a28071006a0334675832e819b00e40ed884f001205140388207006a0884066423d855224ba110c1af024e019400280710c5a33ac069892f055a) (ReplayFast.packedGroup 6 0x197c07781b10bce0b940b584c90f3a07e4206843304a21a1204cc1f1040a0184015408f8052173c01380810a1a01fc03b804b085a049c4b184f7051a0754047840d048a12fc296857100ca07e42a382f90696018c04c887b11620a5456b409984ba28443f480fb043d023e014828d0b92173c28684f700ca0ffc46186370fd203ac07d84bc810301fc4db802680ff009c20f84ed0a2242ac07f8005016a0ac415480a510f1013e04e804f002a14d203bc02903b5012e014800900960764191404b804e012c288850d083e13dc014800903b234a4768839500ee01fc8ef83fe80ff04ec0a58535108d01de42585590ffe00dc09d85350d02477c3ed832509e619148e28f910131012e014800900ed009e0148009004e012c03bc1d92509012e01480b3003e020401382d5006e0c2c09280fb001e046c45f84ed009609ac004819523be01ac8588f90809700a4004804b03b23b42025c029001210ac03883a10096063c0ec84d30bc60e5402980a703da0142029c34906d2156402940518c0e150c6d98e071d76316a025c42b0299009e040804b05aa007c05984ed018e009c185812501f6003c08d88bf00a2055410e4051818e0eec215802900120e841b582cf0062014426484551aa2306c69b8d6100ee15141904051877600a43f4882108f211040c886290d6a1f9a013c0290102031c2e485cf05aa007c0598ec300a209ac018802680a302cc215804b025601445b88c5f013e2ff2028c1ef03d6242c668404b811e0c2c0a280290012023c18592850b92173c76182d5003e02cc1be842b01f201fc1358823008e012c02881f90aea432c7fa407f81f200a4004808f06164a142dc83f500fe02cc21580710c221e6437c84ed2156001416a80b5074204640918aab0ec5046607c80290012023c18592850b92173c095801f016610ac1d086290a6a242c89981ef1202054c66f8763100a19a411b8ce481f303e4047c14305aa023c08c80c682ab0bdc314408f811e0b5203fc07f01030b54059837d028a0c2c0ef8080828b00a400481d5250901fe2ed814305aa02cc1be842b09da031c03f811906163b0c0958da10996131407c890b07be1b540a2863b159202720a2c4ed0256242c1ef8215059a0b2a091cded0522369a07cc2d500fe03e208cc02900fe076c3e0800f117e0bdc1788629040a088c5b6828b1b7101fe03f9286816700a4059811783b6228a059c117023202cc0a2811909da045c855800500521f04004835307260f3c2e7812303b207541ef81db03ce1c6c1a5852d048a0612091d0ab01f104660a284ed005200241a98393079e18a408b812b02321804485411989da045c85587c101f30fd415e80f8822f13b40148009028a0d4c1c983cf061603a4815800f023a045c31486b10d6a46fa08bc30b005203a4815800f023a02d42768009028a0d4c1c983cf0b7201c41fa81d903aa087408b857f0c2a1e6437c874300c20d7c77341178742029c08c85810b061d3c623835916b101fe18582eb001d00a609181450052406403884ed00fe107c093811721561444030818c822f001415582b30ea21dbc43c407f828a00a403f81df03c6045a091c145005201fc0ef81e312c6045e43484ed041603bc4c181070da61a241b0407f80fe21a2052c963024e09e43a8407f89da00a40778107006e1adc0aa84ed01de041c29285651da22c7c4aa8928805300a403f83c3014a019409181172155048e052807f00ca13dc0148635028a1c442a387e9024603fc08bc1171a65048e07d83f8814b00a403f8635078634cc314890f014a03a417b80bf020d0296014830b180101fe063802982b6001401481df03c6051403f806512160294095407f89da056c32d8123005207740ef813f028a082c3698511024e05741e787131d8603fc3ee807f00720e34143826c82bb19543ee853c82b700a40ef81e3028a13b44c186d30a2242aa091c0290786077c0f188692156260c08b402990d2048c0dc815b09da07740f0820b028a0e841e083bb0f961c9c01487cb0416072c10e8b15033a0a641dc402980522bc460d819d053208220adcb1303962bba08ccda7102a2eb208bc5110c51044e0c2834a81f3001404882b105521f3c42e40f5908a30a2076c84f11d1033625c84c7079102b624f837e814719ec33b89e280ab060402a40998a6a163419289750c7e1b2c3374091851a49d4158875080bb045402e407588820de441d402389da1724660401b9d4e4a42008c00523c20c0c58f400d8012213c0ed8145019a008c00881eb03c2000427b80450122127c19485851e36458406385c900ea11ac0368485090611dc100809d00360e2c07c800d0a7618f4002826f0fba05746dd82951b3d01d60ed8145019a00440f08001008a024442780c709ca123424f84f700e9025655b8859123d01d61b28329064e19941bc801f0a76110404c8489238a01d2048c071083200244518f40808b00440f080cd109e0114199833a808b000427b801103c207ac066814503b60024427849f008a139c78d851322c2024403682ef087a026404e8095018d026633286d6812b03b4674409188ee080404e80ed018e3a8c4e591ec808b0044004834507d6000404c8095019a076c035855f04ce007c1d14001828a01c40008419008a0ca40c54045828a000400880cd008a02b4285833f012a))))) (q (q (q (ReplayFast.packedGroup 6 0x62c0a540b383560b52051c6b50101020e0f7800c80e3009c204401d862a028c13480710416020c0338069032a009c00e8c2901ea077c0f1855d14c603bc07b81b902be02cc16e80b1035d03be01380a3062a082c0418195003a03d42ae8c291efe081200ec02700e2082c0418195062a00141ad8473014609640338069033a03bc00e860b02ae186c251828c81df009c038820b0106065418a800506b6028c122826900ce01a40ce81df056615745318417019a0c0407784e505e2120c22b80f309ee0a12079c2a502ba38a2077c0710416020c18a80a304d2019c18588228147082c0418195062a0014013846e81070c540388027000a105419480a305660784041811f074e2fe2051c08300e2009c002841506520c5418480c7037a007430581568107009c0388005253a1052038c31504160014013841900e2065474080a303c2078c0eb808281470c541058071032a10640028027253a0e1a038c315083200140138945062a10640138c290416009c0388957033a0c7418a8419062a009c1e582cb189e072c1448d3e80e30c5420c8309004e01c408f85ad04a501c61848315004e353c0e68dff059608dc700404d809a1042002c005027a01c40138197018e0bcc1e5407180e2001401380a3030203cc00280270046154c0cf811d001a15b4077822102d904762768005004e0f2481d830b023a0a2a0cbc005004e213c3ff8f0c8303001409ec19f041503ce0028677000a03cc2a981ed00e903ce35c807109f613b401389ad099a13440fc800d079101d633b85bb08a5013e141805f0055001618a802701e604640cb8023000a06840278075068e03341e58f0d0aa602a6018801500d501d60d088a2809f228c1bb4005804e065c011831501e60464108867506de01d400281ef023a10040068f7f009d001618a81b109da00140e2813d036202a400280270f1208f40c0834a847b009c0ee81e50261084618a81b1000a009c20c823f0f11071601384731f16154c0e241b1832e076a08ec0e90f82047481541a3804e33aa0cbc43b000903ce18a8005032e06c420d80f30152084418a81970362106c203841903ce08f40d181db004e0f8c4b6423d804e0684023834700d600c47864211862a06c420c84070836065c002802708e6171a0d8c0a90361065e0138a30823313dc27d8080800b001418a40a9804e065c10580ec800b00140548419004e04640b6c1ef08e5046608c8211000a0a8c2b68027004603ba002c211023202a420c8407036e08f404c80270802153c0068a630532032416d827920b2076c1858519000a22544438891110a1f144174005836e0c2c15e854f074200140b642118a2a0466054841912ea082a054c0a90626009c10581970232084408f43138416065c184c027185106c601381b11bb634fc11b83038cd237620d8c02704560a243348d5a831b01dc00740a986060c2418184ed013207640d8818d03aa02940c780c903d60794013827920b220640f680b1017a00c43c48055015106362a985c90a6a075405283bd08da0c4c2968639031a11fc34043138a7615b40064309804e298c0a1801f06ae003208ec11d001d0c0e01383cb109e0be628a80c685e7078c00642f1893e0e02176c20107110a363028ff481eb181407a41c58c0a0712110c605081900161108004835b06b400240bf851a02fa175c6051db50ba63028bde85cf23f400242e58c0a10d2171c81300090b76302890a812f181404b41878c0a061a129c60504a50486302812085b724a400242d391ca0012168c91d000903ce14680f2859b181449f40878c0a021a165c6050f950afe26b80048567181442242af8c0a10ca152ce9f00090a8e1fe80048427084c00242a1873a001214fc6050f850a76632800485331e2c0024291963e0012142c28d0e6d09e62f3800484df3454002426d8c0a0a120dec605037909a630282dc84cb49bc00242638f3a001212fcfd500090976302828d11b50966302879684ab0a343164251a3fe0012122c6050e2108a65098004844f181445d42238c0a33a210fcec1000908761468b00843742ac002421596360012108c6050e4d08263028ea4840b0a3438242038cb200120fcc6050df907d694180048383181493f41b9884200120dbd287000906ce4d58004836347ac00241919e5a00120c7cf0b000906361e380048317478400241858c0a45a20c1c6051d3105f6302848e82ef0014302916e82eb18148af416f8c0a45720b5c6051cc901f603e800482bb443c00240f781ee00120add0a9000905561738004829b2b74002414b860600120a2c6990009050e34b8004823306e400240f98d2a0012077c6050c0501c6313807081930a8c00240b385420012052c2a5000902660778004811f084400240818c0a1b4a03fc2e5000901de175800480970a3417c402989f6378a00ac0150a6a3a9a013c02712c600a403b88a28053009c216896307ea012c03f8029010201841d08b9516b207040f08bac8103022c038858307ae1bbc3cd861503c2080a014c07f00ee012c013842d12c600a40048081064634a40638395036207740ef80050696026403181850caa023c12285250aaa45e4113408f8a4214b406491790ce2089a040c0270102143400f807f00ee107c4b1842d09ee13b401483bb0b9e1724047800501de0f1c03284f70132) (ReplayFast.packedGroup 6 0x1e8a034c34505c901362ed80ec8043034401080d5009a0aa416a80f900d20ad414c40d581a209cc01040d182c20344093806881a3019401086d1009901fe2bf82b88043008403f8161092a011428387751e860bac172834504fe0ad415488e300120af406881ad02bd034608a80d508be01640b1818a80ff0344154807e8147028c18a411982320c52028c05106290c669078314851b0a3418a4095812a0c52119c3f7062900160028232858f0b1c18a431386820c52175c00505d60c52174c315000a0ba2094c00502510b9618a800505c90c2626e83148603001419b42dd85ba0c52178c39f0629061e0c3831485df00141774121862a001409042df88060c52166c005059a0c5216ac7d70629021e18a8005010d0b2e002866a858b188418a4275800a09d2157c2af06290ae63e68314853f0c54002829e8567001421c426d862a00141364017802e0c52156c3dd06290a9637d831485431af418a428596320c5213dcfe5062909be257831484d33d9c18a425d937e0c5212cc315000a0972129c4a50629094628183148493233418a42459d720c5211fc005118e0c52113c315000a089a039c0730629088e18a8005044508f644d831484631d9418a417182e20c52104c315000a0822110c7eb062908462188314841b177418a4207931a0c52102c005130104460888314838300140e083148407492c18a42018f5e0c520c2c315000a06120fcd1a50629060e18a8005030505f60be831482ef00140bb831482eb0c54002817482df00140b7831483af001422c416b82d60c520e6cf950629072e7cb8314838b0c5400290e2837f001476b41bd9c4a0c520dcc0051cbd06de71783148363178418a41ab8b7e0c520d1c5bd0629065e00282310629065600288ae831700144b44181800a22b20b6c005115505860028aae82bf001426a415d800a22920abc0051141054e002889682970014430414787f60c5209ec40b0629047e3068314823b103c18a40f788260c5207ac41b062903be307831481db184418a40d9800a2122040c0810629034e30a831480ff0014032807f009a09fc06982511229034e00280450592205c4b482870fbd03460028a0880d3001448a4021800a01a40228a09122a1aec5578021113e25a2034c005008a010c085830b00ca2acc504881712d20a1c034409780b201840a3406985920aa413f807f1b91011618a800507ea104c203841908360114034809705722abc5508ab30686127c1a2812d122a205c4b4897501dd025e00283150826025c0224069862a0014209804500d2025e15d884880d30c5400280450836104c15c8065155d011618a8005008a025c0348065008901a6068843f0615011618a80050836104c0228aaf062a0014209841b02c1011618a8005012e007c20c840708260fd40968045115622bc45288490182076c456805f00d203d447d911d021e117437885db01b2091c05a826680d3001418a84131092101c455841907ea228446c8a3d168e1fc4045820d07b607b41314045862a001427383f50832127c04b812d09ee007c203841301da2a8c5598917068a0ab4060809901ee25d4069838100b201a406d8a0b04f60b144a082fb092202d402284d50bfe1f4207bc315000a104c0768097025a245c27383f50832127c2898ab3055a101c55184f7003e25ac141805f01ea282c162833505f6124405a84d511ce177c888832f009e198410740f5835e001418a8655013210641a2849f09ce13dc1fa80f5015a034c2ab80391cbe06fc1bc837504060a841c640f58062083a06dc0050caa0a1c06d8f9c81db0c540028097025a104c07a82b71229036e72f80ed12b6036a07ac315000a104c40b80f5056e25a207ac315000a0fd420c849f080e104c4ba80f501ee195414386831cbe0bc41a282b7154103de00286d1056e282207ac2a9035d03be03680590935025e18a800508320fd41a18097062a10641fa834303ee153c04040ed800a26e2066c8a30f1102fe0308414816711dc5708b35080a2d0a054c4891d5e110c05e888c80e3003c8c2404d800a2aca013cf6104dd008e03f8262803b228c03582010701001600e802701da001400e802703c600340ea83ca800b013418a801d000a009c06385cf01661064038849f00461054235800d01ee020c14684a902a603d2011c04d062a106424f801d03b6009c01184f7015200d4193806b002a3e4444640a9804e0074026802309ee02a2059c01d03b6031c2e78027009a008c27b80b31146127c05f80a9819a02a478640bf809a228c24f8027003a008c27b80f7006a01ac00a84c911ee01f2059c01d018e173c0268005004e02cc20a849f01ee020c235813101de01f2059c1a3062901360268027016613b418580bf207606dc1e480f703de129c0f182de81ef00740f6800c81670c5405980a3017f0074006804d004e0c2c276903b079102ce18a80810ca20464026801d004e02cc18584ed05aa153c81d8ec310e60f2426581ef017e12a40ea8153040e03d612d84b2817f00e400e81db01e502ce00e8027001a298c360404d803a013400687c1024e07b4059404d809a007401383cb14c60edc14c812701020bdc05f8f0c809b1f0409380b305aa03d401881ed003a0014013800103b6228c026806a81eb00740028027062a07b4000839e81e7228c124884081df)) (q (ReplayFast.packedGroup 6 0x1d44270823f0fa6047424a90b50ee63b7c34f80210c821f4c040875109c207dc04b80091a1220643bf831f088e02a402c82cf0fe62f72016c0210d4203040168023068a02040fb83f5022a02a402c82cf0176030c3458d1d017a002c350808101121a140458655147a147a05ec02109c2030c24a90b50a021dcc1388edf1e32027205dc021010221743b484d90a02195478840a9804202045c2805f03ee0fd404b80d10afe25d441488b70186125415c402d805a023a04bc2b3044e3472047c021027a0bac021402d8182139c01680b51dce1bc488e821a805b0184273849702063c0404c402388460d0a010c02301b20084011c2b70045009607c84370545008e0168023024e0572011c097032a1a2c01680a9004a176c0d8816d0046055c7d087a90de2022c0e888ea804700b404b8195017a176401281b102da176c05480c109ce052c15d82790046016c266808f1da611340af80bb031d02f604b8195004a06c40b685db005a02a425084e709ee052c380830f1e861ef40e88ef308460d140ab82472252195415d84c7099e0034244837f071a00c40834025804a1eec73b80bc804b025c0ca802d021e026405480c1008a139c27b8fbf0c960aec28a80031da600940af91a7031e0a7c2e140bd812e065401680a90f6a1edc3dc8e551e861d5c0e8820102da108c04b8195005a043c04c80a9008a139c27b814b0006375c16585ff053e0c6c67b869d1bb102a615d828103b6060204bc065005b00b404b409d8d0619fc3288080804b1904321800302be10f424e88190bbe1a0c05d81bf0049025e0a980f5092a42b472b815301ea136c85687711df60ac415d8099013a055c04b815d0452065434589a704420af40b68515013603c410a40979dca025a04ec0030caa02640a582cb17360b8c32382d30615025e10f81948113032c77a819680e30acc71d4049853201dc038400b856e000e001800b005b020415d82b10a9d00660168818801700cc00181190cce002c00c812700ca0654345827102ba0304769804502be10f440c85df017602d4012828702ae1ea449582751e86108c04b80d6804b0604079805f057600246e24019801601940ca803304e2125c093815d0182074476986f10dee057c7d087411032055c18e828705420602005c025003200cc001811901ee030c33c867709ce144404e80a9026a002c0448048801700cc0018119018603dc288806f02de139c04e86670cf201244518287017a002c01881a4817b070c00d40a9840a01bc2ae830101d901be0378e14813b030c0198819013a177a00cc0f7018600cc001811900ca139c00c88190bbe00b40c3809d81f60a7c15d8e15109e01be11b8d54805b0aec00440198066000c08c8019056206ba00ec841003a001459d4019824e03dc03286670cf219dc27380191f2202740128511005a14e4024c0611b8900b607d8f91005a471405e80a908860abc7ba82bb00de1052016c03900621052012c4e70562086a001c2bb005a0094019800310de05bc02280491ab600240538dc705ea38a405885e9050e4aac08987a2809300cc01280490012047c0ed80ea809300cc0228048823f00cc0ed811389560bac45182f081d703ac1ff84710f4504365f582371729000e01680250066000a044c1991145000e42781d90326074c6a28e051b62011428e808901d6178c0f381ef02fe36240018e2081d709ac1ff40899146252a016c025006616e40d180c31a8a047c28e800901d6074c62e810d005a022434e8db4821b1a7470440eb806600942dc8d4501d60ffc2dc80c7033a1a740e781f3037903ae08a85b9023e1474175850d0485029e8588be505d6085a012c0a70186068c2dc8033033e03ac2ac87ff0e2a3ac40e981d7004a31740af808903f503ae05385b90346031c158851481bf03ec07e8208814f00cc05380df1c45029e01980a701bf06140b781c10aa616b42d4801f05620a6c148824d1c520864183800b03363ac2053c2370472359c3ff8cba80a3056c0a0824d1c5100f62118246806702cc01982b30ab607140cb800d021900ce33680b301be00cc16b925103c607b41ef4033816619b4338803301be007c3318673007a158c4239251244e08140a7852d03a60a6c1ef834b057a07ac18c8161014e0dec0288e07075e316a01ec66d059a0034063866d059a19c406f8663007a071c00f81af09ce054408380eb03b6077c0ee88670271037e338866d1e0e445c2758107013239d421d884f20ad00ce059801f0cc619cc019911709d600d41c140338cda02cc06f8703031603fc0ce85b70cc619c43368673218a082c42081f10066002c1459185018e22a413c81df03ba078c43382c7051e095469e8dc302f235ba06fc5b7162608d457e40b38ce219b433981b90226037c221843d255602ca089d0c51615037e339866d0cc606b416681db0cda19cc33181ad059a06d43238f9101be19cc3368663035a19c416681b50ab6044a0e3c0d105e106d60ed81b5032e19cc3368663035a19c41d58113838e044c17341b58372198c338866d0ce61c0c22781db036a02ec42082f101a226dc07d817d0b85034617580d0835b211c8ef418b8ab6065a0bec22302de495a001c5450ace000c2c3416389ee3a9c0358031035d05866fd81eb0bc503b62ae817d038a091a06ac43f010103461728009068a) (ReplayFast.packedGroup 6 0x24f2047c021001a080c42e406f804200540068003061603a407b877907d2022c03788b71106017c1248f9880df09ec16f888a80db01b40048388802b01bc08a8975002a00840068003061603dc350808110ba3a4c26c88b3196e01da00ac021001a000c185800f003e25d408a806f002a03a407b86a10102217474980a909b222cc65b825f02d20cb4496871705c200cc3ed406f80420034001830b01d203dc35080c309c21a2c0058081022a25d404e86850c82121c325869f0f4a1eb477d825d1e461a944cc82bd1352220a00ac0590029009e35286a70c96176c65040158042003442e84d90d42020407b811512ea3a4c46a893a801b000c013800d002a144445181db00420acc02ec22723410056010805d04a2005202ec2b3002b009c08b800d802a0acc0ed80150b721284013800309ce13dc006842306e6024402e868b012e023a02ec021004e016400180f7025a1d4443c81b1254d00360108015094203dc27386a10a260034037836f0cca07040e285ab048e029c02e887903622cf2053c02100061a8400a800d00de0dbc0e281c10b56091c2bf84f709ce128404885b90d160b14047c189112900360c282b301da0a34006406f8042128400a808f00de009c001812d070204d42418163014e009c02c8984811f11dc002838080df000c0968751002a128401384e709ee1a8405e84830c960e0447d809902ed005601084a1004e000c07b812d0d4201bc2888015011e02ec59d801903b620a405e86530caa199c87a82d88177023c00a8003004e01bc350822703b60084113812d0ea2144425080f709ee20a405d80bd09061954333838111660984006827d03da372205ec4e709ee21040b18ecf006a04d412c40bb8042016407b847b08f22cdc116837b254e21e2047c021002a000c0378511004e25d4332846710a20176001812d0ea212840138059130a058a00ac021000601bc28880f70186005433b86691baa00ae1178e14802b008400180f700de14440618b3b16721284013802b017600542ed8019001a076c6ff8381011e120c0b1401984a2008200ac021017600ac060800301ee01bc28880c316761284013805909ce13dc350810f1c2602640b582af0b621484298805d002a0c7401a806b0032002c1c88dd501b6234a05dc0210056030400180f7018601bc28884a1004e01641a28135063a02ec2ed80bd0033008434584e101860ec400c874b0e9a1a8c7a187ab0c96117406e8cc30d3d02ee010834501ee030c59c84e107d60f6c1c784cd011607ac062829103f21452015c02109c2000c0378511094200ac1a281350176176c1f583db071e022c0fc800c81770084250800300de14440158135063a0d1407b80c3017602f61c783ed011609bc005884f1f3e375205dc0210d16138406184a1004e016407b83b100321d2c3518f4308d2117477b402b8042000c09680c30d16221c11e802a80df0084001812d1462108c0378751014f080c443406f8042009c51882cf084601bc43c826904a600b2037c021004e28c416783730846030c5a28e0500de023e01084e104d2447406283a5017501be0108071005b0264273810705ce076c25540278042000c016806101ee361401084a1000600b403084e709ee144c570808f00122f5c037831f01862fa404880a70412009c04c40a780163bd2048d11701f6088a047c2b3044e2fa2037c02115c22f5c18f8857222e029c32380df1f6500b6010806f0006144404880710012030c211849f011e03dc27384f7005a02a42bf897506de222c02f80d315c22fa43c88209223a0262054c3890bd200cc7fb4091804201bc21180030a22127c04780c101ee04b43508879072206c408882a5141e1d6c13087570de212d43dc86a308ba49e441489751d2501be01080f700de024447989751a4620a2048c021011e03dc43c82530f12017c2d2406f8042139c184849f011e03dc06184e10d1602a4037878900be222c4ba800b082a01b424284830d0619040dc869f03fe1e94442911d032101be010849f01ee0d14479837f12ea19a4076871500dd023e010800301ee04b43a8823f0d16128404780910152221c1a288f306fe25d4076883900be2f6a054c02109c206c418983e1058902462888423005a221a047c021025a08fc3a880f709ce13dc0308091013206243c4877f0a220a7c5f44027800604b43bf80c10bb21c041038f43112a252421140238ca616340b2401980421ed43dc87490f2a0ec4077831d01c5000e00c81270005006600c8003056201dc00780fe803300843508081000603dc42e8495216a00643b881f711663bec01382e480333ee4001c0030032008c273849f011e025c05488868177008434584e1018603dc3a387a5076a1a7c18e864117ca1f12054c0210d16138406180f709ce03fc10d80b511f64474325845d0de21e443d28f530d3e09c4156409784060082047c75110f209a410d402380060b94011402d80421a2c27080c3022a0e44162825d0afe1d1c3d283b10d3e0c7432085e90711008e350808103ed0066001808f05d23f22001c6a109f200b43a8868b012e008c2508fc9136e000c054877f087a042400d8661003102a63a8868b047e0622001c6a10ea21a2c04b802300c2128411f8003005706243bf40038f921d4427c843d000600ac0d38277069a033c3c340978042))) (q (q (ReplayFast.packedGroup 6 0x1601080f7008613e4007801d000a157406f800f003a1574133802b038a0fba015c0150106003a00ec0c7002a0bcc007c02101ee0054007801d03aa076c015878904b600bc0f681e507b6216c0a4806300f100be0108001001a03dc3c4810b026212a404c854f01ca0b2417e81b3038207244be8311049e28da015c021000203dc00a81db003a075401181ed03d200ac1608291099a46141868128805700842d380f718fe35246f48d77011a00bc48381c11bdd008e45183da803b005c00a82f8802f0aa4000401585660062007c001004203dc0f5808b09ea003c16080e7151637a459291970dfe0eb41d283af096e37c414b81d51b3d003e010800101ee010c085800f05fa00546ad8d3f1a9e005c5c6830b0cee23cc1ac8d52802f49640d7830a802b000401080f7001e0bf40458237046a005402c80ab0dd63d0c06b40158002008407b82c903d600540f38017033e0c0c6ed40178042003407b854f04c601544be4015804203dc3c48415062200cc700835912b1003e0f58d49045608dc11a8dc91bea32d492c867102cd003615b800080170a6404d84cd02aa145403b84e9026606ea001c02101ee0282000c0210076030c015802303b603dc006800300160b940008617116e220c27d865100be009c2308121022a1f4c17b800f06da0dbc03a84c300d209f428f400f804200ac000803b001a002c44184610fa6000c30b82f7001e0b9401181db116e017c01381150242194427d80c301ee007401a9185082e22a416e81ef22910006010802b00160b94006803b0d1a1384061802303b603dc0db849500a21dcc00b82b91dbe176c2bf869f0002190400a81210462228c0458115082e45241c082f7010217a200ac059017d002e010803b018600ac01181db01ee002c02c805f00c222dc08a8345092a01fc036400b804200ac07b80030016185c21f830b00860134300812b207622a48ea82dc80170084006803b0d1a1384061802b01ee06dc24a82310ee6005c15c808b1dbe176c2bf869f12fe190400a8081001619fa00ac0210056008c07b8651087e0c2c021812b01fe034400a91b720e500ee010802b0046076c07b800310ba20a43f084d904f63fbc04588b30ef20144185848a80570194001800d05621f82011c43b001b0034015854f001a00ac04c80230006403430b402b800600ac03282bb0fc100ae15d885c8047003404c80030046012401d86170fc213dc27384a1001600ac0be866914620024010866901ee000c3f080c3001633dc140882512ea06840308fb28057008407b80030fc2030c27384f707aa1444015829f0aa622041048643167d00ae0158cf6807700840068065029a00ec153885d0cd219dc09b85b301860afc0e085591ac901260108023001a026402484fb00ca217428f82410186002c275849d044609dc6f286691aca213c79240498042003404c80030091008e010800d0132000c011854f0093185c3f088d7116a13dc27384a100163c2406180f71102088c67b40238caa0b44010800d0132000c30b87e109ee139c250800b01861a0c07b817d19ee0a040ed8824801b008c159854f0042008c2dc84ff023a000c024800d00ae445c44090330eee1e5402e806f0afe034a037c52300061f840409117022a002c553405d89fe02040c58087060d015e010800d00460acc2dc84ff023a0264001831d0012015c44090330ee603b43a483851121015e15980090aba0014275808116820822006c0210092008c159811d09fe026402b800911ba003202bc0210092000c88b8881193608e42a840498042063427f811d0092014617280a08093063427f830b0042008c001818d0e7a13fc04c804905660d1428a8e2d0ee239e410d812b03ea05bc0408279057a014445a916b01160222024c02109fe000c71687731caa02d422580571101008e010802300ba008427f802300920b941e98e2d0eee1e54001821f0a2a1f840618db1039a0a142b381a90e421792024c021023a02640018e170396089c02487e08047008427f80990102008c1288048804713fc0408651004501a627d8dd51646060c244855d0aa6105a026c2eb00d1012607c85150aee0322011c26505c9005617588e105c9003642783010aae157406381e3010208ca001c00d00060c2c011801500c2008417580f70f12227c45140238042003400a82eb00c2125c0018125061603dc024868f00de013403884d9216a3bf43ba8f691e9a026c01185db12fe0fc41f7847109060ecc25d801b1d9e21f2011c021001a000c1858015092e0124347806f009a01c426c8efd013603dc85a87751ed21dc477d882700c20bac01381fd01d2049435386a3057a119400790a51e26008c3e8887c80e30244024406f804200340d883d900e6147a026c021001a220c44284d91df9012601086a1001a03dc00a82eb009a000c024830a809b0acc11380811c2d009e01080f702e6033200ac021001a000c18580f70d420054037808f09b2009c0fe8cb700ee0204414807102e201f4274888b0286026c14e40278042003407b808f092a42d43bb87950ee23bec0378003024a0c2c350882b00be09ec39a808b022a0124347825d0a960d14013800f04ce09b402683f2804f0af408d8026811f0084037800d00060c2c350808f1106026c040885d00e2024403b807d09d2050c14e4091801a) (ReplayFast.packedGroup 5 0x3404a4001809e0002010cfa3004101de40b800080eb00344034073825e0082038cdd1004101be3fa802080db0404000406b85f60002034cfb30041019e678800080c720fc010405d8422000202dc20d0001015e76e800080ab16240104051a2560082026c31f004101261d28020808f0a0c000404385fa0002020c2c1000100fe0a38020807b04f4010403b801a2aea01cc00d158500de0068aca806b00344bb4031801a25ca017c00d12f900a615a8000804b0b0c0004023801a247a00ec00d119d006e006891a802b00344774013801a2492007c0211bf6310c1d78dec800f008400980050846003c0408011000e07640ed830b181603fc68b8cd1010a0344018806b220600fc4838cd880270014211800f0102004c1858d1c8027008400a801100120ebc1858d088023008415981ab2341003e000800f05560092007c00508460c2c4788005000e108c06884f9068a0c2c07f80310ca20454014884120e60a1c7ce800f027604fc29b818b018d003e0038651000a108c0688345061603fc0188115005202bc0494007800e25d4105800b802e002a003c0050846003c010800507ea108c1678371002615fc0088d09170a0ebc04f8d1d030a154c0034011800a108c1854007804200040068011075e034c3c887991cf23c8c7168921151647a40034011990607840f581230021004e0028423002600561858c0a80270014211800f868a0204332837906de007c18b86010d8207ac0204007942a02641094005801e004c001800504ce00f40f780b6800b004c001801509ce243424f834509f2006c003800511e602b417781b9109e10f400380cf0cee092a002c00d0002001c00184e70026243424f8345000a13e40338047041e008c23c86b3019e233c49282610201006e0108013068a03dc021830b003600c401c80ac80370084006801301ee010c185849f01fa243400280150fb20d1400d80ad11e60bbc0dc80ed109e0e8c063867700f60a242ca8c4e803700540ed806a80270084000800d003e03dc00284f9001e010c030870b04fe0c2c3c4891f09ce10f424c8e5b1d9e0d74948801b0e5e004c1a6804705fe357c06786b304c1003e00b8015001500160108001000a003c07b8043003a0944427884b006e074c3fa802f00560b04148826300b6076c26680b1061a3f4a017c03701f604ec0f5802f099a00d405280b104ad00d60108037027603dc27c81ed07b60fc46af8471090602c400d8e81052a0d3a00ec0210002003c00280f7002a213c0e98267003a0b0401581eb005f07b41f7402b804237a46f883af187d00760108267230a06bc14881eb107e028c1f7400f82ea)) (q (ReplayFast.packedGroup 4 0x9142a7803880030034008804500be1e2428880010066003c086400d8022005c01481db09ce001c1a180090032017c03380470436041407f8b4916f22b4c01980e1016a01245f2806b01ae003414980510de500660088007044a007402d8065005d005e0938010801f00a44278011002e003c33b813b093e10541768511201a20d4182400f802e212c014884f0022127c27384f70a26003c03280a90ffe0d245088874801f0044014884f002e00cc5f281db0052074c0ba8011024e00a44278069001e0f7c03a9061008206ba00bc1750052213c00b8019002e00ec0088029109e00b40d791110056494411d402d8022127c27380170a2600ec42581750052074c0ed884f027613dc8ef8be520c200ac16d8145005a3ba4029402b8022049c1ea804a802f00ec008802902ea074c0ed884f0276139c02180170a22403407f88350436368401f880d043a0e340f28fec802f01143c4806f00e600ac0f681e503d6005a021c2bd007e14440218072807f03fc0fa821d02b100ee0328010803301c4021800e802f052442d817b00f1004600880810052005c2a74011800e0b9400880290032356c11b91510456386c65c80b31bb500660ba884f00c5004607a803f0075002e159812705ca0062003c005000e108c00580d50021002e0058006801b) (q (ReplayFast.packedGroup 3 0x444407d8223000200f445187890a2201a2003c00100c2000c27384f71b422b9c1748009003e001c002843d0932444485883a3017200cc1a680cf1d9a076c49340078002045c02a4005800a000c0118065006e01dc0ed8030800b049c001c001000e0bac00280030016045c7a6400780020bac00280030016018401381db006900060088127002201940068013001a0044003801b00ba0054000849f005219540ed801d00da0af4012807d0992058a006c029000e00ec006803900ee076c00c400d8182000402c805b048a00343748f310042116c77b40018052076c00b80010031003601480070de21bdc73c86ed00ae) (ReplayFast.packedGroup 1 0x148001007a01840018009022e1e22001c00700020184001803d0016076c45187890a222f5c02680048017001c000806103b6000c24c84e709ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31319 : (runProg 6 (evenMask 217) (s31319,get4 s31319 0) p31319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h64 h70 h76 h78 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4329,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5679,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u8 Z2056 8),(R (R Z6919 u16 16) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2833 87),Z7821,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4596,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5781 u126 126),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2237 107),(R Z7151 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z5270,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u88 Z1656 88),(R Z6253 u16 16),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R Z2456 u64 64),(R Z7373 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3463⟩,⟨⟨Z1003,Z5444,Z1003,Z1003⟩,⟨Z1883,(R Z6776 u16 16),Z1883,Z1883⟩,⟨Z2640,(R Z7556 u64 64),Z2640,Z2640⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1309 26),Z5710,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,(R Z6961 u70 70),Z2078,Z2078⟩,⟨(R u88 Z2875 88),(R Z7850 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u8 Z357 8),Z4658,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1515 u94 94),(R Z5821 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7191,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3211⟩,⟨⟨Z772,(R Z5305 u126 126),Z772,Z772⟩,⟨Z1754,(R Z6530 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3525⟩,⟨⟨(R u88 Z1034 88),(R Z5462 u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1943,Z6803,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7608,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4514,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1365,(R Z5736 u126 126),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7012 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4732 u126 126),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1575,Z5849,Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R Z7294 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5359,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z6672 u64 64),Z1784,Z1784⟩,⟨Z2522,Z7448,Z2522,Z2522⟩,Z3656⟩,⟨⟨Z1101,Z5480,Z1101,Z1101⟩,⟨Z1981,Z6844,Z1981,Z1981⟩,⟨Z2754,(R Z7722 u64 64),Z2754,Z2754⟩,Z4194⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4558,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1400,Z5761,Z1400,Z1400⟩,⟨(R u43 Z2216 43),(R Z7057 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 Z3079 124)⟩,⟨⟨Z618,Z5217,Z618,Z618⟩,⟨(R u87 Z1607 87),(R Z6026 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2337 45),(R Z7326 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3339⟩,⟨⟨(R Z962 u23 23),(R Z5388 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,Z6735,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z7482 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z5505,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2022,(R Z6873 u64 64),Z2022,Z2022⟩,⟨Z2795,Z7763,Z2795,Z2795⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4336,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1245 88),(R Z5685 u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2060,(R (R Z6928 u16 16) u70 70),Z2060,Z2060⟩,⟨Z2843,(R Z7832 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z272 u14 14),(R Z4616 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u124 Z1457 124),(R Z5788 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2241 107),Z7160,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3105⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z5275 u126 126),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u88 Z1660 88),(R (R Z6290 u16 16) u64 64),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2475,(R (R Z7382 u16 16) u64 64),Z2475,Z2475⟩,Z3488⟩,⟨⟨(R Z1010 u24 24),Z5448,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1887,Z6782,Z1887,Z1887⟩,⟨(R u124 Z2659 124),(R Z7563 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4476,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1316 26),(R Z5715 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2086,(R Z6967 u70 70),Z2086,Z2086⟩,Z2880⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4672,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u30 (R u26 Z1520 26) 30),(R Z5826 u126 126),(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u45 Z2301 45),(R Z7226 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z776,Z5316,Z776,Z776⟩,⟨Z1769,Z6610,Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z7408,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R Z1064 u23 23),Z5466,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1956,Z6812,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z7618,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4526,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,Z5742,Z1383,Z1383⟩,⟨Z2176,(R Z7022 u70 70),Z2176,Z2176⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u107 Z554 107),Z5200,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,Z5859,Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z7301 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3298⟩,⟨⟨Z921,Z5366,Z921,Z921⟩,⟨(R u107 Z1819 107),(R (R Z6715 u16 16) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z7462,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3672⟩,⟨⟨Z1105,Z5488,Z1105,Z1105⟩,⟨(R Z1991 u70 70),Z6856,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2770,Z7742,Z2770,Z2770⟩,Z4214⟩⟩,⟨⟨⟨Z183,Z4566,Z183,Z183⟩,⟨Z1409,(R Z5766 u126 126),Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R (R Z7067 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5247,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1611,(R Z6074 u70 70),Z1611,Z1611⟩,⟨(R u109 Z2360 109),(R Z7343 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3392⟩,⟨⟨(R u87 Z979 87),(R Z5395 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1869,(R Z6747 u64 64),Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7488 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z5659,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2035,(R Z6880 u64 64),Z2035,Z2035⟩,⟨(R u87 Z2817 87),Z7797,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4348,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1292,Z5694,Z1292,Z1292⟩,⟨(R u8 Z2064 8),(R Z6938 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7836 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u87 Z340 87),Z4632,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1468 30),Z5806,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7171 u64 64),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z748 u16 16),Z5285,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1671 88),Z6326,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨Z2481,(R Z7386 u16 16),Z2481,Z2481⟩,Z3498⟩,⟨⟨(R u88 Z1021 88),Z5453,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u45 Z1892 45),Z6790,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2668 124),Z7590,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1321 26),Z5721,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2097 u72 72),(R Z6986 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u88 Z2885 88)⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u26 Z1526 26) 30),Z5834,(R u30 (R u26 Z1526 26) 30),(R u30 (R u26 Z1526 26) 30)⟩,⟨(R u45 Z2309 45),Z7255,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3241⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5320,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1773,Z6630,Z1773,Z1773⟩,⟨(R u113 Z2514 113),Z7418,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩,⟨⟨(R u87 Z1070 87),(R Z5471 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1964,Z6833,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z7629 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4538,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z5752 u126 126),Z1389,Z1389⟩,⟨Z2201,(R (R Z7026 u64 64) u70 70),Z2201,Z2201⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z559 u76 76),Z5207,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1591,(R Z5965 u16 16),Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z932,Z5372,Z932,Z932⟩,⟨Z1833,(R Z6721 u70 70),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z7473 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩,⟨⟨(R u30 Z1115 30),Z5494,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z1995 u70 70),Z6861,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2781 u126 126),(R Z7753 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4228⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4574,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1413,Z5770,Z1413,Z1413⟩,⟨(R u107 Z2228 107),Z7089,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 Z657 109),Z5257,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1615 87),(R (R Z6100 u64 64) u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7354 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3432⟩,⟨⟨Z986,Z5402,Z986,Z986⟩,⟨Z1875,(R Z6764 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z7525,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩,⟨⟨(R u87 Z1189 87),Z5664,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2047,(R Z6887 u70 70),Z2047,Z2047⟩,⟨Z2821,Z7804,Z2821,Z2821⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4356,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1304 u90 90),Z5704,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2068 8),(R Z6943 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,(R Z7841 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z345 87),Z4648,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1509,(R Z5816 u126 126),Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R Z7178 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z755,Z5293,Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6406,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2485,(R Z7392 u16 16),Z2485,Z2485⟩,Z3514⟩,⟨⟨Z1029,Z5457,Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z6796,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,Z7594,Z2673,Z2673⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z5730 u126 126),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R Z2101 u72 72),(R Z6997 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z492 78),Z4708,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u30 Z1534 30),Z5843,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2314 109),(R Z7282 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5325 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,Z6657,Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z7434,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩,⟨⟨(R u87 Z1083 87),Z5475,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1969,Z6840,Z1969,Z1969⟩,⟨Z2734,(R Z7696 u64 64),Z2734,Z2734⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4550,Z141,Z141⟩,⟨Z1394,Z5756,Z1394,Z1394⟩,⟨Z2206,(R (R Z7033 u64 64) u70 70),Z2206,Z2206⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5213,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1602,Z5990,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R (R Z7319 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3321⟩,⟨⟨(R Z957 u23 23),Z5377,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1853,(R (R Z6730 u64 64) u70 70),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7477,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3686⟩,⟨⟨(R u88 Z1134 88),Z5499,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2017,Z6869,Z2017,Z2017⟩,⟨(R Z2786 u126 126),Z7757,(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4586,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1418,Z5775,Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z7122,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u109 Z664 109),(R Z5266 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1621,Z6182,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7360 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3437⟩,⟨⟨Z993,(R Z5413 u126 126),Z993,Z993⟩,⟨Z1879,(R Z6772 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z7545 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩,⟨⟨(R u87 Z1200 87),Z5668,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,(R Z6897 u70 70),Z2051,Z2051⟩,⟨(R u87 Z2829 87),(R Z7811 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4330,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5680,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2057,(R (R Z6924 u16 16) u70 70),Z2057,Z2057⟩,⟨Z2834,(R Z7822 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z244 u70 70),Z4600,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u12 Z1430 12),Z5782,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2238 107),(R Z7157 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5271,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1657,(R Z6270 u16 16),Z1657,Z1657⟩,⟨(R Z2457 u16 16),(R Z7374 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3464⟩,⟨⟨Z1004,Z5445,Z1004,Z1004⟩,⟨Z1884,(R Z6777 u16 16),Z1884,Z1884⟩,⟨Z2647,Z7557,Z2647,Z2647⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u26 Z1312 26) 30),Z5711,(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨Z2080,(R Z6963 u70 70),Z2080,Z2080⟩,⟨(R u88 Z2876 88),(R Z7851 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u8 Z360 8),Z4660,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1516 u94 94),Z5822,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7192,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3232 u64 64)⟩,⟨⟨Z773,(R Z5308 u126 126),Z773,Z773⟩,⟨Z1755,Z6546,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z7401,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨Z1039,Z5463,Z1039,Z1039⟩,⟨Z1949,(R Z6805 u64 64),Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z7611 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4516,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,Z5737,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7015 u64 64) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2965 26)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5193,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1576,(R Z5852 u126 126),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R Z7296 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z883,(R Z5361 u126 126),Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z6686 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z7449,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3658⟩,⟨⟨Z1102,Z5483,Z1102,Z1102⟩,⟨Z1983,Z6845,Z1983,Z1983⟩,⟨Z2755,(R Z7726 u64 64),Z2755,Z2755⟩,Z4196⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4560,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1401,Z5762,Z1401,Z1401⟩,⟨(R u43 Z2221 43),(R Z7060 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u45 Z631 45),Z5218,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,(R Z6027 u64 64),Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R Z7328 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩,⟨⟨(R u87 Z967 87),Z5389,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1864,Z6738,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z7483,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3713⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z5508 u126 126),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2028,Z6874,Z2028,Z2028⟩,⟨(R Z2810 u23 23),Z7764,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5686,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2061,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2061,Z2061⟩,⟨Z2846,Z7833,Z2846,Z2846⟩⟩,⟨⟨Z300,Z4620,Z300,Z300⟩,⟨(R (R Z1460 u76 76) u90 90),Z5798,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2242,(R Z7162 u64 64),Z2242,Z2242⟩,(R u45 Z3108 45)⟩,⟨⟨Z724,Z5276,Z724,Z724⟩,⟨(R u88 Z1668 88),(R (R Z6292 u16 16) u64 64),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨Z2476,(R Z7383 u16 16),Z2476,Z2476⟩,Z3491⟩,⟨⟨(R u88 Z1016 88),Z5449,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1888,Z6783,Z1888,Z1888⟩,⟨(R u124 Z2662 124),Z7583,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4480,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 (R u26 Z1318 26) 30),Z5716,(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨Z2087,(R Z6968 u70 70),Z2087,Z2087⟩,(R u88 Z2881 88)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4676,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u30 Z1521 30),Z5827,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2306 45),Z7238,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3237⟩,⟨⟨(R u78 Z806 78),Z5317,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1770,Z6614,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z7410 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨(R Z1065 u23 23),Z5467,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1959,Z6813,Z1959,Z1959⟩,⟨(R u113 Z2713 113),Z7619,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1385,(R Z5745 u126 126),Z1385,Z1385⟩,⟨Z2177,(R Z7023 u70 70),Z2177,Z2177⟩,Z2999⟩,⟨⟨(R u107 Z556 107),Z5201,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,(R Z5862 u126 126),Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R Z7302 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3299⟩,⟨⟨Z922,Z5367,Z922,Z922⟩,⟨(R u107 Z1827 107),(R Z6716 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z7464,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3674⟩,⟨⟨(R u30 Z1112 30),Z5489,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1992 u70 70),Z6857,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2772,(R Z7747 u64 64),Z2772,Z2772⟩,Z4216⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4568,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1410,Z5767,Z1410,Z1410⟩,⟨(R u43 Z2225 43),Z7076,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5248,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1612 87),(R Z6078 u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7345 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3394⟩,⟨⟨(R u87 Z980 87),Z5396,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1870,Z6754,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z7496,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3722⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z5661 u126 126),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2043,(R Z6883 u64 64),Z2043,Z2043⟩,⟨Z2818,Z7798,Z2818,Z2818⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1293,Z5698,Z1293,Z1293⟩,⟨(R u8 Z2065 8),(R Z6940 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7837,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z341,Z4636,Z341,Z341⟩,⟨(R u30 Z1470 30),(R Z5809 u126 126),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2247 43),(R Z7172 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z749 u16 16),Z5286,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1674 u94 94),(R Z6346 u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2482,(R (R Z7387 u16 16) u64 64),Z2482,Z2482⟩,Z3500⟩,⟨⟨(R u88 Z1026 88),Z5454,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1918 109),Z6791,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2669 124),Z7591,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4492,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1322 26),(R Z5723 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2098 u72 72),(R Z6990 u70 70),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u88 Z2886 88)⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1528 30),(R Z5837 u126 126),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2310 45),(R Z7256 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5321,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z6638,Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z7419,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R u87 Z1071 87),Z5472,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1965,Z6836,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z7631 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4540,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,Z5753,Z1390,Z1390⟩,⟨Z2202,(R Z7027 u70 70),Z2202,Z2202⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u12 Z573 12),Z5210,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1599,(R Z5967 u16 16),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z7314 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z933 u90 90),Z5373,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1837,(R Z6723 u70 70),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z7474,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩,⟨⟨(R u88 Z1122 88),Z5495,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1996,(R Z6862 u64 64),Z1996,Z1996⟩,⟨(R Z2782 u126 126),Z7754,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4232⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4576,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1414 26),(R Z5772 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2229 107),Z7097,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u109 Z659 109),Z5258,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1616 87),Z6118,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7355 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3433⟩,⟨⟨Z989,(R Z5406 u126 126),Z989,Z989⟩,⟨Z1876,(R Z6765 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z7526,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩,⟨⟨(R u87 Z1190 87),Z5665,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R Z6888 u70 70),Z2048,Z2048⟩,⟨(R u87 Z2822 87),Z7805,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4362 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1305 u90 90),(R Z5707 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2069 8),(R (R Z6945 u64 64) u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u88 Z2870 88),(R Z7842 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u87 Z346 87),Z4652,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1510,Z5817,Z1510,Z1510⟩,⟨(R u107 Z2270 107),(R Z7184 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z756,(R Z5296 u126 126),Z756,Z756⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6410,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7393 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3517⟩,⟨⟨Z1030,Z5458,Z1030,Z1030⟩,⟨(R u109 Z1931 109),Z6800,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2674 124),Z7595,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4506 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1327 26),Z5731,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6999 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z503 78),(R Z4716 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u30 (R u26 Z1537 26) 30),(R Z5845 u126 126),(R u30 (R u26 Z1537 26) 30),(R u30 (R u26 Z1537 26) 30)⟩,⟨(R u109 Z2315 109),(R Z7289 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5326,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z6658,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z7442,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩,⟨⟨Z1093,Z5476,Z1093,Z1093⟩,⟨Z1972,Z6841,Z1972,Z1972⟩,⟨Z2748,Z7706,Z2748,Z2748⟩,Z3885⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4552,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1395,Z5757,Z1395,Z1395⟩,⟨(R u43 Z2212 43),(R (R Z7035 u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5214,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1604,Z5992,Z1604,Z1604⟩,⟨(R u45 Z2332 45),(R Z7321 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3322⟩,⟨⟨(R Z958 u23 23),Z5378,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1856,(R Z6732 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z7478 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z5501 u126 126),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2018,Z6870,Z2018,Z2018⟩,⟨Z2787,(R Z7758 u64 64),Z2787,Z2787⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4588,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1419 12),(R Z5777 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2234 107),Z7131,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z698 78),Z5267,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1625,Z6190,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7361 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3439⟩,⟨⟨Z997,Z5414,Z997,Z997⟩,⟨Z1880,(R Z6773 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z7552,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨(R u88 (R u87 Z1228 87) 88),(R Z5670 u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2052,(R Z6898 u70 70),Z2052,Z2052⟩,⟨Z2830,(R Z7814 u64 64),Z2830,Z2830⟩,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4331,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5681,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u8 Z2058 8),(R (R Z6926 u16 16) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2840,(R Z7829 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z260 8),Z4604,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u124 Z1446 124),(R Z5784 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2239 107),Z7158,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z5272,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1658,(R Z6272 u16 16),Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7376 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3465⟩,⟨⟨Z1005,Z5446,Z1005,Z1005⟩,⟨Z1885,(R (R Z6778 u16 16) u64 64),Z1885,Z1885⟩,⟨Z2651,Z7558,Z2651,Z2651⟩,Z3810⟩⟩,⟨⟨⟨Z35,Z4472,Z35,Z35⟩,⟨(R u30 (R u26 Z1313 26) 30),Z5712,(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z2081,(R Z6965 u70 70),Z2081,Z2081⟩,⟨Z2878,(R Z7852 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z366 8),(R Z4666 u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1517 u94 94),Z5823,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),Z7200,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z774,(R Z5312 u126 126),Z774,Z774⟩,⟨Z1756,Z6605,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z7405,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨Z1042,Z5464,Z1042,Z1042⟩,⟨Z1950,Z6808,Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z7612,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4520,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1381,Z5739,Z1381,Z1381⟩,⟨Z2155,(R Z7016 u70 70),Z2155,Z2155⟩,(R u124 Z2975 124)⟩,⟨⟨(R u43 Z531 43),Z5197,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,(R Z5855 u126 126),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z7297 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u26 Z894 26),Z5363,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1815 107),(R Z6697 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z7451,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3660⟩,⟨⟨(R u30 Z1103 30),(R Z5486 u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1986,Z6846,Z1986,Z1986⟩,⟨Z2757,(R Z7729 u64 64),Z2757,Z2757⟩,Z4210⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4562,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1407,Z5763,Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R Z7064 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u45 Z633 45),(R Z5220 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1609 87),(R Z6042 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2357 109),(R Z7330 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R u87 Z969 87),Z5390,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1866,Z6740,Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z7484,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3715⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z5653,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2029,Z6875,Z2029,Z2029⟩,⟨(R Z2813 u23 23),(R Z7765 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z5689,Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R Z6933 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,Z7834,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z305 8),Z4624,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1466,(R Z5800 u126 126),Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z7166 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z746 u16 16),(R Z5283 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u88 Z1669 88),Z6298,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨Z2479,(R Z7384 u16 16),Z2479,Z2479⟩,Z3495⟩,⟨⟨Z1019,Z5450,Z1019,Z1019⟩,⟨Z1889,Z6787,Z1889,Z1889⟩,⟨(R u124 Z2663 124),Z7584,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 (R u26 Z1319 26) 30),Z5718,(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨Z2089,(R (R Z6970 u64 64) u70 70),Z2089,Z2089⟩,(R u88 Z2882 88)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4680,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u30 Z1523 30),Z5828,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2307 45),Z7246,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3238⟩,⟨⟨(R u78 Z807 78),Z5318,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1771,Z6618,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z7413,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨Z1067,Z5468,Z1067,Z1067⟩,⟨Z1961,(R Z6817 u64 64),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R Z7622 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4532,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1387,(R Z5748 u126 126),Z1387,Z1387⟩,⟨Z2178,(R Z7024 u70 70),Z2178,Z2178⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z557 107),Z5204,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1585,(R Z5864 u126 126),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z7303 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z930 u90 90),Z5369,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1828 107),(R Z6717 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z7467 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩,⟨⟨(R u30 Z1113 30),(R Z5492 u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1993 u70 70),Z6858,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2776,Z7748,Z2776,Z2776⟩,Z4220⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4570,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1411,Z5768,Z1411,Z1411⟩,⟨(R u107 Z2226 107),Z7078,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5254,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1613 87),(R Z6086 u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7351 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3395⟩,⟨⟨(R u87 Z981 87),Z5398,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1873,Z6758,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z7500 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z5662,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2044,(R (R Z6885 u16 16) u70 70),Z2044,Z2044⟩,⟨Z2819,(R Z7802 u64 64),Z2819,Z2819⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1301 u90 90),(R Z5700 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2066,(R Z6941 u70 70),Z2066,Z2066⟩,⟨(R (R Z2866 u24 24) u64 64),Z7838,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4642 u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1471 30),(R Z5812 u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7173 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z750,(R Z5290 u126 126),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6348 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R Z7388 u16 16),Z2483,Z2483⟩,Z3501⟩,⟨⟨(R u88 Z1027 88),Z5455,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1924 109),(R Z6792 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2671 124),Z7592,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 (R u26 Z1324 26) 30),Z5724,(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R Z2099 u72 72),(R Z6994 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2887⟩,⟨⟨Z459,(R Z4702 u126 126),Z459,Z459⟩,⟨(R u30 (R u26 Z1530 26) 30),Z5838,(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u45 Z2311 45),Z7266,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5322,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R Z6650 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z7420,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩,⟨⟨(R u87 Z1072 87),Z5473,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1966,Z6837,Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z7632 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4546 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,Z5754,Z1392,Z1392⟩,⟨Z2203,(R (R Z7030 u64 64) u70 70),Z2203,Z2203⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u12 Z579 12),Z5211,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1600 87),Z5978,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,(R Z7315 u16 16),Z2329,Z2329⟩,Z3318⟩,⟨⟨(R Z934 u90 90),Z5374,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1849,(R Z6725 u70 70),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7475,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3683⟩,⟨⟨(R u88 Z1125 88),(R Z5497 u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2006,Z6863,Z2006,Z2006⟩,⟨(R Z2784 u126 126),Z7755,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4582 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1415 26),Z5773,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2230 107),Z7101,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u109 Z660 109),Z5259,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1617,(R Z6166 u64 64),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7356 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3434⟩,⟨⟨Z991,Z5407,Z991,Z991⟩,⟨Z1877,(R Z6769 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2612 113),(R Z7530 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3760⟩,⟨⟨(R u87 Z1193 87),Z5666,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R Z6893 u70 70),Z2049,Z2049⟩,⟨(R u87 Z2823 87),Z7806,(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R Z4308 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4364 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1306,Z5708,Z1306,Z1306⟩,⟨Z2076,(R Z6953 u70 70),Z2076,Z2076⟩,⟨Z2872,(R Z7845 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z348 u72 72),Z4654,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1513 u94 94),Z5818,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7186 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u30 Z3176 30)⟩,⟨⟨Z758,Z5299,Z758,Z758⟩,⟨Z1731,Z6442,Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3519⟩,⟨⟨(R u88 Z1032 88),Z5459,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u109 Z1936 109),Z6801,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2677,(R Z7596 u64 64),Z2677,Z2677⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4508 u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1360,Z5732,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7000 u64 64) u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4720,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1572,Z5846,Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z7292 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,Z6662,Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R Z7443 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3641⟩,⟨⟨Z1095,Z5477,Z1095,Z1095⟩,⟨Z1975,Z6842,Z1975,Z1975⟩,⟨Z2749,Z7708,Z2749,Z2749⟩,Z3886⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4554,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1398,(R Z5759 u126 126),Z1398,Z1398⟩,⟨(R u43 Z2213 43),(R (R Z7036 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5215,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1605,Z6006,Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z7324 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3327⟩,⟨⟨(R Z959 u23 23),(R Z5380 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1859,Z6733,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z7479,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z5502,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2020,Z6871,Z2020,Z2020⟩,⟨Z2789,Z7759,Z2789,Z2789⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4592,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1421 12),Z5778,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2235 107),Z7133,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 Z710 78),Z5268,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u30 Z1626 30),(R Z6230 u64 64),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7371 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3460⟩,⟨⟨Z998,(R Z5417 u126 126),Z998,Z998⟩,⟨Z1881,(R Z6774 u16 16),Z1881,Z1881⟩,⟨Z2626,Z7553,Z2626,Z2626⟩,Z3764⟩,⟨⟨(R u88 (R u87 Z1229 87) 88),Z5671,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u8 Z2053 8),(R (R Z6917 u16 16) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2831 87),(R Z7816 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1240 88),Z5683,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u8 Z2059 8),(R (R Z6927 u16 16) u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2841,(R Z7831 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z263 8),Z4608,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u124 Z1448 124),Z5785,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2240 107),Z7159,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3104 124)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z5273,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u88 Z1659 88),(R Z6278 u16 16),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7377 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3467⟩,⟨⟨Z1009,Z5447,Z1009,Z1009⟩,⟨Z1886,Z6779,Z1886,Z1886⟩,⟨(R Z2652 u60 60),(R Z7560 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4474,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 (R u26 Z1314 26) 30),Z5713,(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨Z2083,(R Z6966 u70 70),Z2083,Z2083⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4668 u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1518,Z5824,Z1518,Z1518⟩,⟨(R u45 Z2300 45),(R Z7201 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z775,Z5315,Z775,Z775⟩,⟨Z1768,Z6606,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z7406,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578⟩,⟨⟨(R Z1063 u23 23),Z5465,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1955,Z6811,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z7617 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,(R Z5741 u126 126),Z1382,Z1382⟩,⟨Z2175,(R (R Z7021 u64 64) u70 70),Z2175,Z2175⟩,(R u124 Z2986 124)⟩,⟨⟨(R u107 Z551 107),Z5198,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R Z5858 u126 126),Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R Z7299 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z906,Z5364,Z906,Z906⟩,⟨(R u107 Z1818 107),(R Z6698 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z7452 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3671⟩,⟨⟨(R u30 Z1104 30),Z5487,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1990,(R Z6847 u64 64),Z1990,Z1990⟩,⟨Z2759,(R Z7732 u64 64),Z2759,Z2759⟩,Z4212⟩⟩,⟨⟨⟨Z177,Z4564,Z177,Z177⟩,⟨Z1408,Z5764,Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R Z7065 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u45 Z634 45),Z5221,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1610,(R Z6050 u70 70),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7331 u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3378⟩,⟨⟨Z970,Z5391,Z970,Z970⟩,⟨Z1867,Z6742,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z7485 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z5654,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2032,(R Z6877 u64 64),Z2032,Z2032⟩,⟨Z2815,(R Z7768 u64 64),Z2815,Z2815⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4346,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1255 26),(R Z5691 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2063,(R Z6936 u70 70),Z2063,Z2063⟩,⟨(R Z2861 u64 64),Z7835,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z309 8),Z4630,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u30 Z1467 30),(R Z5805 u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2244 43),(R Z7169 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z747 u16 16),Z5284,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1670,Z6306,Z1670,Z1670⟩,⟨Z2480,(R Z7385 u16 16),Z2480,Z2480⟩,Z3496⟩,⟨⟨(R u88 Z1020 88),(R Z5452 u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1890,Z6788,Z1890,Z1890⟩,⟨(R u124 Z2665 124),(R Z7587 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4486,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 (R u26 Z1320 26) 30),Z5719,(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨Z2092,(R Z6982 u70 70),Z2092,Z2092⟩,(R u88 Z2884 88)⟩,⟨⟨(R u65 Z434 65),(R Z4688 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 (R u26 Z1524 26) 30),(R Z5830 u126 126),(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u45 Z2308 45),(R Z7247 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3239⟩,⟨⟨(R u78 Z819 78),Z5319,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1772,(R Z6626 u64 64),Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z7417,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩,⟨⟨(R Z1068 u23 23),Z5469,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,Z6829,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z7626 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4536,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,Z5749,Z1388,Z1388⟩,⟨Z2200,(R Z7025 u70 70),Z2200,Z2200⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z558 107),(R Z5206 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1588,(R Z5871 u126 126),Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z7305 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z931 u90 90),(R Z5371 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1830 107),(R Z6718 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),Z7468,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3679⟩,⟨⟨Z1114,Z5493,Z1114,Z1114⟩,⟨(R Z1994 u70 70),Z6860,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2779,Z7750,Z2779,Z2779⟩,Z4224⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4572,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1412,Z5769,Z1412,Z1412⟩,⟨(R u107 Z2227 107),(R Z7081 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5256 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1614,(R (R Z6098 u64 64) u70 70),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7352 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3399⟩,⟨⟨Z982,(R Z5401 u126 126),Z982,Z982⟩,⟨Z1874,(R Z6763 u64 64),Z1874,Z1874⟩,⟨(R u113 Z2603 113),(R Z7521 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z5663,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2046,(R Z6886 u70 70),Z2046,Z2046⟩,⟨(R u87 Z2820 87),Z7803,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4354,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1302 u90 90),(R Z5703 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2067 8),(R Z6942 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,(R Z7839 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z343 87),(R Z4644 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1475 30),Z5813,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7177 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z752,Z5291,Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6378,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2484,(R (R Z7391 u16 16) u64 64),Z2484,Z2484⟩,Z3506⟩,⟨⟨(R u88 Z1028 88),Z5456,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z1925 109),Z6793,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2672 124),Z7593,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u26 Z1325 26) 30),Z5726,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R Z2100 u72 72),(R Z6995 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z4704 u126 126),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u30 (R u26 Z1532 26) 30),(R Z5841 u126 126),(R u30 (R u26 Z1532 26) 30),(R u30 (R u26 Z1532 26) 30)⟩,⟨(R u45 Z2312 45),Z7276,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5323,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z6654,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z7422 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩,⟨⟨(R u87 Z1082 87),Z5474,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1967,(R Z6838 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z7695,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩⟩,⟨⟨⟨Z139,(R Z4548 u126 126),Z139,Z139⟩,⟨Z1393,Z5755,Z1393,Z1393⟩,⟨Z2204,(R Z7031 u70 70),Z2204,Z2204⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5212,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1601,Z5986,Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z7316 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨Z936,Z5375,Z936,Z936⟩,⟨Z1850,(R Z6727 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z7476,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩,⟨⟨Z1128,Z5498,Z1128,Z1128⟩,⟨Z2008,(R Z6868 u64 64),Z2008,Z2008⟩,⟨(R Z2785 u126 126),Z7756,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4584 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5774,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2232 107),(R Z7106 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u109 Z663 109),Z5264,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1618 87),Z6174,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7358 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3436⟩,⟨⟨Z992,(R Z5410 u126 126),Z992,Z992⟩,⟨Z1878,(R Z6771 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2613 113),Z7540,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩,⟨⟨(R u87 Z1194 87),Z5667,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(R Z6895 u70 70),Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R Z7807 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 (R u26 Z1308 26) 30),Z5709,(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨Z2077,(R (R Z6958 u64 64) u70 70),Z2077,Z2077⟩,⟨Z2874,(R Z7848 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z354 8),Z4656,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1514 u94 94),Z5819,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z767,(R Z5301 u126 126),Z767,Z767⟩,⟨Z1742,(R Z6446 u64 64),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3521⟩,⟨⟨(R u88 Z1033 88),Z5460,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1939,Z6802,Z1939,Z1939⟩,⟨Z2681,Z7606,Z2681,Z2681⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4512,Z88,Z88⟩,⟨Z1361,Z5734,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7010 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨Z512,(R Z4730 u126 126),Z512,Z512⟩,⟨Z1573,(R Z5848 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R Z7293 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5353,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,Z6666,Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z7447,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3654⟩,⟨⟨(R u30 Z1100 30),(R Z5479 u126 126),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1980,Z6843,Z1980,Z1980⟩,⟨Z2750,(R Z7711 u64 64),Z2750,Z2750⟩,Z4192⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4556,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1399,Z5760,Z1399,Z1399⟩,⟨(R u43 Z2214 43),(R Z7053 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5216,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u87 Z1606 87),Z6008,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2335 45),(R Z7325 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3337⟩,⟨⟨Z960,Z5381,Z960,Z960⟩,⟨Z1862,Z6734,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z7480,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z5504 u126 126),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2021,Z6872,Z2021,Z2021⟩,⟨Z2792,(R Z7762 u64 64),Z2792,Z2792⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4594,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5779,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2236 107),Z7146,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z5269,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6236 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R Z7372 u16 16),Z2435,Z2435⟩,Z3462⟩,⟨⟨Z999,Z5443,Z999,Z999⟩,⟨Z1882,(R Z6775 u16 16),Z1882,Z1882⟩,⟨Z2628,Z7554,Z2628,Z2628⟩,Z3793⟩,⟨⟨(R u88 (R u87 Z1231 87) 88),(R Z5678 u126 126),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2055,(R (R Z6918 u16 16) u70 70),Z2055,Z2055⟩,⟨(R u87 Z2832 87),Z7819,(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31319 ok31319)
