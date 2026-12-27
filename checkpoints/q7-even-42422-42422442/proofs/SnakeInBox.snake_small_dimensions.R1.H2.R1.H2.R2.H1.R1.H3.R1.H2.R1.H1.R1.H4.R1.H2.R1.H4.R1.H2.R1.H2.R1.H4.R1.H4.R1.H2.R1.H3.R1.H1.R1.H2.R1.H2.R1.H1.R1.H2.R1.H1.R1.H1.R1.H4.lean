import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1008889887468552216) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 16376291512) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 17181311024) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 92919001325703) (lf 878304194132918326) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898341) (lf 8264916056523206393896) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 7674692286165279014920) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1153051262549885104) (lf 1098975077107892260) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 927828394321764486) (lf 6198817656675055681552) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416622125) (lf 94566053740588) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 1062950676525318156) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 846777896424407082) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 6198817661073102192664) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532782744) (lf 7600959380553625829434) (lf 105565532782744) (lf 105565532782744)) (node (lf 761941) (lf 96766955749396) (lf 761941) (lf 761941)) (node (lf 3424585) (lf 1153024870645727282) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335443) (lf 878307490654584856) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 819741997224280094) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151792) (lf 90169080578056) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040943819) (lf 104466221613116) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 900827140340645946) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8264979106917989695528) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 6051171644292049518604) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896951) (lf 1153024869706203172) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389090457605750792) (lf 8264898028930557345808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 105558753935406) (lf 12953460881) (lf 12953460881)) (node (lf 2023641) (lf 8781695091172493295628) (lf 2023641) (lf 2023641)) (node (lf 3408159) (lf 8560226092389193351210) (lf 3408159) (lf 3408159))) (node (node (lf 10671579283) (lf 6715389545532692463640) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393259) (lf 900825486644019264) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589619408) (lf 134152767832084) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424597) (lf 7674728343549600366652) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 7379535385880762466334) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 7231862342004387381256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503516619794991923246) (lf 127557308317776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797105876965343236) (lf 1008911880586788928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460010125) (lf 94563100639276) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656582) (lf 16375709708) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056379) (lf 1098971778707177510) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 1008885487811018768) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 7084387493895012302902) (lf 3422855189) (lf 3422855189)) (node (lf 6510288921) (lf 16375726094) (lf 6510288921) (lf 6510288921)) (node (lf 3244331) (lf 140749837828144) (lf 3244331) (lf 3244331))) (node (node (lf 120958896734348) (lf 7379517368183718068248) (lf 120958896734348) (lf 120958896734348)) (node (lf 4094124077) (lf 1008916274136907848) (lf 4094124077) (lf 4094124077)) (node (lf 1990851) (lf 16375906340) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 1153052359107919932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 94568939421740) (lf 10134610055) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 900806794946347038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 8560054936911655288840) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936113) (lf 8560036937906308562980) (lf 17248936113) (lf 17248936113))) (node (node (lf 43433863553039) (lf 10939727956) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060967) (lf 7379562415175108132908) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396576851988690042896) (lf 828755799320117260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754267586750) (lf 8781532975879558823974) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 10671562903) (lf 864770298930003984) (lf 10671562903) (lf 10671562903)) (node (lf 101717107859607) (lf 900819989085880374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 7674692289463813898254) (lf 1810643) (lf 1810643)) (node (lf 3244351) (lf 1153029268558086192) (lf 3244351) (lf 3244351))) (node (node (lf 352291) (lf 864774696976515096) (lf 352291) (lf 352291)) (node (lf 34638576148527) (lf 140747018493966) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676901) (lf 104465013653546) (lf 15906676901) (lf 15906676901)) (node (lf 3211631) (lf 140753864622160) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1106053) (lf 878285499884830736) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 6862945487022662680606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028284) (lf 134155989573736) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241481) (lf 114361155321906) (lf 15638241481) (lf 15638241481))) (node (node (lf 92918464454789) (lf 900827140072210486) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 864783491727212584) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 1153024867827154952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 1153019372147982372) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 6862900443329807499280) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622097) (lf 100060658843694) (lf 35737416622097) (lf 35737416622097)) (node (lf 729171) (lf 8560136003903971360780) (lf 729171) (lf 729171)) (node (lf 3293455) (lf 7231970447087142141994) (lf 3293455) (lf 3293455))) (node (node (lf 828746454143238280) (lf 6862900447727854010392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064487979) (lf 102260219150394) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 16375775252) (lf 778319) (lf 778319)) (node (lf 3457357) (lf 134153036562492) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 107212584943640) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 86866519244830) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 12349145096) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 129754989428796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 107214866645050) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 8265006128515753967656) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 90169349013516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023607) (lf 8560172045895129923620) (lf 2023607) (lf 2023607))) (node (node (lf 97316511015049) (lf 6862963493724590800912) (lf 97316511015049) (lf 97316511015049)) (node (lf 63225610002451) (lf 1008916274136809518) (lf 63225610002451) (lf 63225610002451)) (node (lf 1728663) (lf 1153051256375050252) (lf 1728663) (lf 1728663)) (node (lf 3522847) (lf 1099005863836581930) (lf 3522847) (lf 3522847))) (node (node (lf 12550627467) (lf 774702704428941336) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 105561169952832) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1098982772615659540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359063) (lf 1153029269363392572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 1008895937332641822) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 8264979101420431556638) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302198343) (lf 6272640657369000624136) (lf 5302198343) (lf 5302198343)) (node (lf 16040943823) (lf 17181573200) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797121270329483268) (lf 927851487487967304) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 94566053429292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071970524325265550) (lf 6936714439023520940044) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 208915397443644) (lf 1098975077242109990) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 46730922074131) (lf 819734302656217104) (lf 46730922074131) (lf 46730922074131)) (node (lf 169328817504276) (lf 837769591886659638) (lf 169328817504276) (lf 169328817504276)) (node (lf 15101272265) (lf 8560027918612425900046) (lf 15101272265) (lf 15101272265)) (node (lf 3211569) (lf 8560136023695180660784) (lf 3211569) (lf 3211569))) (node (node (lf 10551960982613777399822) (lf 8264961083723387158552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499757) (lf 113257751363660) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 12349390886) (lf 7315726437) (lf 7315726437)) (node (lf 3228003) (lf 1153051259730493502) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 107213927415852) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 8265069173412979130398) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877768) (lf 6936768480020026228744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709681) (lf 7010528450110397169700) (lf 15906709681) (lf 15906709681))) (node (node (lf 81605370723237347941498886) (lf 5829855753602429288464) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743847) (lf 8265006130714777223212) (lf 34637770743847) (lf 34637770743847)) (node (lf 15101206735) (lf 8707628891700623392780) (lf 15101206735) (lf 15101206735)) (node (lf 2105569) (lf 1153049059096592422) (lf 2105569) (lf 2105569))) (node (node (lf 12282159251) (lf 7600959357463881646096) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 927841584434233398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 1098981672701362190) (lf 1728715) (lf 1728715)) (node (lf 3440961) (lf 1153035865627951152) (lf 3440961) (lf 3440961))) (node (node (lf 1400995) (lf 7600959361861928157208) (lf 1400995) (lf 1400995)) (node (lf 11732412989545260630046) (lf 1728696) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041038983332) (lf 129753781469226) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3252619) (lf 1153052362329145452) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 900827137522073616) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 8264898036627138740254) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421881) (lf 76974940848136) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449976939) (lf 12752191550) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 1008906383028650038) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416805) (lf 92364614254632) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 1098992667415150600) (lf 5167996939) (lf 5167996939)) (node (lf 16443654372) (lf 140749837729828) (lf 16443654372) (lf 16443654372))) (node (node (lf 44533509398543) (lf 711647914015047696) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132681343016) (lf 900822184887795758) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 680007) (lf 1098982772078788620) (lf 680007) (lf 680007)) (node (lf 3457297) (lf 8781496949281563050026) (lf 3457297) (lf 3457297))) (node (node (lf 972878684850667656) (lf 7600770210677578252312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 94905178124558541550665754) (lf 927843785873408058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517712) (lf 1098968478964285460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440975) (lf 134155989352552) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483134469) (lf 89620801241118) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 6863008537417445982238) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 129751499767816) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 114361960628286) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 107214866939962) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884139) (lf 1008898681950797864) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 12349177868) (lf 61028331806735) (lf 61028331806735)) (node (lf 1693419988264484952) (lf 8781695104366632828964) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 114910844559501) (lf 774698308798349328) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213598867) (lf 123151745384494) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108004269683425430) (lf 91268994875406) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3309861) (lf 1153051258388316202) (lf 3309861) (lf 3309861))) (node (node (lf 12684796045) (lf 864774695634190360) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 1008911876090396736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 12349374500) (lf 1876163) (lf 1876163)) (node (lf 3359067) (lf 1098992670904811580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 774711505823563816) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 7600923336363444011038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503843527) (lf 7010510420318724866056) (lf 15503843527) (lf 15503843527)) (node (lf 16040960233) (lf 16376496236) (lf 16040960233) (lf 16040960233))) (node (node (lf 9731940485) (lf 10939433036) (lf 9731940485) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 1098968478427414540) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249034487) (lf 140749837746214) (lf 17249034487) (lf 17249034487))) (node (node (lf 83572884127876) (lf 7379535378184181071888) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512784544503578646) (lf 864791189114060854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 6936741461720796839950) (lf 761931) (lf 761931)) (node (lf 3506485) (lf 1153024870511509552) (lf 3506485) (lf 3506485))) (node (node (lf 105014031999119) (lf 837753098675372056) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565801365676) (lf 1008919572671791182) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315693605) (lf 129753513033766) (lf 7315693605) (lf 7315693605)) (node (lf 3309929) (lf 1153035866970128452) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852274697) (lf 109964249595950) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 1008893186003435550) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013061) (lf 8560081958509419560968) (lf 119311039013061) (lf 119311039013061)) (node (lf 17248886993) (lf 8781415881189735350308) (lf 17248886993) (lf 17248886993))) (node (node (lf 113809185431687) (lf 6862873421732043227152) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585067) (lf 900814489111822380) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027399313) (lf 6936768482219049484300) (lf 14027399313) (lf 14027399313)) (node (lf 3162371) (lf 828759099868315690) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 79170474967056) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 1008906380142968886) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1098992667817803790) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1099008063262523440) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 927825091357147160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691372703) (lf 14161674320) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449927719) (lf 12349472816) (lf 7449927719) (lf 7449927719)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 107212048367632) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 7084324430306089467934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557171377) (lf 1098955284019249160) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 15839199340) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454313395251101828) (lf 864793393975787578) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124849165) (lf 7084387486198430908456) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 1153051256106614792) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 8560136017098110894116) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 6862945479326081286160) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686313) (lf 102262634922030) (lf 11879686313) (lf 11879686313)) (node (lf 581655) (lf 1098986070613721100) (lf 581655) (lf 581655)) (node (lf 3408153) (lf 1153025969620500522) (lf 3408153) (lf 3408153))) (node (node (lf 1302683) (lf 756688303369289752) (lf 1302683) (lf 1302683)) (node (lf 105016045559979) (lf 900825483691229248) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214430691536) (lf 828760197903564820) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244369) (lf 17181868216) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 837759151492251678) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222823) (lf 819741999237611550) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 6272631650169745866760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307833233580) (lf 127556503011396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7453250302387237781643) (lf 107215269232704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 819749693805674540) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 114358605185036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007723) (lf 1153051257985663012) (lf 1007723) (lf 1007723))) (node (node (lf 936845489248256140) (lf 900799095143514128) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1089973376418857106) (lf 113257751363630) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901717) (lf 103363622961166) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 846777896827060272) (lf 3227943) (lf 3227943))) (node (node (lf 103364428988556) (lf 83568521232408) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362575931) (lf 109959216463944) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 114360215797796) (lf 1892547) (lf 1892547)) (node (lf 3408225) (lf 1153049060572987452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 1008913530189774888) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 900806791993557022) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535120453701) (lf 6936741458422261956616) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248936169) (lf 2097396) (lf 17248936169) (lf 17248936169))) (node (node (lf 774698310208405636) (lf 113262784577614) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349391) (lf 837764093791649836) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395977) (lf 8781397853597086302220) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001663) (lf 8560136018197622521894) (lf 17249001663) (lf 17249001663))) (node (node (lf 2080563219) (lf 837748703581650960) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957911) (lf 900819986133090358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007691) (lf 1098975075631497230) (lf 1007691) (lf 1007691)) (node (lf 3506487) (lf 7674728336952530599984) (lf 3506487) (lf 3506487))) (node (node (lf 104464276177038) (lf 837753101628162072) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738356244511) (lf 950356287525617672) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 96768432144426) (lf 15638241477) (lf 15638241477)) (node (lf 3244397) (lf 140753864523844) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79791760605864921497911300) (lf 13086916654) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 7084324435803647606824) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 846777894142705672) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153052362330144976) (lf 6936768495413189017636) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 711647915559436422) (lf 7600743184681767469072) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049777679) (lf 1008900880974053420) (lf 61026049777679) (lf 61026049777679)) (node (lf 942163) (lf 8707655913298387664908) (lf 942163) (lf 942163)) (node (lf 3514795) (lf 8560081977201117233194) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853246472) (lf 927820696129224720) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105565532897448) (lf 864793388674187322) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321749) (lf 1099009160492466190) (lf 6510321749) (lf 6510321749)) (node (lf 3342661) (lf 140753864359984) (lf 3342661) (lf 3342661))) (node (node (lf 1026915284316102818) (lf 8265069170114444247064) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325111) (lf 1044951123033391140) (lf 12819325111) (lf 12819325111)) (node (lf 15503777959) (lf 127555160834096) (lf 15503777959) (lf 15503777959)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 6346436652957855711262) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260913) (lf 950367286131720252) (lf 35738356260913) (lf 35738356260913)) (node (lf 13282128667113555558440) (lf 12349489202) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187370119) (lf 878307492667850806) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 774711502937882664) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 8560136001704948105224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577896691) (lf 1153018272636338212) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394254614662) (lf 6346391609265000529936) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941189365777) (lf 1008900882584829996) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544200349672429731908) (lf 134152767766540) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3195149) (lf 1062950678538584106) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 6346391613663047041048) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 900822185693216826) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 12349243412) (lf 761933) (lf 761933)) (node (lf 3457353) (lf 855787295641944124) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 900827138058944536) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 837756396002197534) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 91268592222216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040943787) (lf 107764756545596) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 107214866579514) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 837761897721184296) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 6936615359831718608908) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023667) (lf 8707718976887310499876) (lf 2023667) (lf 2023667))) (node (node (lf 79724190736521) (lf 756683910288834576) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446778294416) (lf 1008911876090232878) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777815) (lf 1099005861823315980) (lf 1777815) (lf 1777815)) (node (lf 3440927) (lf 8707800044979138199594) (lf 3440927) (lf 3440927))) (node (node (lf 10671579275) (lf 6862963498122637312024) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 927847081589702720) (lf 105015911276715) (lf 105015911276715)) (node (lf 843877) (lf 7231970434992514236436) (lf 843877) (lf 843877)) (node (lf 3473749) (lf 8560172059089269456956) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 107212987531294) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 837756397210255390) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026930679425286276) (lf 8560027915313891016712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1648378493627121710) (lf 129756331606096) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 81000834017446539126980612) (lf 1008913531800387648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 927836086473179180) (lf 130304812884133) (lf 130304812884133)) (node (lf 936862535504150670) (lf 17181016076) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315707) (lf 828759099599880230) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 79172890640400) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 7379535399074901999670) (lf 4093943829) (lf 4093943829)) (node (lf 8120901705) (lf 17181032462) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 7010609521500759752752) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 819738700165857304) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 109959216529480) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 17181212708) (lf 1990819) (lf 1990819)) (node (lf 3539297) (lf 140753864458300) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 107213927120940) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 86867056361502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 8707628889501600137224) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040730801) (lf 1153012775078117412) (lf 16040730801) (lf 16040730801))) (node (node (lf 43432789794827) (lf 13087211604) (lf 43432789794827) (lf 43432789794827)) (node (lf 34637904994319) (lf 864785691555921964) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 6936741460621285212172) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754267521214) (lf 8781587019075087368230) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 10268893319) (lf 8265006115321614434320) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 100061195894838) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 8560136005003482988558) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 8560226095687728234544) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 8265006119719660945432) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 14161313828) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547845) (lf 107763548586026) (lf 16443547845) (lf 16443547845)) (node (lf 3244399) (lf 1099009166532264040) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 878288798419763216) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 7084306415907579953182) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 140753059340392) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241449) (lf 16376021042) (lf 15638241449) (lf 15638241449))) (node (node (lf 110511187370117) (lf 107214598144054) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 900812289283047464) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 8560172030501967134728) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 846777896021753892) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898509) (lf 7084261372214724771856) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605737) (lf 100061195714606) (lf 35737416605737) (lf 35737416605737)) (node (lf 729159) (lf 8707709956493916209164) (lf 729159) (lf 729159)) (node (lf 3326223) (lf 7674692304856976687146) (lf 3326223) (lf 3326223))) (node (node (lf 972861642219094152) (lf 7084261376612771282968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115755) (lf 1008908577555447866) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 17181081620) (lf 778271) (lf 778271)) (node (lf 3490125) (lf 140750106329148) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 1008895936929988632) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 86867056115742) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 103363220307976) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 130854501072956) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 1008908582051905594) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 900812289551695912) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 91268860657676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 7084324422609508073488) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 109959216431150) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023623) (lf 1153052355886694412) (lf 2023623) (lf 2023623)) (node (lf 3178789) (lf 1153049059365027882) (lf 3178789) (lf 3178789))) (node (node (lf 10403094669) (lf 8264916047727113371672) (lf 10403094669) (lf 10403094669)) (node (lf 7010609527555859234970) (lf 927847081992372288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581)) (node (lf 3408215) (lf 8560226102284798001212) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 837756400163045406) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217785703672605851654) (lf 6494001586253917896712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958119) (lf 129757942218856) (lf 1958119) (lf 1958119))) (node (node (lf 9731940491) (lf 1008916280780783688) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488486564) (lf 6863008545114027376684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (node (lf 208915397312572) (lf 1153018272770555942) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 5704458261) (lf 8264961079325340647440) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 8707601871202370748430) (lf 15101272217) (lf 15101272217)) (node (lf 3244337) (lf 8707709976285125509168) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613777367054) (lf 819738703118647320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559227) (lf 123151745450060) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 103365233573926) (lf 7047258181) (lf 7047258181)) (node (lf 3178857) (lf 1099009163713691710) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7305658333200028598407) (lf 100066497314862) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 927828392710619166) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 7010555456314998652936) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248919761) (lf 7674611236765148987428) (lf 17248919761) (lf 17248919761))) (node (node (lf 87420906365067) (lf 6346364587667236257808) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 864785694508711980) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 1098971776962347020) (lf 14027448465) (lf 14027448465)) (node (lf 2105537) (lf 1099009162103078950) (lf 2105537) (lf 2105537))) (node (node (lf 10671546503) (lf 900799095949033488) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 8265069186607118663734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1153024868229808142) (lf 2056403) (lf 2056403)) (node (lf 3473729) (lf 8707908134668730171440) (lf 3473729) (lf 3473729))) (node (node (lf 1466531) (lf 900803493995544600) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 1507423) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 130853293113386) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 140753864851564) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 107212048007184) (lf 1138823) (lf 1138823)) (node (lf 819747502366670982) (lf 774706000413687838) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421873) (lf 6493884492663606050824) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742763) (lf 13154844740) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261243017) (lf 1008913531129298998) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350157) (lf 1008898681950552104) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 8707908112678497615880) (lf 15772278987) (lf 15772278987)) (node (lf 2007282) (lf 7010609514903689986084) (lf 2007282) (lf 2007282))) (node (node (lf 26939175837705) (lf 6346436645261274316816) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215841098488869093392) (lf 102259682132014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 974931) (lf 1153025967607234572) (lf 974931) (lf 974931)) (node (lf 3522833) (lf 1153024870108856362) (lf 3522833) (lf 3522833))) (node (node (lf 972878684850651272) (lf 711652309645639704) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558541550600218) (lf 1008908577555513402) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457348696) (lf 1153011674492731412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457359) (lf 140753059119208) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 107212987285534) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 7084369466302363254814) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 16375676936) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429720636300764741676) (lf 16376119358) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624270987) (lf 900825489529700416) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 8265069178910537269288) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 103363488743436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 206716307046488) (lf 1153049058962374692) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 792713258540826760) (lf 819734300642885648) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 837769598262853778) (lf 8053686318) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 93468018163726) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 1099009162371514410) (lf 3326245) (lf 3326245))) (node (node (lf 14832279693) (lf 900803493190025240) (lf 14832279693) (lf 14832279693)) (node (lf 9224218816401005428890) (lf 105561170018368) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876131) (lf 103365099356196) (lf 1876131) (lf 1876131)) (node (lf 3391835) (lf 1153035866433257532) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 878296496611885096) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123428) (lf 864777995511398430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893165191) (lf 8560036922513145774088) (lf 13893165191) (lf 13893165191)) (node (lf 17248936173) (lf 17181802604) (lf 17248936173) (lf 17248936173))) (node (node (lf 95117487743109) (lf 13086916684) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 819749698234925100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 1153011673955860492) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249034479) (lf 7010609516003201613862) (lf 17249034479) (lf 17249034479))) (node (node (lf 1237015) (lf 7600896307069098344464) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 864791189650931766) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007709) (lf 8707628892800135020558) (lf 1007709) (lf 1007709)) (node (lf 3522869) (lf 8707718983484380266544) (lf 3522869) (lf 3522869))) (node (node (lf 87421510402190) (lf 7600896311467144855576) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564735) (lf 113257751412814) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 130853024677926) (lf 6778560549) (lf 6778560549)) (node (lf 3342697) (lf 8707908145663846449220) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40134926016521) (lf 5100650531) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 774711497971826728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 8707655911099364409352) (lf 128107132035269) (lf 128107132035269)) (node (lf 17248886961) (lf 1098971778572959780) (lf 17248886961) (lf 17248886961))) (node (node (lf 113810124972175) (lf 7084234350616960499728) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810447) (lf 8265042159511796252716) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206673) (lf 7231916387398939181068) (lf 15101206673) (lf 15101206673)) (node (lf 3227907) (lf 6936768498711723900970) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 79172890886160) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719513) (lf 7379562422871689527354) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056347) (lf 1153049057485979662) (lf 2056347) (lf 2056347)) (node (lf 3178821) (lf 1153051258790969392) (lf 3178821) (lf 3178821))) (node (node (lf 95119098552453) (lf 83568521478168) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 15839420524) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 103365904662576) (lf 15638257831) (lf 15638257831)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 878288798956634136) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 774706002963824670) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197728441) (lf 78074452492296) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 15973417070) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793297612932) (lf 864793387533336634) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723173) (lf 7379535391378320605224) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710789) (lf 1153052355618258952) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147507) (lf 8707709969688055742500) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035389073414974177288) (lf 7084306408210998558736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751766673) (lf 900825483422728238) (lf 106114751766673) (lf 106114751766673)) (node (lf 974871) (lf 8707800028486463782924) (lf 974871) (lf 974871)) (node (lf 3424537) (lf 7674728333653995716650) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 7084306412609045069848) (lf 1269907) (lf 1269907)) (node (lf 103916399648939) (lf 7600959383852160712768) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709823844560) (lf 1098976175545794580) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293521) (lf 8707718990081450033212) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9463472261) (lf 878304192522305566) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 8264961087021922041886) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907571875973) (lf 6493992579054663139336) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 927848738507571264) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 837764092583591980) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 127552744914956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007675) (lf 1099009161968861220) (lf 1007675) (lf 1007675))) (node (node (lf 936845489248256136) (lf 79169937850384) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929061901273685835922) (lf 123151745450030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385241) (lf 107761669537806) (lf 5973385241) (lf 5973385241)) (node (lf 3326247) (lf 1044936280431722544) (lf 3326247) (lf 3326247))) (node (node (lf 120956615032972) (lf 1008889885857529880) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738222026797) (lf 927851480038883400) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 127554355527716) (lf 1990891) (lf 1990891)) (node (lf 3440993) (lf 8781713131959281877052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 107213658980392) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7600959365160463040542) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 7010528434717234380808) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927441) (lf 6494001601647080685604) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 1008919579315667022) (lf 1171471) (lf 1171471)) (node (lf 61026184060971) (lf 837764094328520748) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388905489) (lf 1098969577939058700) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936127) (lf 8781496947082539794470) (lf 17248936127) (lf 17248936127))) (node (node (lf 2080563207) (lf 7379562399781945344016) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669491) (lf 7600959378354602573878) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 846777894545358862) (lf 614427) (lf 614427)) (node (lf 3359035) (lf 8560172052492199690288) (lf 3359035) (lf 3359035))) (node (node (lf 855771350710796430) (lf 7379562404179991855128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356211759) (lf 1044951121154342920) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638241445) (lf 97867943788586) (lf 15638241445) (lf 15638241445)) (node (lf 3309933) (lf 8707908152260916215888) (lf 3309933) (lf 3309933)))) (node (node (node (lf 79791760605869319544422404) (lf 123158389325870) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 7379472340983537303592) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013001) (lf 1044936277747367944) (lf 119311039013001) (lf 119311039013001)) (node (lf 1153052362330144944) (lf 7674638258362913259556) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7600770206283894702214) (lf 684626313834856464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585039) (lf 927836086876094508) (lf 61027123585039) (lf 61027123585039)) (node (lf 679955) (lf 1098975075497279500) (lf 679955) (lf 679955)) (node (lf 3178761) (lf 8707655929791062081578) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1008885487811330064) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 8265006138411358617658) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 140753864081422) (lf 6510321741) (lf 6510321741)) (node (lf 3293511) (lf 846777896961278002) (lf 3293511) (lf 3293511))) (node (node (lf 8412490009117514285188) (lf 927825094175735832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 134154579902500) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 129754184122416) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553314) (lf 756691601904173086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702576) (lf 140751649865788) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257865) (lf 103366038880306) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261111943) (lf 900819985864507427) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 819747494782418984) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 8707709954294892953608) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846332147) (lf 828760198977306660) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 711647909048991760) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 837769590141796398) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762089264516544363790356) (lf 7231970430594467725324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3244301) (lf 134152768012330) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 711652307095502872) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638710399027) (lf 8265042167208377647162) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843421) (lf 114359142055956) (lf 1843421) (lf 1843421)) (node (lf 3490121) (lf 936852088934760508) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 107212584878104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 864777994169073694) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 93467615510536) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 114361826410556) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 927848738104918074) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 864783492532666408) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 8707502790911056789516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880247) (lf 1153025969217847332) (lf 16577880247) (lf 16577880247))) (node (node (lf 97316511015053) (lf 774698303832293392) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 105561169854510) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 1153049057351761932) (lf 1728711) (lf 1728711)) (node (lf 3473695) (lf 1153035865225297962) (lf 3473695) (lf 3473695))) (node (node (lf 12550660251) (lf 7084324427007554584600) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 105558754033728) (lf 105015911211163) (lf 105015911211163)) (node (lf 876645) (lf 1098981673104015380) (lf 876645) (lf 876645)) (node (lf 3490133) (lf 8781532987974186729532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 927848736225869854) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 7600896314765679738910) (lf 128104984289445) (lf 128104984289445)) (node (lf 125357547602052) (lf 8707601867903835865096) (lf 125357547602052) (lf 125357547602052)) (node (lf 1648378493358686254) (lf 130855843250256) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 9887797121270329483274) (lf 107215269593152) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130303739076749) (lf 94563637510188) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656526) (lf 6272631652368769122316) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846250171) (lf 6936768496512700645414) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 6863008529720864587792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328817618980) (lf 837769591349788726) (lf 169328817618980) (lf 169328817618980)) (node (lf 5973286937) (lf 6272631653468280750094) (lf 5973286937) (lf 5973286937)) (node (lf 3326251) (lf 7231970450385677025328) (lf 3326251) (lf 3326251))) (node (node (lf 10551960965571011592206) (lf 7600878297068635340824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532541) (lf 1008916275747618888) (lf 532541) (lf 532541)) (node (lf 8929278100447367282850) (lf 93469628776486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162467) (lf 1098992671039029310) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 1008900885470511148) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 1008893184392658974) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877828) (lf 1153014972222357512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17248919785) (lf 6494019616045590200356) (lf 17248919785) (lf 17248919785))) (node (node (lf 43432789794823) (lf 123156242038880) (lf 43432789794823) (lf 43432789794823)) (node (lf 61027123601455) (lf 7600923344060025405484) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027448521) (lf 7674611223571009454092) (lf 14027448521) (lf 14027448521)) (node (lf 140753999085758) (lf 1153035864956862502) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 12282175639) (lf 864770301345923088) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 1008906378532192310) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 8707709957593427836942) (lf 2056413) (lf 2056413)) (node (lf 3375425) (lf 8707800048277673082928) (lf 3375425) (lf 3375425))) (node (node (lf 1351843) (lf 864774699392434200) (lf 1351843) (lf 1351843)) (node (lf 34638576082975) (lf 14161362986) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443547813) (lf 114360618450986) (lf 16443547813) (lf 16443547813)) (node (lf 3342703) (lf 1153052362060709992) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 107212047761424) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 7600815249972386922526) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028272) (lf 134156258009196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638012073) (lf 17181327410) (lf 15638012073) (lf 15638012073))) (node (node (lf 92919001391241) (lf 927848737836482614) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350181) (lf 92364077383720) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 8707745983091911983112) (lf 5302231115) (lf 5302231115)) (node (lf 9224480056519836713138) (lf 1044936279626416164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854089) (lf 711647911599128592) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 1008906378532012078) (lf 35737416605713) (lf 35737416605713)) (node (lf 974937) (lf 8781496932788888633356) (lf 974937) (lf 974937)) (node (lf 3375377) (lf 8560136020396645777450) (lf 3375377) (lf 3375377))) (node (node (lf 972878684850667668) (lf 7379409281792660979736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94902964506261946789871642) (lf 102262635069498) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 828752501322055700) (lf 1843297) (lf 1843297)) (node (lf 3359055) (lf 134153170780222) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 1008893184392413214) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 114358336749576) (lf 1630403) (lf 1630403)) (node (lf 7315742797) (lf 16376102972) (lf 7315742797) (lf 7315742797))) (node (node (lf 11476770955) (lf 1008913531397734458) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 8265042157312772997160) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 93467883945996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 206716307161192) (lf 8707800041680603316260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 97316510998665) (lf 7600833256674315042832) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213631667) (lf 113254932774958) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 140753864065036) (lf 1630359) (lf 1630359)) (node (lf 3195173) (lf 8781713122063677227050) (lf 3195173) (lf 3195173))) (node (node (lf 12684845205) (lf 774702706844860440) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 8265069192104676802624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 93469494558756) (lf 1925349) (lf 1925349)) (node (lf 3473751) (lf 8707800054874742849596) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221798021) (lf 89620801847326) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222793) (lf 7379562407478526738462) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893181639) (lf 828753600028393480) (lf 13893181639) (lf 13893181639)) (node (lf 16040911055) (lf 16376463464) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743115) (lf 109964249989192) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 7084369473998944649260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 8560027917512914272268) (lf 44535523156041) (lf 44535523156041)) (node (lf 1711434935858593852) (lf 846777896155971622) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 10268876947) (lf 819734305072136208) (lf 10268876947) (lf 10268876947)) (node (lf 11437260579116744491030) (lf 837769594302578742) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564270233) (lf 1153011674090078222) (lf 14564270233) (lf 14564270233)) (node (lf 3391797) (lf 8781496952580097933360) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572064459407374) (lf 7084387477402337886232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 8053751884) (lf 12685107373) (lf 12685107373)) (node (lf 7047258149) (lf 114360350015526) (lf 7047258149) (lf 7047258149)) (node (lf 3211625) (lf 8707800059272789360708) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 102265520603182) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 1008893184392724510) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 7231916385199915925512) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248919729) (lf 8560054952304818077732) (lf 17248919729) (lf 17248919729))) (node (node (lf 113809185431691) (lf 684626311284719632) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049810471) (lf 900814488574951468) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206729) (lf 1153014972490792972) (lf 15101206729) (lf 15101206729)) (node (lf 17248821441) (lf 1153052357631524902) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282224791) (lf 8265042144118633463824) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1008906378532257846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1098982772213006350) (lf 1728667) (lf 1728667)) (node (lf 3506497) (lf 1099005864239235120) (lf 3506497) (lf 3506497))) (node (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 12617146428) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449944167) (lf 16375955498) (lf 7449944167) (lf 7449944167)) (node (lf 3408249) (lf 140753864867950) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 1008913528579162128) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999074) (lf 6715389548831227346974) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197744829) (lf 6936606350433440595976) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960491) (lf 13960151120) (lf 7449960491) (lf 7449960491))) (node (node (lf 6198790635083801870468) (lf 107214598504502) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477755949) (lf 92367030173736) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 1099005861554880520) (lf 13893197963) (lf 13893197963)) (node (lf 16443654372) (lf 7231970443788607258660) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361882121) (lf 756683905322778640) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132681310224) (lf 102260219002926) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 679959) (lf 8560172032700990390284) (lf 679959) (lf 679959)) (node (lf 3358995) (lf 8707718980185845383210) (lf 3358995) (lf 3358995))) (node (node (lf 1269787) (lf 8264852997332330070040) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 102262635135034) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457348688) (lf 6936741465019331723284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490127) (lf 134156257788012) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483200005) (lf 819744752982736926) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 7379517371482252951582) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336097181701) (lf 17180983304) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906726061) (lf 17181425726) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 900827140743299136) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 1008898681950863400) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 104463000387596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056315) (lf 8781713118765142343716) (lf 2056315) (lf 2056315))) (node (node (lf 936828446616682632) (lf 837748699420803088) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089973376620322978) (lf 113255335444526) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288981) (lf 96766553096206) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 140753864310826) (lf 3162407) (lf 3162407))) (node (node (lf 14832607381) (lf 83567984361496) (lf 14832607381) (lf 14832607381)) (node (lf 9224227823600260169882) (lf 1008911877701107776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 104464611000356) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 8707908141265799938108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 92369915854888) (lf 2617368583) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 8265006123018195828766) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486430125394151096454) (lf 1153012773199069192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960209) (lf 16376512622) (lf 16040960209) (lf 16040960209))) (node (node (lf 11611021453) (lf 123158389325900) (lf 11611021453) (lf 11611021453)) (node (lf 26941189349415) (lf 7084387488397454164012) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523123217) (lf 6936723446222775697420) (lf 44535523123217) (lf 44535523123217)) (node (lf 17249034431) (lf 7231970444888118886438) (lf 17249034431) (lf 17249034431))) (node (node (lf 2080579607) (lf 837748701165731856) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091763) (lf 8265006136212335362102) (lf 105015777091763) (lf 105015777091763)) (node (lf 761883) (lf 1098971777096564750) (lf 761883) (lf 761883)) (node (lf 3359031) (lf 1098982774494707760) (lf 3359031) (lf 3359031))) (node (node (lf 104464276209814) (lf 837753099212242968) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356244535) (lf 123153356161108) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 16375922726) (lf 15906709733) (lf 15906709733)) (node (lf 3178861) (lf 1099008064604700740) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40134926082057) (lf 5100822574) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 6715389554328785485864) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 1098975075228844040) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638077617) (lf 1153014974101405732) (lf 15638077617) (lf 15638077617))) (node (node (lf 113810124955787) (lf 7379382255796850196496) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 927836086473424940) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322158224) (lf 7674638245168773726220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3252619) (lf 7010555475006696325162) (lf 3252619) (lf 3252619))) (node (node (lf 1261056275853262868) (lf 927820693713305616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717107875993) (lf 864793388137316410) (lf 101717107875993) (lf 101717107875993)) (node (lf 1126020867216195738) (lf 1099008060980822030) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3195205) (lf 1099009162774167600) (lf 3195205) (lf 3195205))) (node (node (lf 125905692598437) (lf 1008889885857775640) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 1999059) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 107763951239216) (lf 16040911015) (lf 16040911015)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 8264916051025648255006) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 6936615357632695353352) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726059) (lf 1999032) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399558) (lf 878307492936286266) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403915789) (lf 837761894768394280) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 140753864032264) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147495) (lf 8781496945983028166692) (lf 8121147495) (lf 8121147495))) (node (node (lf 82209907429028706310520840) (lf 7379454313390888255504) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11879686289) (lf 105558217064494) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038938879508502) (lf 1098992667683586060) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3490073) (lf 8560172049193664806954) (lf 3490073) (lf 3490073))) (node (node (lf 1269899) (lf 756688305382555672) (lf 1269899) (lf 1269899)) (node (lf 103916399648923) (lf 900825484228100160) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589652184) (lf 1153019371074240532) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375445) (lf 8781505966376422457404) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 864780749256523806) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 819742001653530654) (lf 101716168335497) (lf 101716168335497)) (node (lf 125357748953282) (lf 828752500516749320) (lf 125357748953282) (lf 125357748953282)) (node (lf 1648378493627318350) (lf 16376168516) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 42334217707533) (lf 105564055699520) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812916909) (lf 864785690750468140) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 129751768203276) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056435) (lf 6936741474914936373286) (lf 2056435) (lf 2056435))) (node (node (lf 936845489248239752) (lf 927820693310390288) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094058533) (lf 8053751854) (lf 4094058533) (lf 4094058533)) (node (lf 6510288969) (lf 114358739402766) (lf 6510288969) (lf 6510288969)) (node (lf 3162411) (lf 1062950678941237296) (lf 3162411) (lf 3162411))) (node (node (lf 120958896783508) (lf 83570937151512) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362575931) (lf 8265069196502723313736) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 129753378816036) (lf 1925315) (lf 1925315)) (node (lf 3473761) (lf 1153051259596275772) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208302727) (lf 94568939110444) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 900806792530427934) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120437257) (lf 7231889363602151653384) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927409) (lf 828753601907441700) (lf 16040927409) (lf 16040927409))) (node (node (lf 25840603766799) (lf 113262784872526) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994343) (lf 8264979109117012951084) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395921) (lf 1153012773467504652) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577847487) (lf 1153024869840420902) (lf 16577847487) (lf 16577847487))) (node (node (lf 3691241495) (lf 864770298393133072) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 900819986669961270) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007643) (lf 7010609502809062080526) (lf 1007643) (lf 1007643)) (node (lf 3391803) (lf 8707746005082144538672) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 864774696439644184) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 140751649439752) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443613413) (lf 12349423658) (lf 16443613413) (lf 16443613413)) (node (lf 3342701) (lf 1099005866386718800) (lf 3342701) (lf 3342701)))) (node (node (node (lf 84122371432583) (lf 13087211566) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 774711499985092648) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 140749837500424) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469257216176) (lf 8560081973902582349860) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 927820697673220230) (lf 8264825971336519286800) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450033) (lf 8265069181109560524844) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1153018271025725452) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 1098975077510545450) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 79172890951696) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717040758936) (lf 864793391090106426) (lf 101717040758936) (lf 101717040758936)) (node (lf 794717) (lf 90169885884436) (lf 794717) (lf 794717)) (node (lf 3375433) (lf 134152768077874) (lf 3375433) (lf 3375433))) (node (node (lf 1026913085091496068) (lf 1008889885857841176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819292319) (lf 140751649669156) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 130853695766576) (lf 1908841) (lf 1908841)) (lf 3391869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 6715371534432717832222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 134154580115518) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257833) (lf 104465550524466) (lf 15638257833) (lf 15638257833))) (node (node (lf 84122371432581) (lf 900819985864613942) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 837761893560336424) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769480) (lf 8781496930589865377800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 1098976176619536420) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 6715326490739862650896) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189333009) (lf 864791188308672558) (lf 26941189333009) (lf 26941189333009)) (node (lf 12544200349672429731860) (lf 7674692288364302270476) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293453) (lf 7010609518202224869418) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007049) (lf 6715326495137909162008) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638710399019) (lf 900822188109135930) (lf 34638710399019) (lf 34638710399019)) (node (lf 794719) (lf 129752305074196) (lf 794719) (lf 794719)) (node (lf 3391821) (lf 1044938479991849020) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 927848735823216664) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 900806791724908574) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 96766150443016) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 127555966140476) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 102265520816186) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 864783493069537320) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 1152999579327774732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023655) (lf 7674728330355460833316) (lf 2023655) (lf 2023655))) (node (node (lf 114908697059469) (lf 6715389541134645952528) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959873587) (lf 109956263641134) (lf 3959873587) (lf 3959873587)) (node (lf 2023635) (lf 1099008060846604300) (lf 2023635) (lf 2023635)) (node (lf 3490079) (lf 8707908131370195288106) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 774702703892070424) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 1008911876090331200) (lf 138001528610987) (lf 138001528610987)) (node (lf 876647) (lf 1153024868632461332) (lf 876647) (lf 876647)) (node (lf 3539285) (lf 1098986073834946620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 107212987596830) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 837756397747126302) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 1153011673687425032) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 16376266832) (lf 1958123) (lf 1958123))) (node (node (lf 9887797121270128132100) (lf 109964249628744) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812884109) (lf 1008900880973807660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071971074416623758) (lf 6493992581253686394892) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 208915397443676) (lf 8560081975002093977638) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 169328817618964) (lf 7600896327959819272246) (lf 169328817618964) (lf 169328817618964)) (node (lf 8120901657) (lf 6936714440123032567822) (lf 8120901657) (lf 8120901657)) (node (lf 3178801) (lf 7674692308155511570480) (lf 3178801) (lf 3178801))) (node (node (lf 10551960982613777399830) (lf 819738700702728216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 113255335444556) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 96768163708966) (lf 1876069) (lf 1876069)) (node (lf 3195235) (lf 1099008064202047550) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 1008913530458210348) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 86869472280606) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 828759097586614280) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709713) (lf 6936741473815424745508) (lf 15906709713) (lf 15906709713))) (node (node (lf 43433863667727) (lf 123158389522528) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 864785692092792876) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858284177) (lf 8560054939110678544396) (lf 114912858284177) (lf 114912858284177)) (node (lf 137455464202430) (lf 1099005863568146470) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10671546515) (lf 900799095412162576) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 100063611813942) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 8781496933888400261134) (lf 1810587) (lf 1810587)) (node (lf 3408193) (lf 1098992670099505200) (lf 3408193) (lf 3408193))) (node (node (lf 1368227) (lf 900803493458673688) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 14161412144) (lf 34638307647519) (lf 34638307647519)) (node (lf 15369543845) (lf 127554758180906) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 140753864818792) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 756691604454309918) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223011888) (lf 140753327775852) (lf 175926223011888) (lf 175926223011888)) (node (lf 1049465172316979368) (lf 12617973820) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187435657) (lf 107214598209590) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 927833887449923624) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 8707800026287440527368) (lf 7181279307) (lf 7181279307)) (node (lf 16443654372) (lf 134152767963172) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361898505) (lf 8264852992934283558928) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416572945) (lf 864793387331960878) (lf 35737416572945) (lf 35737416572945)) (node (lf 729111) (lf 1153024868095590412) (lf 729111) (lf 729111)) (node (lf 3408145) (lf 8707709972986590625834) (lf 3408145) (lf 3408145))) (node (node (lf 7969822186296669536392) (lf 711652309108768792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558541550665770) (lf 927843783457488954) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600517712) (lf 6936714443421567451156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408207) (lf 1071971072872398928) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630585349) (lf 107212585238552) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 86869472034846) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 127552476479496) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 17181409340) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 102265521111098) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 927833887450169384) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 96766418878476) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 8707908128071660404772) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 114908697043081) (lf 8264916043329066860560) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602945163411) (lf 5637767214) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023575) (lf 90169483231246) (lf 2023575) (lf 2023575)) (node (lf 3227941) (lf 1099008062859870250) (lf 3227941) (lf 3227941))) (node (node (lf 12684845197) (lf 837753097467314200) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 927847084408291392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 96768029491236) (lf 1990885) (lf 1990885)) (node (lf 3490135) (lf 8781587031169715273788) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 107212987891742) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 864777994974527518) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512007) (lf 6936723444023752441864) (lf 13490512007) (lf 13490512007)) (node (lf 1958095) (lf 17181769832) (lf 1958095) (lf 1958095))) (node (node (lf 11610988683) (lf 113262784528460) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 819749695819005996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 8707601870102859120652) (lf 53331750412365) (lf 53331750412365)) (node (lf 208914457788476) (lf 1044936279760633894) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10268876933) (lf 7084387473004291375120) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159866572952) (lf 6936723447322287325198) (lf 123159866572952) (lf 123159866572952)) (node (lf 3424565) (lf 1098981674983063600) (lf 3424565) (lf 3424565))) (node (node (lf 105014032031887) (lf 7379535382582227583000) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559213) (lf 123153356161100) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 127554489745446) (lf 7315693637) (lf 7315693637)) (node (lf 3228009) (lf 1098992671441682500) (lf 3228009) (lf 3228009)))) (node (node (node (lf 22541666230281) (lf 107215269134382) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 86869472346142) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 7674638242969750470664) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906513073) (lf 8707628904894762926116) (lf 15906513073) (lf 15906513073))) (node (node (lf 87420906365063) (lf 6715299469142098378768) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770743823) (lf 7600959372857044434988) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085524113) (lf 828759097855049740) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248821441) (lf 140753864278054) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159239) (lf 900799098364952592) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 100063611879478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 7674728318260832927758) (lf 2056395) (lf 2056395)) (node (lf 3522881) (lf 1153049059767681072) (lf 3522881) (lf 3522881))) (node (node (lf 3020234789) (lf 900803496411463704) (lf 3020234789) (lf 3020234789)) (node (lf 12953575611) (lf 14161510460) (lf 12953575611) (lf 12953575611)) (node (lf 7047274535) (lf 17181261866) (lf 7047274535) (lf 7047274535)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 89619862323216) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 6862963501421172195358) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197744825) (lf 8707493781512778776584) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040960235) (lf 15570763880) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379382255801213173892) (lf 864793387331960867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 819747496258879528) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053955576127045770) (lf 1153049057083326472) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007268) (lf 7674692301558441803812) (lf 2007268) (lf 2007268))) (node (node (lf 44533509398541) (lf 6715371526736136437776) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 1008908577555300398) (lf 97318390276241) (lf 97318390276241)) (node (lf 974919) (lf 8707745985290935238668) (lf 974919) (lf 974919)) (node (lf 3375385) (lf 1098982774092054570) (lf 3375385) (lf 3375385))) (node (node (lf 3959676955) (lf 6346436649659320827928) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 1008908579166224442) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457315920) (lf 1098975076034150420) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539279) (lf 134156392005742) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630683653) (lf 878301993499017246) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 819741998700740638) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 6125057697579801018376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 114362363281476) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624500363) (lf 105564055633984) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 1008898683561574440) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 107761535320076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007731) (lf 1099008062457217060) (lf 1007731) (lf 1007731))) (node (node (lf 7674638247921714299016) (lf 864770297587679248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089971177395601554) (lf 1008919572671741998) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385289) (lf 12349194254) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 1098976177424842800) (lf 3211559) (lf 3211559))) (node (node (lf 14832607373) (lf 927825091356901400) (lf 14832607373) (lf 14832607373)) (node (lf 1548349) (lf 109956800544840) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 107763145932836) (lf 1990887) (lf 1990887)) (node (lf 3375457) (lf 8781695117560772362300) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617434119) (lf 878307491728326696) (lf 2617434119) (lf 2617434119)) (node (lf 8560118009301034123400) (lf 864777997927317534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 6494019600652427411464) (lf 1646665) (lf 1646665)) (node (lf 16040960177) (lf 17181818990) (lf 16040960177) (lf 16040960177))) (node (node (lf 11610988677) (lf 13087211596) (lf 11610988677) (lf 11610988677)) (node (lf 34637904994347) (lf 7379535393577343860780) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412305) (lf 8560036924712169029644) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249001711) (lf 7674692302657953431590) (lf 17249001711) (lf 17249001711))) (node (node (lf 3691192343) (lf 8264979093723850162192) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 864791192066850870) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 6936768483318561112078) (lf 778267) (lf 778267)) (node (lf 3408183) (lf 1153025970023153712) (lf 3408183) (lf 3408183))) (node (node (lf 104464276209806) (lf 8264979098121896673304) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356244527) (lf 950349690455752712) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443580645) (lf 17181229094) (lf 16443580645) (lf 16443580645)) (node (lf 3195245) (lf 1153052359644790852) (lf 3195245) (lf 3195245)))) (node (node (node (lf 79790579942186610048679940) (lf 13086851118) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 6862963506918730334248) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1153018270757289992) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248690353) (lf 828759099465662500) (lf 17248690353) (lf 17248690353))) (node (node (lf 113810124955783) (lf 684626313297985552) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585063) (lf 94563637755948) (lf 61027123585063) (lf 61027123585063)) (node (lf 696403) (lf 8560081960708442816524) (lf 696403) (lf 696403)) (node (lf 3350935) (lf 7674638261661448142890) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853262856) (lf 8265069165716397735952) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288604825) (lf 7600923351756606799930) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810525) (lf 1153051256509267982) (lf 1810525) (lf 1810525)) (node (lf 3227973) (lf 1153052358302613552) (lf 3227973) (lf 3227973))) (node (node (lf 774711505958748292) (lf 83570937397272) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911309471) (lf 950356289404665892) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 114361021104176) (lf 16577781927) (lf 16577781927)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 878304192119652376) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 774706005379743774) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 6936642379230459625480) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846282987) (lf 2097336) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793767399556) (lf 900822190994817082) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723149) (lf 837761895305265192) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 78074720927756) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 1098981674177757220) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389090457605750796) (lf 756683907336044560) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879653521) (lf 927847081589604398) (lf 11879653521) (lf 11879653521)) (node (lf 1777863) (lf 8707908114877520871436) (lf 1777863) (lf 1777863)) (node (lf 3359007) (lf 1153029268155433002) (lf 3359007) (lf 3359007))) (node (node (lf 1532059) (lf 774702701878804504) (lf 1532059) (lf 1532059)) (node (lf 103916399583387) (lf 8265042170506912530496) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589652176) (lf 846777894948012052) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391829) (lf 1098982775300014140) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 878307491057238046) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 7084387480700872769566) (lf 128105521160359) (lf 128105521160359)) (node (lf 109964384813188) (lf 6936714436824497684488) (lf 109964384813188) (lf 109964384813188)) (node (lf 1648378493627318318) (lf 17181474884) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9887652990688889487364) (lf 107215269298240) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 900814488306303020) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 130851279847436) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056427) (lf 8707628905994274553894) (lf 2056427) (lf 2056427))) (node (node (lf 82814444134824463330082835) (lf 79170474721296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094058517) (lf 123153356161070) (lf 4094058517) (lf 4094058517)) (node (lf 8120967257) (lf 130851414065166) (lf 8120967257) (lf 8120967257)) (node (lf 3195179) (lf 134152768061488) (lf 3195179) (lf 3195179))) (node (node (lf 120958896783500) (lf 7084369463003828371480) (lf 120958896783500) (lf 120958896783500)) (node (lf 499771) (lf 927851482454802504) (lf 499771) (lf 499771)) (node (lf 1925283) (lf 130852890460196) (lf 1925283) (lf 1925283)) (node (lf 3490145) (lf 1099009163579473980) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 107213926809644) (lf 13355786375) (lf 13355786375)) (node (lf 25841543503883) (lf 8265042151815214858270) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259970569) (lf 7674611221371986198536) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936145) (lf 6936723459416915230756) (lf 17248936145) (lf 17248936145))) (node (node (lf 43432789811215) (lf 123158389325908) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 837764096744439852) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750363153) (lf 6494019602851450667020) (lf 53331750363153) (lf 53331750363153)) (node (lf 140754267586798) (lf 8560172046994641551398) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 10268893331) (lf 7600923328666862616592) (lf 10268893331) (lf 10268893331)) (node (lf 135802505339063) (lf 8265042165009354391606) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 7231970431693979353102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440955) (lf 1098986073029640240) (lf 3440955) (lf 3440955))) (node (node (lf 319523) (lf 7600923333064909127704) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 950373880114577422) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906676933) (lf 103365502009386) (lf 15906676933) (lf 15906676933)) (node (lf 3162479) (lf 1153052360450097232) (lf 3162479) (lf 3162479)))) (node (node (node (lf 92918464454791) (lf 837769597188259894) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416811) (lf 774711500521963560) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 7231970428395444469768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153052362061512880) (lf 8707655926492527198244) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 927828394321764490) (lf 684626316250775568) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 26941189365801) (lf 1008900880974118956) (lf 26941189365801) (lf 26941189365801)) (node (lf 1990867) (lf 846777894411141132) (lf 1990867) (lf 1990867)) (node (lf 3293449) (lf 1153018273038991402) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 1008885489422041104) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495894168) (lf 900822185156345914) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820749) (lf 91269397528596) (lf 6241820749) (lf 6241820749)) (node (lf 3408201) (lf 1098981675117281330) (lf 3408201) (lf 3408201))) (node (node (lf 1026915284114751620) (lf 83570937462808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 864796144299327646) (lf 1044951123838697520) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500509225) (lf 16376004656) (lf 66527500509225) (lf 66527500509225)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p27061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f436d85931c361edc4038a730e3e0b9c0e550d58e3e0ef486a50bfa17e44e454050bf94ea29e40e88a0307ba05742c58a830a7e444a5f5c33d1b611c662bc90be83a344cc1bf8e1f0dd229d45418a7922660dfc5f589970a8e2a042be81d10b2629dc3df83d50e311dbe3b8876ea26744cc89cc585226f152c374859ca26b42c47fc513395062a0429f858702c23fdc1e98a790afa07442c98a770f7e1c661de8718a2630c2420647938fce1e4a897c07102ed400634f9000a1e313cc2cf5043a0860ec20e8ca7514f244ac878885102c205ac1bf8e111c3e074453982131a6e372417c82df1c3644b63308df0a2570fec80251298176047a1f8c19907e1449e27f8574a24b13ac26351238a5e44861f69004a1ef1d943b688070f821c7c3df90f7038d1ca686b81550f86071c3b88728a23f0fdc802511d82ea446e3dd91198fe21c6a856d0ad038d1c6638c8408a22f1ffc3fe86cca227444c88ac7650eda201c3e0871f0f7e071c2aa8592a2270f1420451118c9e1302872c587032e16443db880702aa0f94872510f87ea3fda873d0e70e3d443635f86bd0b89442e27f86bd0d1944262c384d90b21441e1798f4ca20b1b041fd86e6a20737f46ec82ed1b8d44060ae90c6a1ff1db439381c8a1fb1f043df50fb82860cca805d00b02e9027e0aa90c6813b0274004809ea1f3157c25a87b30ffe1e3a87bc50f0b2543d606e8a72a1e713dc0a58506a1e30f6c53950ef838e0f9453950ed8d760ef436550eb8c8e192c2e250c1878a4302874c1910152016486850e7900e1eda872c71f038d0fc61f8816d03a9438e1df86caa05b05ac81650e1834603ac0e950bb8a7613dc85d50df9ff2437620490db8f7e1c663e0876c8e2f13dc29d8155029605d438b8719100e1ffc38f879f038e155428350d987ee05b480250d78a82164a86ac8070eca1022869c1970d76162c0ae832707c60e443ae87ff0e42071a868c14f029a0092867c5850b3943362268486a1971ffc3fe50c98a7613dc2c0814b2175431629d84f70af24312863c58b07b2065c0e350c5829642f21a3c327068d430e3d287c110061b2a3bfc79f0ffe1dfa860c6cb20323fe23d0c7f10f4142fe27b8535217b141c80e8ff8a177141c0ba90b98f3e1ffc38c50b782c2063285ac6cb0b26406680c87fca167157436547278f821c9a858c6af215f1efc3e087f2a15b1024855c71f100e1d92854c1650d520da2853c3dd1c2142961ef8a7283e300e40f850a38a8e05da39ac0ad20811bee03c87350fee1bea2fbc5f90bee14c2850c6c1213f1aa4370509383ce0de41b185310bf2424a84ec5bf0b6a017410b509b8fe61c763e0871ca0df41bc3965099816a15d23eec1eb0fb9425e30a82f3014e098a84ac0a705d6098a849c069042d42460588270a11f1cf4395508d83d61a1c19b508b820a02fa844d0690e55031e05280c6a10f07ac00a8336a0bb175c82e50238096408a842c6870669420e3a587cf8fd21f3a0d3c1a9034e0092381c7f90e05420640387eaa0ff1d0437a8c6a8de31bc400346018bda180283ec6250ae941ee3f487d8862b419418a4ff383ca3fca0fec1e50bb607f283cc5e120ef07940fe44458856111283ad06f0fad07de0f28045058207da81fc61303c20294251903ea0e7018c10b50718e0641be3fc8748a0db084c10a80130b6a09d2835c5e503f307940fc503fa07e098a3eec14320991bde37b87dca0d31fdc39a473983ca01342f381fc8deb1bd439c46198c32186c2ba5067836a15d2832c7350fee1d1a831c5c5004a08442e280250d5641860b7836ca0bf1d1c189505d8d0e1a42130c0a504fa098239bc7370e7f1fe439f50578466079482e81fb0b5616b482b505d8012002c10b85b504e1416e30e827083ff07940ff4443885601342f38442a0b307942ed81f88e7b1fdc39e5057842e004c1385055802a113c0a8854d090d414e06390518fb61c1e3da8706a09f1fa43bb504d8d0e0ce2825c1e503ed41260f2804d0bce07ea823c7d90e5f1fa439750458c4e02dc13947c98dea1f242d45043816241063118270a07f18cc81ec73d0fee1f52635c1e100aa0bac1034101900e1c7a07fc0ff0026040262dc1eb0336067c19c4c5180a617bc1034c4998a2312462b82dd18b531466358c5105ae312a635c2e905aa31aa81dc0b70ae940e6058861d04e940de20690358fde1fc43b45033933e052c5625031863a035409c47838fce1e0a817c54909de166a816c0ef205140ae113821f188540a60cc81d2a04f189413850258d8a1b0c2e2448983460092241c4890a3e120a811c42b0bc611124c8c1e50bce07fa310c0dd1321187e310861f0ae9063e2a6818e932326140708990a043066c0ce8024a03f15340c8501d8f72406e3ff879ea0331ffc3dc44a7891a129a80bcdb7048237d23cacca9048232ba368c5310da215d237cc6f90f29405622684c6a0271b0437150118d821a2c19c500f8c4609d2806c17720171c7c4038716875b09b4138819f0c4a064e31385748313064c291818887570eb42b983aaa01317b430a8640a00f0ee42045005834a0752801c3d520030c9c1a84fff812612127fec5470d5d3fee0c5818d011a0de27fcc5870a6a15e42c94ff7833207527fac15d038d163e2a0858e815702ac05785749fe701240ff4ff182860cda7f7c1dd03e1) (q (ReplayFast.packedGroup 6 0x1fc43a7477b8ffe1dea3c3c7ff0f0d1d363ff874c8abf201c2af413f900e04fa3adc8070eb51d8e3b187e48f5f1d8c3e947798ec61de2225c7b508951e6e3da879a8e131ed438446ff8f6a1bfa2d4c7f70b511bc63fb86f08f5b1fdc3ef45a98f8a16a23d5c7c70b51157e3d8855e8ef71ecc2af451d8f5a147238ac7af0a391bce3d5851c88971dec225413f8e2a04fa003c6f3000d08260ef8208a2ff05740e3c58b038d45f62a085918b0e16428bdc19922f305840ea51778d3e3ff28a6c54d229943ee0f590faa12f078484b509183d24242839c1e720e51cd60f48734a07307a481c504d83d64132813c1e9204d40460f59010a01f07a4807443d885610f2346c4ff0d190516280814483f707940fd421983ce086210dc1e7043509b60f4826c842f079c10b421583ce0852109c1e70425125e2178496887f10ac21f44418856110222ac42d08a909d60f4827484df07a4137427383d209ca138c1e904e10ce60f58338867707ac19d433783d60cda199c1eb06650cd60f583349fe307ac7f84a8187ee2a02885c6a3221541160f49044a0af0a8482b517581a2032c8b9c02521a2057c0c550f18b0a43c28b8c58522df1524276859a957b036c55e8a1922db06641fe816d03b545ae0a58174a2d300948b3c167205145960e2855b0969458e22684e7090d458601e809b22bf00540a8458f8a82161c0bb911b0b1d457601d8094a2b7052c85d5159836204f28a1c0cb0049435e22685308ebb1d74390507b886212023dfc6330eef41ec3bb478b8f821e2a38dc7a5100503be2c390d70f7e1eec3e087f10fe61c6c8a140eb81d603bc01251438a8e01d42ff9142a2af058489545938b0e164a8aac4f1011e062c2968486a2a314fc8a851538bfe1aca8a8c7fd0d9542062c58155038d40d681a84068f1b42043c647818fe21e028a7d11b02e5450e8a18176a29b0584047818aa297133457c51498d3e1ac28a3c3070406371a84fc3fd213d141627b8504a28b12342554a7b8b1629ea8a1c51b0d6145061ef8ac88e53162c394504183d2410289ec15502e944de10f8df0a26b023c278813a957b037455e511f8d321a7c2988165159944060c5816506f13fd62c583e71fe943fe2269110a1eb1204296818a8f4b1f043d247138ee21c4a82dc8070f1905e60f4905a82e705e4287817288d31d543b240738bfe150c039844909aa11a2877c7c30ede103a821c6a920864412871c76f081943262729014a15b162c85647fd8d5e1c7e38f87fca1570f640aa84092156431a85ec58b0612037487f840aa14b401c53f909ba1961d9a821c6c107f206948218a809507151c84d4a8182da29de0d281da94070ef44cbc6bb21691e7e16e8d4e87d714fc89a419d833a1e7c1f589970dda1aa43708e590d7a1a4a4cbc79f07e6067238fc7ff0fd90fae0ce879f15062a041f58a770afa14fc2c3859307e2280c0cb87b7100e1c7c4cb90a494ff1aec87149978f3e067454083eb14ee2a0c29f85870afa164c1f987b90ffe1ff435d83730d960edc375841e87d71e7c0ce83f114060fac4cb815515022a0c29f85870afa164c3dd87f10e3605d40a58a7e87d71e7c1e5819d07d60dcc85e8913065a1a4c70e50bd8f3e0f2c0cf81bd217a2a02852c99702aa43ba489c5650ace0eba283c4f70a0d1e7e4898a030f3e265c0aa90c914fd42861fc90a0a10b0f6480387650ed2201c3f8871f0fde431c53ec50f10a7146c357479f90a61e7c89b4a7982da0ff47fb48538f3e29e45418a810b0e14fc2be85930f6e1efc3dd88070f821fc438f876d0e3629f44cb891314060554863817514ee051c0cf88530379244e0ce816d122529f60ce81651226280c53e908514ed29f62c38a8314f214fc2be8593033a05944898a030f7e1f043b6819f14fa214e1db88529227244c7fb5085832e29e41ec8587200e43dc2bc8a7e94fb1e7c8804a7b838e29d6855840c92270ff40ce479f94f22a0c2bb8585150229fc53e853f09ee3fe43dc87ff0f3e140c283843314f6244c0a5899692272a0c7fc87b90ffe1ff48768a7709ee14fc3cf8507028e1efc3e087f30f6e201c38f8587033a05942a6911f0316280c04786af1226146c860855d21ea0712429d0a508112146047901e882b1bbc878437da0361fb20e8c08700fa00920ceca8310a2214c53a869f03a206741db83cb14ee0c9c35d90b515020df4501815d07c6065c3ab437d882a0df470e90851c0542d62c3853f0afa42d20ceca752282280c0ae81d1227a2a042c29143132e45140de86ed1c5e067472c514594ea2a0c2a3869f028e426e0ba909b1ff9450e89e8a810b0a07442a586ed0b3945060e8913d150244fe2c2910f0dda148c2ce513d950614fc2c3857d0b261efc3e087f314ea44ee34f86ae8eaf0d441c887570ebb1ffc3ae513389ee10cc281511380760362874c4f70a7216042834755900e1d52706c79f0ffe105e3f686ae882b16140cc81610a963fdc814859d082a105c0df90e903790676428819f033a066c53b826d1bde0e247068687067544060de90bd828e2a0c29f8a7f09ee15e485e47a9900e1ea428e50d58d461a9c2e250bfa21e0fd429786e0a14f0f7486a910094e7436c206459989da15242cc41d1a17e0dfc70f86e914ea2a0c53c90bf06fe387c0e88a03214e265c2a383dd02ba162c5409115081a) (ReplayFast.packedGroup 6 0x6640de526396da1c9c5c952618c0601e492fc6ff0fa149762679001891a12da393d0010e4e45fa8aac16b22a927ae29c854313d513be2a484ef0b41496e2a484ed0b4138367068502a003057480052598d3e14e42c087fca3eb052c8fa475983360cca393c7270eb110562c28414a177052c85d52578d760efc85a52558afa1ff285dc1550b0242ea929c10d1a8149462c090c3a186141a927c6bf0dcd1c163978704a49b14ec906c58121e61e84906524b8c621b3281cc2c920720b4a1a3c53b068d482e30684f109050d1e1a3920b21e54916922924d24963bcc14c8cdea49b09e4147828d19c5492e140828319e149169228e79198e0a1c7325245a48a33141498e66a49309e4148828d1e1d491e14082851e95491613e827b1991457e004915ea4870124920c5e503fd48fe005801b02a148ee29f923aa01705548059080a47b012c222523b8a72151c4fe52398afe141a91bc5790a0d48d64ff854117a948ce0f0827903e148c6140828d1dfd48b62f0922ca45f17f412a522d858a07fa915c579235d05d60ab8174a43338b490c8e0aa4531a4c72c52278a7248962bf91ae8a0b10cc28250af8d5e42bc2c852238dd61b828fcc54723f148863448ff0a43f1a1c7f8521d801609c28fac58123e9486e219916aa4330cf46e0521789d2167a90ac2b302f1484e13485c4a42314e4907c581235d48364008a7ea4171e943a85209886638f21a3c3bf068d480e8659202a40f1a7c3fec7fd14fd481639f8748a4071b2c1db81bca403327c60d81131a6947fe22684e5090d47f61ee815d0fdf1fbc204501f81260dd40b2901ea3f7067c8e651f98afa473c2c951f78dee18ca81ec633207a098a8fac157217547ce2f9821aa3e3432c39051ef87ca2b128f6d0cb0d9547ae0588024a3d302b4138515d80ba45728f3c42f0ae947968bb90af1ff1478e2bc8590a3c3193c37251df81ba04828eec4331f41476e1f391d981ba072a8ebc627016e09c28eac3e50391474e2f091d1808a07fa8e7d0af22ed473636083ae8ab7037c2ad84b6a39707ec00482168ef31de439951c9834603d40e947ff88aa14c23fcc7ff0ff2152c86786e90ff1471e06f9184a2d715fc253916b0a05471635d855e8e2b1acc38a87f2a36f46dc0e251c3a1fa164a342c6850d21470636086e6a37f113426051658ab212aa8a4c08f0311447e290852f031543de2f4901d808e10fa574c44918a12b9e2bc853509b210cc8b24ae38af214d48da4ae18bfe45223fcc7f915c22ba457385790a6a2b8c575c4d9086640742c84ae5811a062256ac16121c240b48684acd865a1a3255ec55d21ed28662f3844487d71a7c1f5492b82c240a23fcc7ff15d2447c047892b15ce15e429a8ae309ba2bac2c887b70f721eec080905b21961ec489d8acd0d2629fc3578ad50a36145c72390d909ca286455e87f915c946f67208dcd044636e28ddc52f032146e63c987bca36f146425a5163899e314288fcae70af214d4571911f236a406c3f68aeb0ffe153429a91b709ba133c359892b15ca17f48b1511f8ffe153488f84cb2371447e2bc853515d61ffc2a6818b0a5214b488f84810d5e10c41be517f87c6065c8bf517382c645ca2adc55b038946e68db8aeaa0030f8c80051b78af214d43ff859121821eec0a387b1031614a4296911f0d5d46d60a38506a367017412951b187fa0752055c047015546be7068506a35b011c2204723a2321c8a8d5c0f7205146a605480d8a31713948c551a78956156436350f38b0243ca8d2c20d0d5617ea8d1c6a907fa1b9a8d0c059012d467e1fd919d8d821b828cdc7930e4946662a0814b218142e6429817482e742e40b940ab815603628cbc5c5232b124c32484c0a32718442e486030c661ecc3e651918b6e1a3a3bfc77f0a05463e05890408e471c8c3c887f8a0f741ec28146f98df2200a8c6d0d50dbd12fe30f84bf092d462e22684c2a31310cc8c0518782ae05da8c2c4490969460e3d587cca05f1614817416982de05a28c0c5791ff2407680e8502a2d71e243d151698eaa4002093d02d024e032c0689168a0c3418481451658a0a406c3dc8590a2ab059c01249a58a82165a1bec37d0a051a4e34b85af0d251ffe3ff89a515ce2bac20bc53b0b02141c85d901b0a36105a8a8c5850b35445624684b4a1ff156c25a50f781b60712872c5cd1fdd43062bc90958b224074283506d82ce0512830c0db096941561059060a07f05548b54991809a2642815c1010f6e165a628c48d09651ffe3ff8ae6900f012c22047ff8296269202fc05f0a6105a60b480248ff316248b247f78afa45423f8c57d21811fbe2c391148fd3161c87b47e7801241521d6c1e907591f962a691548fbf150487247178b161c5a3ebc28b207d1f4e02289908f8f139487f41f18ba607c23e2c1e920d91f060ef90948f6b0894815477184523142130c1e104c107262c581c88b2f161c2cb420783be081a102c1df0409098e0f0826284cb07841324437884a10da21cc425087112d62c484b48a0713dc28145958b0e16520e6c58b039907162c581c48397162c0e544bb8b1212ea25cc589097112ce2c484b2896f162425b47538ee21d4a38ac7c10e291e163e08784800f1fa400347ab8ff21eaa3bac7f90ee91cb63fc872c8f671fe43eb47898fce1e22388c7e70e211ec63f887ee8e9f))) (q (q (ReplayFast.packedGroup 6 0xa046a95239819a034c012437d8a720df28b9c52322e53fee290852f0d523fea797d0ed170939ce7399239052209e479752399ee20a1477e47538ea648e29a9c5ad0b6a183a9a8c15f028944062a6808f220245229a7c5650ae606ea998c08f26624cba9a6c48709024d2e2ec8444a693016401d8098a68f15340c5818d01260de29a2c5390d5d4a5627b857f0ef548962a1858308661dfe3bf8464a0f714e491286af028e1fb40c5901b0a5a41ea356c6ad0a1a1aca5aecb5d0e4e2e0a1bec37d0d6547160cb91c4906f14e428186b308624a5241ac835106e00929a1c1630106062a9a0c543267549c62d692708d9f160c29f85910f72432c3c390c1028e1b3a99fc6a90d460cda99ec54909c6166a99dc58308663832969c5470296489238dc583086643b438d85028a0b15fc282416b82d6050401252cf853a4b3a962c2272589462629e9188a17b0f7c85e4d9984fa366284ac5792129491e30e92d2a46b09e492351dba47648d28c0c15d23b513ee29a91808897151c8c3413f89f604fa213c4270895457611d915ca54700fc95149eb8a8e27aa8d8c0b104d943ce0b691b083e314ec87941dd83ba07c2890c16122414a2e26384c508a64a2a99cc6a70d46443487586e28967134c22484b2a66f04042c586bb218e065c28a855e897f15d405984bea66b06940e953338ce204f2998c5b90b6230dc30752518a6a494273ec66b02791b3e2c186c70d9e15641db84ab017606e2730d2b918a71ee48658a7e83f7090c0fd4c3789e247723dacc371cfa1ed4730822b18a54cbe215842d0a9a1212996c1ed1d6e0a6c95543a5874a15d2993ce5b05953ffe2a6842b085a18347ff52bd89fa10b4467c6a9264d232646784cf09b22322467c8cf09a6231a8eec42b085a023c2a684809a0313348ee4cef8a9a4af2670ccef1a0209fc670532b885e10b48884ec789e2025273ecc3718e239f41108ec6a6530914989532782ca14c2992c16d06d90e3e45c8433117d0e361c7855d07191b2636485530d9d16762c2859c925b4c9456180dd12594c960739324a18314fc860532581be2492991c00900260362990c047263f177c222531d89b62e7a98dc0090016040a90ac0df166d472e2f982330bb6472a1d9c1eb03d20eca742c0ad24291dc602a8e8483bf077c3b8515d825a457298cc05d01294a9e02292a6a62f16b40fd5315815a09b2989c5db008a07ea988c05d02694c3e2f98214a61b17cc1ae8214a103065c840530b8bb6092c984c03f03f54c1e3d687caa60b1cc437f8076a60701e437f8730a59b09f496647d78b9e1f5a980c61304c54bfe2fa8214a5fb018c10952fb963e037c49b52f98c2218ca97bc05d042d4bd602e8212a5e70174978c5f3042d4bbe02992dea5db08ec02e92eb8bea085a104c05304114ba608280fea5cf016408152e58c2a098a971c5ed0c054b8602a82f925bf17c410352dd8162403a96dc5950b2e154428584b4a3c714d48f152d98c063f2e3d7873a9f2317d48394f178162018c081459d8a96167216bc2d71eaa3bf41788f74869f3a3c7c8822d1e7d0b5e16b8fcb05b63c5a16bc2d705ca3cca1a6c34f0a360d3296bc22d045e319a96ac02d1fdd4b4e2f082ad0c714b4630e82a721214b3e2e892cb208f411c319527d8bda49f2966c0a5258d49f62e6927d259700c47f752c988ea110a963c61505b60c4c9028262a58b01549625071862641c406152c58bde3a1616f831320ca081a2d1c5a30b4e18ca6ccc0a505aa098a6c6cd8d1b320d0c7424d8d867e0cf46c652c381aa06e2815c0df09ae40ac0e452c18892134c25a52bf8c9a114426052bd811e1f940c586090a5a111424052bb8a7a134c2c852b98a7a165a95bc06325254ad66788e79053a3d2a72dc26f04ea02b416944798082176423c844098970c842104c37989608b41138231186d312e72d822f0446312a959d2b3256a3d4272dce5b18754ad6741829919f94ace9598ea1051e343a959c28d0526334a958d2b11e1a3a6413c8f48a5634ac413d828d1cd94ac673e82811df14abe32784f50d014ab601e809a9d6f4ab475b8ce3050a332275bc28b1d6d4ab66858e9b05063c3a955d2ab050e0a6473752ab99d20a0466752a98446089c73c52a78bc207ea84ac53521293f2638987c29eaf32b41408ca89e333a5c683828f1e8d3ade14e8e669d4b011482547538f4e1d4c1a44e739ce63adc13f8e8099a3334475b82971d01344e78c8f5704f209fc13e8ea51f92070468952a58c4609ba72dc2291cb54a8e121904aa4db49b451e52a18bc23fca94fc5e103f14a7625b85510b214a6e2bd8590a53303dc07a8024a52f1f443015183a306180a94ac5fd24ed4a4e10d86a70bea1b9a948c19f037d4a3e34385dd0d21159e2b2856707614a362fb821aa5171254012461b8c36125a933c2df1ba503ae93380eaa51312d43c9851c81d703ac244d26703b2075c0b58488a45b435437241c1808a48b20dcc1b90ace0702943c6bb0d954a1605480fca5071394327867ea503264412a527f8a82164a93ec60324f71ebc3995279834a075a93bc5230a5a121293ac5cd1fde422410352738dd648a2938c5bb0d29482e048920aa1a70efc869526f85560ec28a1c0d1228549b61938a4a8ef31de421b526b89e204f2836c1a120d949a6357871f0d9d499e0b38ff6a4cb) (ReplayFast.packedGroup 6 0x1aec1de83d9032e136c2c186cd0ff6200c40281010eb64cdc3c5876f038e07240f183930852123c248840b02b2056c186810904c612a43a08435000d038e1e390b280ef160c27191c713d640ec47d88f511f210cc2468449099a45ac28192250f3a1e8c2ff905b0f061e2425a8467094a038c07280290c6202fca098076a38f161438e4be1a2e22f828b7c4d109692f8681d8be0a1f3136c24691c697c3138c47989db09b6150c87c89cd0b0a162c0e189b101ba1ba438e90a113be03fc4df848d08922f8434f815d251143e62c2916f09c616144ed88f309b61aec0cb85830b16070c4d880dd0dd21c744ef80ff091a11245f090f8a8470f340de54219e720a94780541f8b0a4da2271c4e3282b0dec9e844e3a82a138a856c409215a47b63b385550aba47b2a0ed0cb0d91506e2ef82caa34f1e1c86591a6a8330dec70e5417a3022c6aa0ac6e92141504e38186fca8231da420644e389c642aca0881551ada42ac8ad8b14a823456c81d89548e3b1ba490b45118b161442359c6a90dbd144624680df09a24d640e285110ef61c82271d03b0b0605542a3915b16f2258453f87fd0ff6200c40085130e3a1ec48e281770d66123403680710bfa2eac2718b9ca81f09e475050f18296369281dc6e921e10eb681d83aca81b160c1e05117961a35b44a54c078b060f1c3188409215a1d9c2ae911680d701ac0124a83980e2a0c4e4815d24e6278c1ee8da8a7570f349d550b38c620c049ae4a83980e2a0c0aa8da91feb0f7c1ee8b0c950705542a3927316aa1a7c2c186af0fd61fb4080875521962c8c1f3835115063fd47e3c33f2165301e7bd9273180e278c1e283f90d5242848e0865313760f7c3498fc71f3e18c41e689aa9adb0c2453a4c07980e05546b68da98b064d8a6b6d15b1a230f7c59d4c079ef6067c939940d07f21aa485086c12382194c32f864f16462eb40738693176235b46038fc71f8a052c25f84a11b5206cc688540da4e60f4c35491c10c76193c5918bad091a039c5d892d303e2145c3ce905b0975082e3b487b122ed01fe1db840880d705a4105807f01e2114c035540b8f261e8a7bdd2731ef649cc8f853a98c9e4ea2a04cbb107b22e4a917c1ed245d501e2d985c30d2147c68f8940587be0f6458b51f1a3e22dea7bdc5831ef547c61f28b22a10316b431b8275059905be00a820b02de41341b74f7b9ef6278c5bd908123e229fa8c8c5ab23213dee73e90a513ad39f60aa93629b3f0c7473e4d8d9b1a3a2c7bd83411b3d39f673e82cca80716c42e08690a4ef49dc0c55401843611442fa84c8843317dc10c53ff885e125486853fda44e2e4a9fdc00901b14fe6264865f09854fde05493f28d8f162c0cb86bb0d8d4fd615b92a2a7e7016407c526b811e49aa50cc04d14314fc621f843d088601042ec8258a7df195436f4395809241da0f1c1e103c60e529f6c0a901f14fae0a18338a7d3084c10a80670bed4f9e0d58574a7cb02dc13a53e3851a3ae2831c1e503d20b22256c33d1d1d0cae0f5832b20c512a62548551095910761f9841ca7c314e428353df833e1b041d853dd8f621aca9edcaa1276a2b729ecc04902a14f5e35d90c2a7ab037c25a53d380b202529e8c6931c394f3e7c483431d1d4f362db8216a6f3094c9bc8258a7970a949dc53c98bc64f1e0238444a78b1aa437251c58b1647129e1c5390a862f029e0c5830b162d2c5b681970d7629fc27b85390ff6200c2af87a52506140c2198b5ea77f07bc74753bd899e4a6a8c6c6eb23194eee2f081fe98970f2c37583ef18954ee605680d8a76b0f249da93b09a274a9468953b786421bac21153b583de20043a78348a767099c1d853b18c620f2436453af8bca41da9d6c66b02714eae3498f88a75313ac262518d8c9e46329d3cf131dfe0a3473a53a5970a17fc550442187e61bac21053a38bfe15fc219837ca52f144c3575283891612343e38b6a884f109c94b518d8f8e4a0c2b784930c1246329d0c3ef202546ce8d98258a73f0f3c961539b87e61bac37084210d6a4e6a9cec3e521014e6e1db90b49a270f9468953998dd639629cbc6eb1f310f0635d83c0a72b18d42e251b3a366025a957d2af0cf5107e37583ef083d0f061e0924aa727137426789748d9f18c4367458f80da163a9c8c15523b14e3e0b0910ea29b2b548a6416b83323fdc0eb80a902d54e3629f85930f761ec488c90b8a717407c88053898f761ec489d53878d3e14fc357538589ba391a94ac6a907e605941b981b9031206342a69294a707177c91e5381889a4d3294ac03b083a0db4096823b00ba0262363d0cb2036160c29c85030d8e4a529bfc5e50d214df62c1937b8a7e164c27b84fb0f72432c3db858b0b06065c35d855f0d8f126c363537980ba086a9bbc08f0a9a06e49a19174a6eb132c9a6537381ba07229b8c44f26994dbe26585fd09054db62bd927ea6d744f488dd11b24fd4da60cf80d5079a06fa9b3c71f0d594d960cb83bd21794d8e1e29361881242b43b3855d21964d7e1e286caa6bb101c84d86c8a2b74b4c28d915aa6b7426c20550cd8012002c07c44e38a92138c8664a7581ba0f7c53a81caa6b3123406f81c5233612d2234c40d08d20d429abd09b081d42ae1dc90aaa2cb0f0c186840e94f7065c1ec8a7a8aa7154c8b2515b8afe456a9aac6070c1644326a9cd651a96)) (q (ReplayFast.packedGroup 6 0x10d435783090fd62a4c58681010126057430691ff242a072a358c51b0d3e445a24ac0e304060c3c0c780070a9a04140e1897701ba0f7c53a840d0a1e146428d815d0eca1da4941905b0f6245bc3588b6b0bfa193c3e3849509ca47fc9f9901492ef080c0c78ff5138e2c320c7c9b30406063c8428b928ea71d4c2878a7a831f26cc0718203000e49cc0c748f587be23d453a475387b225da0c7c57f0a7242143a98aa1031e051c7978b168ea742142bf86a9061e34447a786e707a62c5c6d487529e9f1ad41e293570d9534468f8849093670fe435491c1000e080c07189b318ea407c55a4c759a22124663a850f0a161242797d1af061236a628d8a7498eb0c3c21a851b0a2e12466b68491137126ce1fc800721421aa40718203136631d480f8b3698eb4704187912c93670fe435491c1000e42841ba89b3166f470410180e3166e0f7c5494b37966e2f8632f86931f892cde268864f156526ce31d80e304060c3c4d983df138a26e406f90010f2e2a0e3b783c5081d271626889b98c9e2cda4d9c0e304060c3c2bf8539086a146c9b1497794f623d628d84348fcf143c21a475397264ff429c8147086a063c1878aa08923037c24684908e370aac9dc435186120c3c5494203a4e6080c5aa815d0d3e160c0718bb1268a489c3f587ed02021d548658b2301ba0f9c0e68fc706a1080e101927301c604140e1871b16f61a4c35490a107f24704591865f0c9e03745d680ff09a235c238dc58314fe1fec5d884f7238a122c24687c71759080e9398b9f0a861c6c554820316aa1a7c99d8bb08e374e8c5d84203a4e6038c5cf84db0a86160c003837504062dec5d886930866140c3d0880127621fe418c93f11fb23f3c2afc65f0a131aa41a9c3f92381080e071858324e60e0c0cb8a7f0ff6040459191f126e5056e3f587f50eaa1dbc1a8833f0811038e93980e312c625ec29c855f1242056c4a5869f07ba057489d87eb0eaa0d4c101894082b749cc071855f1242056c354897b12c61a4c38d895721420fe48e0850912811c6e27b858321da1fec8e2848b091a1f1c4bb455f81c625ec29c84f70b06001c0ad854d24e6258c2c580930abe252c34f815d0d5e38343f584310f52111c30684848abf157c842895682b7038c4b6815b12424e8c4bd415b81c625b42a1927312c6001c4bd871b12ae157c0ad894a8abf0dd41fc89410d260f7c7c640e381c623d2284c3df060a19847aa437d8d3e49a2071c007038626cc0a3814f01c61534047885306fa142429c857f0a0e489c3ce901b0d32146c34f81010fda1ab42fe855f21420fe48e084f10cc21f9c09d813d0196040a2afcb6b1fea2c341e290c301ce15740e64509800e26cc0a380e30a9a053c047885306fa1a4c93983c50a122ad49da8aff079a4eac59d837907be0fe47cf4509878a001c047901f16da1a7c1ee815d0a121b249ae87fb10020bf43aa874f0f620d4c1a486ad040248ba284c63115fe0c7c06a926a86fb023c349837d0a7215fc28392270f421a7c4008509203e15fc29c850720361fb435687a110020f143a0875315424f6c117822d063a31d2284c74116950df62c58b9317a2160c35d81970e8212343fd88010abe1ec4284929681c7001c4d98693029e051c9e1843f137227142bf8507244e1e8434c869f1002038c85083f913d6470432f866106fa035409e81811c390df61be93b115e5038e0718b5f079a0f142198fa693d70dd470e49c5937226cc3498147078a271455a93b515fe0f3418e8b3b060a3d3a4e2c007137227145b689d387ba271e0ae8da8938b0f141ba93ab138926e600389b3029e10fc9e18693028e49cc4dc857f0a0e1e8440092091e5d26e69e18b932812160c3a087fd032e1fec28d8513020247140e6848b091a036c9d48bd09367001c939878d000e4f0c4d988f9138a038c3c5837d165226e4579437d8afe10cc281837d0f4217fc40093b10339038e7fa89c70d3e4d0459480e315e5271e56880e31619271659d8aff13730f141ef90b293674f0c4d9857f13722e149a084330d3e0df49e0878b274926e62bf84f70b16065c1ec871b1e5e1aec3fe86c70ff6157c28d8721091612340e68bbd01b64ea24d9d3c31782498c5c9878b0e822ad440085ff27b923d69398583000e23d40a3814f17624f843d0880127621fe406a89b3136f0c7493549b397621a4c5cf843f241123d63c68583173e150c47a8b7b176210cc28187a110024ec43fc88f9879a4b0a47ac54314fe481c4008b550f621e2c8a98aa890a71134273934c831f05940498375031d1e36880860d0fc91e2e1ba8ae48f0b160c1e3924a8e83160c87644e381ba037c4db4007a4e6001c54144a98ede401a252c44328361102248c1cb233645ba247c78d0d5d10d681b86ae885343b484d840883c7189c24b41c789a2129a0acc309023d01de18489ae800f45c45f084e300ee001c8e389e902b2273c37490a11366078c4e04007a38e27ac2c180070dd2071c85084290866140c3ce810120b643e44db9181138910a64dc89c703c70c240ae8a74838f27544e9843321f2502c28140078b06001c876415b8d3e4cea0acc0df091a160c2c5819707b21aec0e485110e4214543bd40e58f62214a003c007077a0f640cb84db0b061fec401880502024cdc3c2876f218e072424d840b0a3204342334007a6ca) (ReplayFast.packedGroup 6 0x15f493f87b92196406c29f81cd015e07c4680814711f21fe49d88ba485ff0c7c09e41cd8a2a0bfc0e689f485ff14541e081cd05fd25de2b881be85ff15f429f89d114fe25dc40190fd0f4a0fcc3548c7513ce0c8434989f30a0643a42188147273e269c375920b1ef2267417f89b498eb4aec4f886eb23c114560e685470a2a2e2c9068bca957b18ac670828b052e3bc2210c6a907e62e2c19084210dd60f3c3728af91a262cc23aec155201a071228ac3c1039a15f493f87bb0f621ee4865854714fe47e43578699168a0c849cd43c1839a02bc4ee80af039a2e9c0578b750afa314c93f41cda4e63dec29f8583015e07341e089cd240e26fa0e6cf7b0a7e160c05783c1139a065c53f87fb10061aa408090fd0b22136426789db13be11343e3864f091615bc3739125238a0f4c06d851503990f067bd853f015e05549b687b70f721eec08090cb0f6244646808177028e01b434983c11c3a03541c081b9063e0edc0998abd21691ca62be87288783160c3ae87f918ea0f048c48b789a23133c5bb4d018afa4daa3aec7f9281a2de427d86cf0d5a10c49b743938eba0e4a63acb73281a1fe238fc5390b0244ec38f90ec95c3150c5704be190021b2259dc045015a0aac98b8270966f41443194b358cc21b9a589c3df16092c2ea0e87b896130c342054ae98c761422550c09102792a7e03180f894eb133457449d38a7e1eaa4e3c5ff0d59271636d8f9692ef25dc4e147159c1a116438a49778e4e27424a9d0350d5923d62c090ec90eb0ef435d935b0d9512ce18491de815f02bc3c283c5210a1d4c1e983df07ba12ca439c5590aa24d7a3d5c57d0b251e9e2be861e89672c4c58486a9238221d44398b310c76193c29f857d216a2cb42c985590d721adc3db87b90f761f0c82d90cb0f621dbc25986c90d5a1abc20785c90d3a1eac2d487cd0faa1724301830b0c65187e29f90ae8abf157c85044978aea187c24b44178296105a3c2c6930dd239623a9c3c508121da43d88a7d2159154e31880bd0aa61e122b3ce01186a08ac6e140e58a1e03920c7c3df226102be0c780af0b06001c29f85930f721f0c865876f078a29fc4a98408815f001c2bf85390b261ee436391890f861dbc0c783c508120f7c0578b10831f001c29f857b0b261f0c3b7818f0ace0f144e9840907be2c2a0c7c0070d2613ec2bd853f0b261f0c3b787bb0f621ee486583c50ea61e9a057c0070af614fc2c987b9219602bc0c788f514fe275473e895387be2c5247ac007015e063c003857b0a7e164c3dc86c70f861dbc8ad83c508120f7c4d7418f8d2610040c794190acf1a4c72c855f0d520fe472391c11c66133c32783df1669063e3498401283239642af8976815f02bc34980070af614fc2c987b9219623d40c790ed16920f14248418f800e159c0c748f5815e153434980070af614fc2c987c30ede059480f88f5138a2a7c1e28953081e13c41878954938b0f6480349538af614fc2c987bb0f621ee4865874117ea1abc7238699099e435c5c748f582ca1534003857b0a7e164c3dc901b08024f843638bf5028e4e2c0c586a921ae14c423793851c8e133c4a946b1832e0f6481540af8d26001c2bd853f0b261f0c3b787bb0f621d4c05745678a9a001c2bd853f0b261ee480d84010a0e051c9a3852d09f639642188671090a05fc70e40af815e153434980070802159c35888f5011e1e340a781b3269a04f4296831f06f22142358c007031f0f140c74567815e15940cf854d000e15ec29f85930f861dbc20089c50d624e2c0478c37029e06d40d9934d076604d409e844f21a202c417e856707a610324e2c69312ee001a4d9c4cf222925de27d8e471cb2127472886a907f21f9e32991c0815f02bc34980070af614fc2c987c30ede1eec3d887538a7e0f1472c86af0812197c34c83d3238102be2a68693000e15ec29f85930f72432c80d80af0fce051c0a7850711ea023c42993690ea6133c72348f5878a4e1424889488fcf02bc0cf8693000e15ec29f85930f861dbc20081bd0f1a0edc1e68491031e2b3c8b28948831f15ec29f85930f72432c0c747a79c8e127436444918a7e47f2057c54d000e15ec29f85930f72432c3db905b092202bc0a786b1011e214c9b4934d0a56111c3a984cf18a218ec1a94753a7622bea358c6931c8e4e4c24ac64f0a1102be80f849102ca067c2a68693000e100488081bb037a062c1e6808b01b202bc054918b2726391a248c693000e15ec29f85930f72406c8da819f000e15ec29f85930f72432c0de83b7031f1b2427d849d1c8d056e219843481c712348b7400781c644e400340e381c6080c0c7815d1ada2cec1ee815a831f063c07184950405063e0c780e304061ac4248818f01c6080c93987530612421458b47538ea62e14219843523e2438c3d34491831e080c07184910d631ac41848b3a8d634f0c47a8b3a89231aa41fc8491238242840c7820301c61f9c35882fd06120c344e28a9316522b1c4dc8be127e20f3432f84031a011f9e354800707f212448508375166d1ac635483f9238244b48504491a382063c071820309220f7c63a93a3165110d629c857f0a05056e0ae869f0a7215fc8d7815b0d5d063e0c780e3040610d424a815d1ada2cea24ac1050d623fd4586911706121f9a21ac495031e001c2a680e30406041429c8ff50d62)))) (q (q (ReplayFast.packedGroup 6 0x40de1ef8b1899df135c2a8ccef0f6e1542815d27306f5407e29a92368a0714d42814acd8d4a2b32806c53f2785141629b8504a017048c9a44ffb8a9a4d0a7fac62727c93f1e2a390b89e9f14e49154c538afa314c3d54b3981be037459c455181be135c7a785970aaa154428581c923364f527cfc0b1153d156e06f84d71e9e16541e987b70dce040482d863b0ab53e5e07389429f1b0f142054f7b89ae33ba7aac4df25713d3e26b859519de1eda797d11d0b2d3bc614b8cc89cfb050c9ec432b865a0caa706d0fd0f5536a62a091fc9a2746e425a4cefa0b6040406f81cb0392146487f4c7582aa072a5cec5410f552e3e86d859682b303740ac4b7f8a9a4af25aec60916b91c6e022871a96d314fc89e430787ca2d02090c30702412d7630285c4895718c42554b4587762d125acc4fd23cd2d1e1438efe968b0c0420546cd8afa1b3259ac4d717352c4e33593ee8a0715e428143ab87b20eaa584c3bb16112b5e306847e952f135c06f905b020215742ac91b68ab72a5c26b855a9537037c54d4a9d8a7e4e243d54a9b8ab62a5e28c84b893cf0f9439449e18afa29fa4cec1971339277e82d92c093b71714812912693a315542c841c5838a156c2aa905b0f6e45f24d3c72502021e4c3db929c933b03748ea48b7a3724aea459d10b21d5227e29091ba878302ec1e04853a6721b8241bc57902964e323f9c4d916350ece0cf83b28f670a146ef47a19b86087c6eb4715853a37ea367c76d21fa4ae2363c7e90815162e3388e2e8a27402c89e8555223512663b1873a8917112495c87b720b6458a22cc007156110868e1876c883f0124825441d8f661f821e7c15d07ba072a1e0c133027a036c26584b487570f745894353800e279a18dc22525dd07be0f581e90755021e02493ae80d701ac057808703de27742a584f322a1080e22484cd08cd07be043858d000d01ae057806b2176001c5d2406b8b1a01aa0e6c4cf01ce4002078c6a907f243ac8e04087810e02bc035820301e207341e5841e839b2e2c393842116c903c604380af00d6080c0e6837316ca1c9c6258b8a810f02bc1e0806b810e312c035408780d60734043854d011e03c40f7831b229221440a3814f0a5a4dd4860431b8a9a15f429f837306361a7c5a286bb077e29fc86188031002051c3d287b1106e062a18dc54d0afa14fc9088e0d0c3e051c21884cb21e907be078808f0a9a15f49be831b099607bc8a48851029e14b49a6431ba182051c1a941ef86ee4cc41b9808f0a9a132c267907b0d3e0c8443f918d168d03c60f7837301e210720f7c08f0a9a15f429f914910a2053c2968165269a132c22c40f18afa14fc1b980f10e4e29fc3fe87fb0a264714245848d0f8e2da2078c37726620dcc047854d114e2d2434f861f0996133c1909135027a2e3c0789174810f01ac0e683cf0d26021c9cb857d06e60ddc18d858b168a12640f7458b8e4e29fc3638a96893313dc2be853f0b162d1454e869f02ba17fc38a431b96fe1c9c5ac40878afa14fc575937d1142227c24c808706364e7c06a8147029a430426584cf027a2e043678138810f2b5c9d888030f4a43a40a3818915ca021c54d904b277d12661b98b430d3e1c9c89d92270fda051c865939f27622b5a1e7c06b039a0f3c24c8b890e4e1e345b1449986e610765b1872717110f3e035857d0a7e073424c87a10b221ee43dd90cb0f6229fc9d8913b15b62d2418d83cf08391e8626c8b5d0f1b0fcc9db44998afa14fc1b98b5d09b211662c8861f0f721a7c8658a7f16910d4e19084f124d6034467742ff811a0bfa035c53f039a02bc1a98147029e053422c8499218243a4265901b0f421fb4400913b00d6153404791dd269a14ac22786ad0bfa120c91e85b322ea04f43c68b510fd71b0485083f916691e369d889b70ff101ae29f913b09961e3445b88b917322d4426989c717462a94046831f00d6032c09e478d899615f429f8aeb099e4ec445988b517361fe418e80d5206204f4367c0ed03a112662be853f174a12645ce854d011e214c5d584cf0b221ee486593b10d9d12662be853f09b216443dc87bb21961ec49d8913b0ff22d4c06a89c7154e023418b855f027911662be845921d21e844008a7f16ea4ec424c86cf8ff203544db44598afa14fc5bc8ba514fe200c87e8591099613642678b9d17561534047938086a707343c680af039a14fc4d3899d09ee15f42c5835317321b3c5a8869f02ba44ec30f8e0d0fd611643d446cf8afa1e2c55285ff0d5a1fcc3608ffb07f243f437392bb0c9e2e8a1a9c8f90ff20f242be853f27622bac36786311002133c3d88b9b22762d3c93486990c9e0d4a4cec8f90ff215f45d293b10f1a267440149a7839a02bc4d389d10f1a12645ba872716a127462be878b271612645ba8b99154a29fc363c5ff26cd126627b857d0a7e2bac5b98a7f0d8e1fec40187b9238a1e942c884990869269e2be853f16f22e943938a7f16a6200c9c5899da1fa44245ce41ef8d3e187a0e6c1cd189602bc0f783c184062e9a0f7c1cd18960f040e680af03de27740a3857d0a7e278457590e92182276c3d084cf1002277c9d887f926d2158c3e341ef8afa14fc47c87f913ba0f249d8880321fa1e942c884d913b61a4c4f084350862127c9058381133607bc6818f8903ee3a3a1e0d273078114568258dc08783) (q (ReplayFast.packedGroup 6 0x4902924cbe5224e47fc91b85e104ee3304920d2710c7147fe8ff8cad04f232a28ffc28f04fa36b2893cbe5246e37646578277050636bc2f0863924e237fa5f2d23704ee49045f29255224e06dc0d792490c3218e2893d1ff04f6449a92acbe704f22f8a924c5dd249237fa925c457012d49262ee82791b812f969208277246e2f946ec8dad051a377c0db81af0c3218e42ee8deca483070491bc2772456450c91792371bd209e46de80452482394291bc277052209fc6d69235808a49046f6522f84ee48ac8a18dd91bf60a146d78045248237fa915d22b052e0a2c6ec522b9bd209f46fd5143995e32f413f8caca147117c85144a7a05a450a1e0c449091a0f0425352258612102a911c5bb06691b3e367840ca43740a400c801f01f945be246940b22dd407622b843309b632e480e8e36a42f150c90d5211886648363188e3aa4134464a08520794fe1fec401810121fa431c8d7c50f0f5542160cb8728832345cc0c84fe58b9642127ebc1a50d820fec1d84f1b8be2185417691ae8f8341a439e8c6b0b4e1f0264dcc9b1fca117c7eb4c5f9e36117c62f4ea788be3a9a8ffcdd91be60a046d751ab9f823c4c1768edc82c7058c8d54b4587ae2d128a7d14f0b254266822861d213209ca8b4c3dd07b22d3253dc6931c591ff62f7875f8c2641fa3abc15d14f50ce627f83388aab05840e9439181aa0b32072c6bb078a0c9c34f80e50aaa4d7c3fe87fb0a1e45a2072c69f07221d5c072875e9d1f067ca114a21995e041c61343ab8756399451883d7144139961ea83db14452b1e1a08e8e9587066441f883d2041017e0b1805e95831a4c6ff4925924a36ba55fc28b1cc924966ec8283195d16865878a2507c62c1a2cfc59f20520ffa2cfc16502c20ffa274cac70dd22b245628ac124b62afc2199139133e14ec0ad879d0f46416c3c1859f0aca13a42d085210dbe18ec3278a75158513a627489248b3f2b14560925b157e10cc89c899f0a76167c90b892589e62b0c4928071040542e685090b9254a1b7a8fcd1f9249248d477951f99cf23a6c13f8e668347068c0e951f1a79e36828f0c24520b1475601281a72765422632491bea0c315a486b497d830225f275bc02d041242247f74de1848237824f3c2b5254525f601e824d02524f4a4bdceb727d125d62e8829d259525c6170864092c3058499a416b808605aa247c48f24e625824b5ce0d100525560cb89e68843108420549498afa24362a090dd0b2523ee1ed8408891f25f48ea890d091e0664879894923c225548ab88fb091e47e44bd493f877a0f5c204448f92fa123c486893f0ea51c761ee8752891f123c8b8896b0b0a1ba438e90cf0b3e25c44ba8523099611242469060891f25f48b8896b0a8629e44a4869f091d479e2be854108422ae28f0c94912f621744be51df89fe14c249fc3df127d4756057897c87ef0fdc8bd51c39f7a3a841428f12971f15045c78408a0ab07bc36086a9076241540d3507fa0fe1f028ddc2d505b60b646e48e1b1f2234da8dbc5f320e5424e24e845d086d152e2a585a09b6b34bc6da82ef1b593dfe25884e087170d046e04385871238841c2838b1bbd3ade1b090929bc30ad40fc4389870a0e246f04dfd822212c449e4d3f9d6e37f49338d3e9d6f3adc17382f91b8d3ade69a82e11a613a1e98e89629b4b2e7c26a8bac9b3737cc10f8dca9b23364475b8da5067a366a6c8cd911d3e0cfc7434da59b4a3ade1a183411efd3a560858cae9b47004c00580949b1f3adc955829f051233123a1c743006a00e46d147439b1e00dc74a470981d21c243a151b58e761d148d7c207000a098a8cdc16d216615cc0ed518d81ce05740e5512f8a8a44ba89ac58127ad3e0607984eb22693a2602c928482e705cc282441188220dea6d3c35506653676110822b1d95364e6d38d9d1b260cfc7444d9d86860cf46ce4da79d42369c1a08f80a317322422f8fa8a2d7007400780d8a2b7178c8d644c9892613228a9c015003603f242ec69f10b93f262ca8fc9023d430e8618db0a0f341e4167904aa293200c87e91e2a27b1a1c19a513582c243840e9813b03420742898c0510052041c03c512d8b9217bc2308602a24f36cc13c8ddea1eb02c413a4ef1a1ea3bc27c4c62504e512b67be84ad1f11446e0cc8b58a22f1304262845301f144568208013042d442601f81fca20308b496550ff80aa0b7c10350f99cee3a341138e5c83af06640eb50f5a1ea43e4146828f1a1543e687a8cf905324ad287ac29b053a0a446784ef1a1ea3bc4663829f25693bc614a8ef0a1eb39fc66782931d35430e6f8822d1c2d42ee20d8380a173189413745958af613742ca50b38d521b9a857c52d03a521461b98850a15b1b0436f500786ba401a842c45f086d40ce15693baa00f08d41094d01830a0dea575c333066a00542db821a95730f54803485f8c3a424242ec53f24a90db629f836d133e40cc680436d95360db455c885d0e4e2aea42eca9b06da2ae434f8ac510ba051c7a7485d95360f2c562857d06da2ae434f853f10be21745608aeb157e4ddc49284dd0c3d2a6e05787f886db05c435483f306da488a211c3cb1c590db637583f3133e05941b986a906da42a437285f5202200540a68217031208ec21149d18396072428789d0934f416c0808a9a89731c944d387930a1612e283dc57d0b29) (ReplayFast.packedGroup 6 0x44e446d47f791ba49cc45d80af108a45ec93988bb015e21141fd8a79114a22341de86bb0d3e1fda65bc1a516b12b1e7be8ac71b4132d61259108919303f481447b38f664a72322c4cb23ba2322321c56b0a61169e32185a70c8931ae31b939497d71d8c3a2425f8c22097a593c247275d2bb62be914914fd1ea62c08a7e8efb4e248f146f38a7244ea28ec109182113de05493fb25090f06266844909ee15fc21986f30f5214743c3877d0f260f024f3cc3f044a397a3e9c3c923f1151636083b484a309448f9825882ef01c42a2920902ed1e560aa8d6c8eff1a7c7a7450f8a1e431a3b9c3fb24f10df629c837c8783080c03683c08ebb0ff49e2472381be135422481550e4644ba385c53708661334224877e8327064c1da40b381664fca384ce0317d6383a378c6a306691a860178fe4868f052c1a345a99d9e08b4761455787ce4632175cec51aae0bac77944f99b5608b46e744b7845636aa21cc03d02a1109e0c2817d0a61109627291be882701bc0cb875c86531284967426584ca134c8a5426595e6133c57641f7872e0cd203dd11701fd00de03d8037254507862ec91ac81d3029c17984b10e12099201bc07b006e2644709407b806e41ac145827f05124ad4315827700f64a747118df30482412203dc07b01d232dc3ca904881d347440fb85e7202d01ee03d8daf1952109c0f080e9262e3082104c53106c608620a4c5ef029103a62e4846101d234bc20982091b5610641948dbe883317b430187cb20d20bb40ef420984720822209c21d045208246d540e9814e014408780e883c304140968125026230846978db9014e0144074c3291b7e0bcc258900903c203a2194c6611b8505263018fcb18d501ee0a4807a84bf17c425880e90c8207863b1870a829307846fa87d3195d00de835828b04fe4ad413b8ea5006e052403d81e1195e4cd46fc41e1848247840fb8cba80f736bc03d8dba82934a8c01b8e1720d60a2c3158277025247848a1412984ee4cd203dc6731b8500de752906b051609fc95a8277006e117c22d812900f605240fb904b007e30420a4c241048e309a03dcdaf1952308420c807b258104a695a906b025200dc22d8db904fe10946d74129806e117c752906b04fe37c44f38c2880f704b40988c2c806f3a94835828b04fe4ad403d80371b5e07dc657403780f63a948358037051609dc09481f72096279c0fc8009182216ac10b8cab027f08a499b412984be0a2c309827f03c209dc0fb8149196a104c1918329195617bc17582ed193e04a4608802f045204fa194c149196a0ca464f82f3197e17d43319311042d0ca697e835d1961052617482f105de32ac65f8f91193d00de03d8ea520d60a2c95a8277195205246d582091a5e00dc1798db51b7e4bfc1ae92a2806f17f419482170bea00da194c4310012004c02e80d9026236e4241849d164d00de01b8dbf06521274213cdb9084b19dc6e143298b9e10dc2f686130ee61eb431f42098152049454f832307e24bf20a4d06b0516184c13f81e1256a17bc0a48209184208a4213933718d6097c176813e84134ad4835828b195201ec7528277025a498c6d84149a56a41ac1458ca91d4a00de01b8d7c80f73a94835828b256a01ec017803725b2052413f82430411052613f84b7184d01ee835827f256a01ec2f785a900f617bc2ab92b500f617bc0a4407ba0d609fc95a807b065216a403d832920d60a2c13b8425046632ac69880452549109695a807b065205266d58239254501ee10e84271d4a173c212906b0516078495a80a718d61a843e587cd0fa21dd437f8439224e13e4028807b0de20524924823325b332a46bec1b11af9492665581b11afd449e835827f224d1a8610e92488b5336bc6e382351be1155e12082331b9113e627c8c230466308227cc23b048636aa213c5cf25b10ca610e8427266e41ac145827f256a09dc1048329096f36bc1238df0884f0874835828b0c2609fc0f092b504ee097c17582ed027e08248938329848632a4697803b025a46a2104cc21184e0904614413f8b9e109402992490f961f343e890690b521bc43ba86ff041213e48498fe5087201ec03c815706521a8424d853b0292047c386871120b604fc25b8557084e1472924c5cf0c053a96835827f05124ad43158277253a49246f980451d4a08741218245046630ac7138dcb266e0bac69c92a581524a9299bc5ef08be173c96c81de9d4b18ac95a8ea525394956022923584ee412a752c2771d4a49224c8c277132141ae95a8dad246a495495a8dad04ee41ac6f6523584ee4ad46d6862b245648d48a153358bb6474298ec277007e412a98bc41925830934191405b80b605fc04a52b5850a4aae3498deca54b049406c52a39b620a146ee5249a49232cc656828919794a766d68dbd051236ca3d9d29d05361eca94ecde9050238a294bc24d251306041c041fb807e07ea941d3eb18b606ea6f0cbe51bc24a0c14582831b7a19b46e152839bc22f946d6829d1bd219b46f75267a4ce36b414c8ddea4cf0a1c1418db2a4c710641914de184ee2f9493392631bc202ec95081b89bc317846f08ddca4c7499c9318be524ce0a1c2f08e2d1bc23872933c6931ca20a2c6f652638bca09dc920525584823772924d2491bd20a1c7145249853e0a2c6ef4be584ee48dc5f2912723fe492413e8ded0bc2))) (q (q (ReplayFast.packedGroup 6 0x44e4456442989ae133c409407580220fb4039842900ea207c41b88a880eb01cc008842907da14fc3fb8199115215e403a88a125761eec3d890f32276220203ac01107da01d442244298b820fb42d8868f0d8232dc2bb853f0b2629e43dd87b107f61fdc215842d22f610a4267912b0a4614bc8cf91050c76197c32c848b08fe119c8bb88888853222c41291e511a500461f680230022006400f85bd106a16643fb884b0a7e10a43be88468b7b1fdc039883b0b32212c2de9403003e00642af90a10a120fe495e8103106619842a6884109a63f146b882e31ecd16f62cc87f71096206c2149199108d166603988db1075162606f80e710191436267857b0a1a145c2c891b918a1154629e8a7520b622922a5c7c30e26046a27ec30909df0f6c20644b9a1ce41ea25ac66d1c910fb61f688d7096a01cc45887f70972239c61b88cd099a13bc8ab884e89df12d43fb8073116221f4277801f0032070c08184f31a7912e63fb8073116212d41f6887d09de235c215801f003219148ab810311c634ec21984b9119913be06d80e712c2213a1f6c8d700e622c425a84ef11ce13f446687f7099e15ec4178541091a12d403988b1277a1ee43dd87c30f0e44643b783ed118a12e486c889510fa05d41ed814708120edc47c854b03710fb63fb84cf00e622c41f684b88a97152c43444b9909e12d43fb801f003221f408180e709e234f21f6c3ed224649e406d84b90c76441227ec4fd11c5152e05d84aa8a23380c1a08db089fb13bc47388d715ce235c219842b0b7a16c40a388f910d218e490644ef91ae10ac2de85b1283e40bc4348639119a484447144b5896a01cc46d88b0896b007c00c80fd096912e62be917d0f6e416c25c44b5896a213c0398773116112e680088d6896b12d43fb8073116213bc47341c582aa037c26b84b9038913be40c882f033e135c3608b590aee13bc8be44b5903201cc45887f7096a213c89c88e709ae238c8f184ef8f6e269c7bd8ae9112a0f9c43e44b580e622c400f801901fa2582254c3730f19119e2158825104620a426684331f9d11263478e1c8853133c421407380e6027e2e085b10d1e4e6204dcf0b1dee0a3473540758a7e023c322932f0bfa01d43dd87b10d5901d694d91e311a501ce039809f1406026c224807500e6209c04d844900ea237c03983bd0b0210a2232d09b21d911262248b7f0135112604f809b00e6112423291711ffe30dc4498859102a0c3c42287571095119603a88930d3e2ae43b487b1268a237a03ad02f00e9112604f8a0300e501d62158011085a00642a4859909da01d2209c54d119d027e039841311ce1fdc04d8449105e238c7fc87b70202027c42791e714f22252224c8e311ce15e429a8fff186e216c40c830f09ae16443e184490d62213a224d17b07a6438a209d17101350486425800711a9026e03987f7003e006404d84132076048407d91390dd217042d8868f0892202440d80df1af511262e085b10d1e004400c9139012e1ba4855880b00e23272209c09b082640ec4084413820a026c466858d0242210400388c68243007c00c86e9219e148c464409b80e6026c4658a031199026e3fb812101350f0613e8cc2871f3c4c7a8827f1f790486269857d1cc1026e46a87f700e6133404d881509ea04841c7845f078210ac00f801901fa35ba1c7c7f711ce205426684490826150c3c88781071e119a209c4cd091a112425a83c181c221ea090c8df0afe1c2a04dc5b90b620484307885911ce17fc26685430892026c3c8878108ca0e3e21988de8137239c2ff84cd091a112425a80db000e212c8148e4f1c8219dc04d4121863e133424688e70892001c425809b20523fdc06d83d3096a12a43cb409b91ce150c2c4815302da224c34f83c111bd01d604a848080e7231404d88c30a7e1fdc03a880f09ae1f7c42b857d0b221f0c389807302422082039c075108a01ca04dc0750a22203a039c075101e1f7c42b88c50fee20fc06f809b104201cc89c88c280e7037c04d882109fa10b426b855115860f8c3dd88830f02233c039854d1169026e2a3841280eb1f7c45d88c30dd2215c462842b002216e42d880190a9613bc41088b50c1e026c1c785ff00ea322a45dc7df0fee22ec41f806b118922ee45d88b52662208446288bf14f222e444184cf11b122ee42b88c509a64ae43dd87b115c222ea561d1e3117d152e279854a8fbf1f7c40787f70856482c45a8ac3118622e4279842b0b8216c4266838f0d1e3f3a561c8b90856482c45a857b09a6398246ec3fd233523668e791e2917729e44414599885610b42cc47df8fbe144446145998a9213b456b451191721fdc37485850b3222d426a84490b3a208435d81050022007c00c85830a2222ec41f90cf0a4603f40e948bb832e22ea288c1950a222b0a45dc15526b11f7e3fb84d70afa1f7c7ff8e6111691f7e2be87f709ae2314410917d0f761ec48bb8883104221bc3ef8a79107d0486037886f01c204821c4ce210712381a452c7b7277922369968d8e908b058490d47e9835a419a288c1550a211e0e3f4840884071e0c101482787ae21ea3fbc8dd24e622ec3fb8845104e229453c888d01cb0f54072482791b623623fbc7f7104e49cc45d88d92156229446dc6c10b0a067c5ac48d991ba236c3fb8827106e236265fd3450fda432c47a47f78fee) (ReplayFast.packedGroup 6 0xf5c5fc8bcb227216144f98a7916c62f340ab8ab902ee1da43b58bb722321c442a4933d02ea166c5e381470996038489481ba97f32cbc5ed8b8907ae0c24205876d21fa274c5e64bdb97ae298c2948bdb179514a61fd86c1033216147fb807303ae14a425f4bdb86122f5c53183fb22f627cc2a090ef0f552f5e0578bcc96ff43f45ce4b5996b22dfc74c829f19992dfe14d829d1a112d6668f8eaf05323ed25a3c04503f92c9e26c92b895cb3224750822f1f710a2e6878fbd05163c4a561c64f15852b362a0914e958703cc27584c5224a15c4857409b81362b341408ac2959b2b3474b437786ee2b9257ac0d1011e15349b89174862b0b7c18a885695df014c2f7926095d731a41408c5695d33c441738d50907720ec7a88b4719f920b6217882c95c33be467b82871e912b5e13e82931e1920ee41d8f13052633b2566c09b04f639ea561cf0b04f23d1a55fcabf15860a041468dd8958736bc13d8dac957f36cc6ef82791be52af69d38abd281e3d4255ed23104f63a0a501c42d085e13040084273815a09ca413c57f104d09961328afd15ea136457740e98c2a03a2416c42d105a004241dc27d04f6343a41bc83714062af413e883a957b280c787829319d1280e14a829704fe338a419c2df1d791e863d08e00905b13ac261460f806e1c543078dfa8e2b00dc6f4460f84f236f22d0c5a10c1e36f41478cbc8b4336bc38a8cae84db20b42d040b584da46c405a81d2905f20cc41745a18b42280c14e8abe9407331c1428cde8aeb3e242ba4393832e0e4c8bf49a78bca4742458ce4b1c76116c72147dd87de1bac71a4709833e0ec2341c6bd0d061b9a1c3c33f070e38743ee8388870f0e1c19fce0f1c061c2419f8d83010e38721c4ce0f1b620d0c6c143879c3a413400693ae870b0e241c288b1070e376a4b0cf3b04563a32492c0f3027119160b0818a8a97152c8f145a1905a39fc77d828319f111a618483db08d109be8b48a3d07aa292a0d4c27123ae09bc0d4857487cf48ac8a143ab853a1912183c3ab0b420c1c1f083e7147d0c1e1838a32903f0fec40f48f9816203f246dc8db185a34f40868df691b7236c08881191835236e613810f1a691bf66fb8c2d022632e2370c6e70cc21b82060c6fd0e06030246cc5cd045e3fba131c0a504420a0c13148c9824a4a122dcc5b919711bee02981df08c200ac37d48c78bc20b0c7f940a784fe043416c80a7240a0c4a462d1db247614d429d8a00917717bc83f48b1870a3812456c6bd0d7e43ac91648819102313a452c00d013121460b28850913b4c1c31f488191023b620e8c1d1031522564c483d71309224e76282f91e99220e1148f48910308bc72f43398a020ce243ec56d0ac206ea19dc4ff0a020e8c1aa833a90df0b84437487b85ce0c4a43cc879045a08ac5ed487997ae08c45fc4877844e215a438c23725ed21be2f8820490d30b6c972485b849207f242cc23d2631215e2f790fe909f010498f484b8b9a088c2f78602813b115c04e431b85c20c6a423c5010873060421c484586ba4bd2421c051021a01e2420c23b25e51e66087879884bf042c12f4799893a1e6241fc5f125c2190624c8640907709ec6854837906e20ec66f828919e120ee14f828b1de520de67c8efb050e3d2a419cabd19c209f4781482f957a3cf2416c82d051e0a5c13e8e6e905b20b4667827919d120b613f8291198920a60548a9e904f14dc899482589b613644bf4737816203e2359c6b307fd0e9e2f88eb684c7185417692ef0e6e098a1d2c3a70749097e02a825e8f33203422e904f0f323dfa12fc2f90146097a411c36515d51d5e6fb8df51bf236bc657849f08b61d5a410d1ff1249207e0d291cc903700443c084e510e221dc43e881910f614fc265857d0b221ee480d815b10f120668e380109027117c64745a187561682408c2e71bf90db61b684e88eaf00e43ab41758a8e05d2407c6a9217120362e7909290170f747324809851e4402053c27f014d07de1aa81f68fef048c9fb47df892642223cbc23f26191e4601f8b268f1b0adc99441e3858a4a9a05bc0b703c51e06995801086070c2418187f88efb41cc2da90908957160c25545138a82144a3bcc4dd1f911c36386871102021ef44e846c7832e15f41de86c68d871b0c56647578ba61de40ee470b89b618ca358c5d11fdd029e16c80a726011916061870512e9030e01884a10216030a307c291052e32a22dec5bd189a3b0c1188ece8b7b16f4112822718f516f663382291e7516a62d485bd21f116a62d48e5c8b7b087c1118f3a891307a4005801f016212222dcce43094638da2ccc72f0b13174496a448b8a9a022c0c543118e920c42233c31120ca0812214c2a924850fb61f68dd305b637121f6c2e105aa37aa07dcdcb1be60b8471540759cae350c2588e4880e744ac2979104802349cc0084019828e2da2008c01107da00640398007117101ce00880af07d900661f680730022070c3fb801f0b72006403580fb085216246a18d3d0cbe19dc284821b1a7e02bc437407380ea1bac039801107da02bc44e40758b8216c43478e5880230fb423380730916207c2a38075115a00440cc858522361ad4879888111521a7c9078581268a051c90187ec8917236c03a83ed08ce20b42a3848b11261a7c46f814b241d122e86c801088cf00448ab807500e6)) (q (ReplayFast.packedGroup 6 0x118463f4ff388b611746414fcb89b613745564fb59fe63ed2642cc3f190a0a1462c4e8b9d163b327d6cfcb1f593f967838e93050a3e6a745c2231d1522067f288808dc7404c37150079aca328c14e8d469fff16b42224ff39d320a147864fe59fca088c1148c3e9fdf351c1428d509fcb3a6464182211db114867c493c50dca14849f44fcfa01613947444b319f5a3a5c14e8d06965b2cb449d84d716613f2e78582851d2d3f261108c68915b22b46784f7d821e355a730ce611ef93f165aa91f517613b0e8aa902883b745540ed48339066354416a8d4e90670b644194e618232044c68346c99cc232040888c1c86d73b0c69c40c982d20daa062c5f10d91000e062800301913e26293856b0dbd3dfe8af809480f300a403c4f7d982a3dee08b8c2c9e9f3d3c60a810918393d3e086811319453d2e308883e9e7b1bd47524f0f844e313a781c1191c493bee39e8f1a9d8704346154ae995d20b6c16c8d6680b7017401d812f00b53ade75b8c3f04623a6275bc22d0456320a4f3c9e70456087c6274ea585c24b7a746c5ed0be23b6273fc4af0c7939be2e890470b11399622b84409beb117c6fa4e61823204346b04e5d820a03e2320c5f10c824bba71dc58920de21ea71ac6230eed031e0638705259536662308418818f00c40634777854a47a221bd2f900721ddc21b42078f961f348348775040e000421b45a58b4a3662710c10925891dc615587348257016409545a38c260b548fb91b48183044416f8771062641d42d140a38052028c060913083bf077c7e58c1a9c0f018c47c4e05895e361a701c22d05aa37f62e685ef10961f2c3e690690e5a081c0008fee9beb00bc2e5884324be4b8a6f5c3630a61082639987af25c5016e02d809908de11ec1044de9a10621ea24cc2d50bde180c3d791b486370c6c24c89709bb70354138487b821a21ea15cc223109649ec4ba41fb8bc20ae40fd4dd384ee4eea095c12b013125de2b189769b8b06040dc47018bbe46b2130c2610e0136d610e91b69b43088c7dc4d8f8c622aaa1a9c3531319361e22b84f48a7714ec81f42618e7a09826bec091241618349404d7ba0d2417a1cac5ad0729036613b80d89ae300ec9e94d6f8a72315a69dd18b1f7121ce7d488731a1d0d4e1a989ee99fb33f497d80dd01ce257a67ec90b14a20384512445988b22ada67ccff520f933a64fa8995000e2802671cded1bfe09f46604ce196fa01ac51f4cdf806e361a667c0371c5133361478db296d338a45b48db2998f089473142e985d23bca1d8d0250761094600481f304a13316265867c996f03845db4c8f8602103a57bc21f1d4129ae0fa8af6915b31a40838d568f9329ac45647618c2a014c2f882ed0d93081c24c863e8d730f541ed8b168d6f09dc13c827d1b66474c65943e98d721adc1f4869d0d5a1b243b085c90f91322e072895698cf0d444a08309060a2482439c4a31f7912ee3b287670ed2416c86587b110e612ec28585170d5d315e81a913a98a323d44844b3996721c921d8d21307611b1e1ec86c692e317c44b84c4d94064a2a61bc5c925f11e6601787988757028c1d540c3853a030a60dc2292259069636081a491b300b446c480d805e20325fcc063200d20262e688088fbf13943ef4bdb8c96191c32780110b892f5e1fc905486fb16041be441984521062428c8512715030e05180c28bbb17749204bcd899a485a510c5ed232523a605788e88a3b4804510810d0a391a96355852b0d4a465a41fc4b105f220fa59cc793176d29ae1ea83db126928be59c8a2f01c229aa324d06d03a1124e3248269092522de45b8bb7891a2eda0e8c16121c207425e5d025032617125e3c3db14592ede2669184974b43742ca404d809a120a261c4c300212e261ef830108412da614e8cb296c70f6c912425181120942597c64f21912bde2d5860b26f12ae655c8309061a2b2255cc943060224c253bc95907ae250a314c3190c511fae35487ea94c71aa41fe93248dc71b8c4f9c6bf21e914be2979104928b355c8838ef29127224c6ab452f87f614bc53b41a587f606941da48d39b8e37e41148c268fff0b2c5a382ce82bf00540af87fe91a30c2420748ad928a0f5c49940f7a39203dc01246298c6e182c3404493892618a2429ce53057e330a3b5c56f0ae20eba391c8ad10a51bbe1eb92248ddb0ef44a4459d8db638aa294c1131be1108e28b82e3097510569598e85157905de1b993d082eb108c1db817514c62f5c5d28177171210545e58bcd0afa14a44f9927f0f7644641f786c116d20f24349814706862bdc0cf81b924de3702211c17514c62f5c5d2817717121a4c211452982ea298c5eb8ba5082a2f2c5e6853f13a61eec3d8869322762d8c1b98e1c82ef2f3420a9257179505d60bb8175174905de20a8bcb179a05dc5c483f110ba2d8a0bac17502ef1b040bb86eb217d05de0bb8ba4882b16743768ba5082a298c29481748b3b16745d2841514c61bbc0bacb89077a05d2377d12b0a5e467a2cec415227e298a20ac41513e61c8c2ce441597ae2e943778415091d1c8e5eb86ed17491bbe37791c7178d1bbe5eb8ba50dde1c8c92d8bb682ef0f140bac175091e05dc81d8bca82ef2f5c5318175091e29e45b18b2f07b605dc0ddd0dd0f5505de46988d10a7a15045db914d13e505d65eb8a6303322cbc1848bdb1712) (ReplayFast.packedGroup 6 0x1fe40728adc837706ec497886510ce10348a6892b15f22bcc06d80f301ea2bf45db878f2036209a105c3e1143906ee10583470ff206ec56e83d509522b42105c3470ff206ec56e83b9064e26ac2548ad10812082c5814327868e1fe40dd8add0772105c0cc917914f213a45688303080a0c9c3b287550eb60d341c682ed07a2167471744a994f2105e1a387f903762b7450e83b903762b741a387f9032e42f4274434783762b7420b89ab09522b441a380f489530fc42064417882e4e3c50e441783762b74581872702ee2b420ddc1bb1356105c890840d881a287220bc7f9082e287425484e906060f1485e91ed081512a620b8a1d0ff20f7c27444178376455c4d5440d96060f860038af883e3406c0f880f4837703d420b8b02833b15f490340f581ea1e1457f40f787f643aa07ac0f50952286c86c8acf153a2c0207acadb01ee12a450d8a79159e2b141f080f50dda26a20c6c3b9037503de93987f881eb12a450d892b22f6036c1e987dd0ff222dc247840d15e203d457d84d701ee10243ee83b90ff103de3b2876d20b643f496d40f58a9a22dc24784a9143605848bd892b10c621840b180f5158a43440c6818b01ee024c1aa819d06464bf48a38ace881b1f743fc88b7091e12a450d917b07a63d543e1876f158a0c0c20648b78952286c49580db10c621848a680f315e205d489388b715f51f76254938f143512a658087dd09521fe41ef8ac489531f7454d848f09522b3c1f18c4b15b512a654d848f18962b6c56484a913512a6e3ee83d315362b6c1e593df0d262a745678509231e350406e8ac4953747bc3eeca9b0fba495c56d4ac98afa49fc3db8101273a2b121f9c3f307964f7c39a850886db0db45644477871e09ec14a8f3088db11b423b85309ceb470c8978eb9051239d2897c28105363cc2896c1e924253ba664b82211dd1352e15791e89a8b332474d84a11d2d32961448d4499433294650829f1a95329614d8299194932a6654829b053232f2654cca9053e36f21e0c3c11bdd1c56917827b0e2944a6894828d053637ea894cdaf052a36f287dccaf19660a346544fc99be208c461447038e06030a7abd2671eae3f22823cdc31ca60a74661502589964252064c7b10de5008e0068023028603227e3c0dd24292e2e5c58b85104e2e4a67cd1190f623f1a2decaed02e90ec667c8274875f12b487d91f0866340940d38025075e0cc41d845a98b7a411c2d44a818a123e4454044b989722672893c57b0af205d2877c14b159936762d681f5224d331e5248b97000e2e2a542d0ef150a30841188dba98ab31548948d9d198d31568948c47043e3152894cc771b3a3a0a843d0d52339116610a82130b6e421a0f7c459142101be037811a803f007c0f75103844e308a0f7c0130016006c0f74a85a1de08b41158c2e914b0cdc25641ef83de4752225c44b15091a2614b8f4687db005445241d18c861b9a0afc15f03a106861f6910282bf05840d0906d03a60cd407985b70d12057a893c637264d251697f930f0cf51f163e28944a1d701cc8758fd69f9f04bc7e740a3820e028a02dc23d00b537f61118dfc9afb0c7c6be4e0384f2380a074c10f01d137d61188df48d8b172497144938d8a124a6b8c1231ae110b60978123085a03440658ec282bf14040af4aef84522bba57ad1dd15e9064e36281928df708a437d43a784420e9a891c4d912b524962758924a237135c5d151158a6a0edc4b5511381fe34f21c9c3e3072525ae2be896b250d122e1fe917a81ef0584836848b01ed406688986c68aa7165480c859509ba1ee43c38552a22709dc55c4b9989be13745cc50db93a6436c8b2510984463152883c6bb0d95440652e841714c13d9e9ad87a89bc305941ba818c9a3b378465e4c919a3a32440898f66a1ff1a4c6a050f98d2630cc66081131bfd1b2e9b386ca9c1745547fb438b8716382a877cc271bf208bc6d74529985214a4658441b88364f42875d18f24f112ee25d840ea1cf06c41f350e3942e02bc56f50e1833243cca0a48e991d223fa86ec0af1729433e3d28826a19309dc1e84103a47e040a863c57f038d1be637c8bb6a17f391c6ff8119186542e601b8e508d9716043654c31806e30c2074c05101d142be2e6820911b1424e230930311b1247626e891c9f433e8c7d04deb8b56424a1b0c3611bd520964b7882512e5424e2da8638a113134426e8bac8fe72c743f98b229d13048c7444fa19f56320422f8fa0a1070b5416e8f06a0fb420c83e9088898709f4683442d885a10bc2615083a106328a844cd5702163d1a841ccf10222341a83ec1170212358283ac0ad222539867308c6919e204547a34fc9a4ce32ca7bfc03d1efd366e6cd8db293cf3f244f38ec4a0df13745524ae9853a343a4a2d2fd25fe2ba44a24eb79d6e39e4634822f1e913df60b888328d931b247be8c68a0d70b9c60e50678bea44527a7c27704e122b67a788aca0cb0be430880c4a0ab359413f8d50a0a7162402993029efb3df47a3436b86d637ca827c58924f6306a419c02d260a1622175c83305d5411e01f93ae9f93279c7e48e7880f3014c03c503f985632cc08a8e2483f307e482585ad243940ee1108c88a06b004c850900e9227244c948502f870644f2745ce8b1f0d405e74e82851e2140268298c3695170bcc5454ff380c623227d1cff31f46))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8e8348efa841707e4105471583664f9a253d1291c5236cc1488df28023004425346ef802244b2198c0110661192600886488ddb004494c46b78022421a0afc01102bd1a960088ec283b700440ed469580221a92347c0111795171600888b28b87004439145c1802231aa2d8c0111f01064600881908b4300448aa459d80222f5a2bac011229914ee0088b5c8a2b00444ed40f1802203c2195c011065505ae008816a8a2300448b944ef80224d52274c011247105a60088168834f00440d340eb802203aa093c011024d12a60088ad488ef0044868442f80224352215c011221910960089020882f00442e24025802200921c4cfa319010cfe19f8e1d243e0e22205c40b1d5e0a04793440b85360a24736429d96620a7414d829f199510167c98e91045e31f21fac27b18710fce7b58f49053e33da0d2c1a519a10fa6536800717a90f562888d8287830f0470043cb8022382a1dac02d0442414a1c7c38f1d42334c14f8eb8871f0e3c5748fbc871f0a6c14c8d28853b3ab414c8d1a851f32a45b441a5834a0a747b8828f03490dde0d885a0834b349c1488cfa803b411405681af036e15d200bc0371c85003e939800f071e501c0f281eb117a0e2c38c400f871e003c35d92570fe22382007c38f07d20084007801d002e069441c83f107f220d454e884c834b0e3c1f483b506ee0edc0f481eb034a437c45343b587a60fc41e58839076a0f6c43643cb87aa0f5c1e5883087d30ddc1db838f033a0fa41e983df10da0fc60f481eb07df067c2a243e98ea6437c47042839bde370c1418cc287c30c04073836d08150f4641c80af115d0f2e1e5886a879b09741dd8f12876b0f2c43f438f8f0a07ac0f4838f076a21240d288ab0796224407288e4876b07a40f583d11156067c36083b507a60f321e8c3d9079b1d4c47243cb8d52079c0f583fd02da0dba1d9c6c107650e3e939878511810dde2e181e50b6607ac34a921886e707a40f29063248a03d2165c2cb0fa603d206ac0d501e90dc61f087c286db1d943b6810121fa46bc0e5434d802207a48f5420ba53e412c02281d682430f3407a409f877a25aa008c819002210bc04f8121041622fc45c91890f8e22d2105c34d0242082c0ba853f00221eac54e87b91116432c47a84951145082e1a68011085e082c21281210afa14fc50184cb0b221eec3d887b921961d0489d836d231222a4284888e86db22842848888869b048447188d7002210bc105842523122332105c64f0021048604f88df0242205446185c10b621a3c008842b085e235440d830904160d341b687c70f02232c33b84331ebd0db6008842b1fb212742198fe109ca232a105c5c10b621a3c1b6820b1ef10db63358780869b17042d8868f1fd63dc433b87808243004409080f31059048609088e685a32a0c3e142cf877a1bba132c29b1d05082e3378657140507c638a8cce83af20dc16780f4837711dc1c78eff05123dca0bbc0371c52377c35b8df282cf0b4444680f583ae03d43fc817701ea1fe40eb8167271e06ea0b3c16701ea1fe41e5859c837706ec92b86ed143d03d620081d702ce06ec0f880f51ff21eec3d883d104ca455c105426582ce10041e8826503ae0fdc34990a10abe1424327866101fe391c6ff8d41022224b4481426582ce1a4c07a81bb0e32051c20083d11ff21eec3d881f103ae16348ab820b10a212542af82651c8d082e56980af041507c60dd81f10a6a03d21a3c3dd26c107c60dd8167076e47f40eb87ab0f861dbc20483d307b645ec50941d789d207c40eb816707961fe41db81bb135a23ac4e987c30ede0db420742718a821eac3e1876f08121eec3d887b9219615f47fe935f153a0fa20ebc1f103ae059c1e587f9076e06ec4c18a79133e26841ed840483af059c1e581bb00d615f43fc83b703ae49fc3e1876f228210220ebc16707960d320b3c0f503ae07c40b388eb037614d462989a301ee260c38c8147135a1a4c54e806b1c5a38744d081b906860dc4068851483af075c0dd853502ce314c4949157120624c43498a9d015e387449383730ff1075e0dd8719028e06e406886931c5a0f141a187f91b820ddc8254167837609c40eb80f51ff21ee4865892b01b6455c2be81670ff2041438c90ed028e0d1c0dc8ad9077302ec3bc436d8606267a0ebc1f1135a07c40dd81d7153a26820ebc1f1103a09c40dd90430951059e13883f103e24e3c88783f502ce075c87591b113460ccc1c24271882e0db41fc850927be188c1dc83ef07e606e491f827087df14ec0dd43b9882e0db41fc93df0a12463c3fc855f0e6a1fac1e2907c86db0fbc56983b9037603d47fc87b702020db21f7c3b9082e041405787f907de4f7c0dd80f50d261c647168147068606e438d8dc08773287c1dc8a1486db46041b64417837613bc20b8a1689df06ec277859d24ae1bb68698ad28b3b06ec5658a9d15bd13be27481bb09de438c3fc853ba52a051c38c80f489df05dc3fc80af020a06ec55c86c689d307c40dd89ad0953495c4d14417a4ae287a206c14719f1101686f80f487c31dbc27743b9953a06ea0f8c1bb0a821eac0f887b8869b01ac4d6434792520c0c55d420b84162852193c5350af2164c3dd91190a75082e3798a1e819303243dd41bb8f0a2c0c10581bb13562be4193816d15a21a7c96980f4864f29e4887912b15a2) (q (ReplayFast.packedGroup 6 0x4b2c39987af0c06115c8d9817b0306300400785f70d2f442c2e045a5857a0b1c06386931e7e340c1588f05014a173411692cb0e561cf443487330f5e003c3c2927312063e643358653221617042f586031f1e045c26c891e893f423c43442638cd6194c7718cd90e0a3b82063c75905860af493980c704c6127c349821d18123db41a7822b12f632540c18380893f031c1318693093e3f743358fe6893f031c13182c70d26348c15e8f6d05623ca408b92cd1fc6194c7f34263801e17cc2e084ff0cca1d6493986931f3208fc4bd81850701031e3ac82b1058e031c3288665093e169434981470f0a3e6477782631fda01b40c0824f05c22a4c4cc857d1599169624f86650eb20b0c15e9273043e087462a92891da1127e332875905860af4939849f043a3d049448c54893f1994328875905620af477f8ecb1eee3de439190230e5607747b040c7921e1d6415882c7057a169467b8ef91eda3cec8118f5b0ba6127c06382bd058608743da818121763dba2d2c90f0eb20b0c16382bd24e6169466b8ee71d9e408c76f8705043a4a243da45a5921e18dc158821f124e045c34b82d506261d2c3a3872f0e7a1692382c117093e1c140ee4927843e1d6415882c719ce348c8118d1524661cac3918d210ca63492487c90f057a199c3328f691dca199432886670eb20ac410f8fe11fbe3c9481187231fa21cac919490f9c9e19ac720490398ce2aa2475c175091e13742688bd091cf044c05f48e58ca6468a471c069251923562c190a48e3b1c7448047598d260b0c1c543419d02365c1a08f3688b30d5c22c438b87163622131cfed1e6a34b4777826319391c76185891a8b4b1694965419192c21c741178e7680bf053c23b805f03211c163828002873b0e743ac47ef807a3b1c9564783931628fc9268a528ea7283c504924d13011a5e34b8f2886df1aa41b7471d84622582084cdf71972042469e47179d0e137489145578f0a28441858aa88a8b1e14532830b174d12463c2890f0616258a1eec87f0b5a352a185c3dd0616065c1ec83b70afa1e0a1eec30b07b21d4c185878509221e1418583d9076e2f547b3878507ba2dc459f8305156e1a4c4f54491a15628021f0c3b722690c9e28486a911aa1512185c49107c20c9c090855706020c2c9e88375015e2a522abc3e102421244193922907f2142435487eb0ca648bc1cd88d489230f8409083dd0f0a0edc0578b7116de09dc3188b6687c31c741938401219202bc1f08491172a1a4c38c81470f160c7458c8aa3060a37fa248c3dd015e2d321f0c0af12b21c7405783b704e62c62193c5570e2e0f8424883df064e02bc59e43e1864e02bc4ff43278e2e0c9c1f04717815e1e145008b3f17aa0f7c38b43e987d205d21f0c0af02420f744e583b70a12193c4de89fb07be0f8230cc6190bbe18e238ec7850e39155e3c285570e3b2e5ca0287528aaf02bc4ec903709230edc2a081550fdd0f7685383b70e3a12442ab812107ba238686f8b948e3b434c2ab81210f0a1c745cb455791c20f741db84090eca04041e780db02ba47f429e849111c6301c5e485571665238e5978c071771238638e815d07ba1e146038bce91bf035418e813c91af13c45504145828a00923b6cb7f0ed923560b290a906de0dd445748cd81aa2452465c5c90bde08a4301474191961d047a9827b1e291d0614a874091973e6c783827f1e8506a67e289e28327064c0d441d38b42074a461c5db0cf922fe2fd841686db172c22f8aee84ef2c2c7fc427387be03741b6922484a309dc139420b84ee082a00ec277003903de13b80f681eb094407a46ef8dde03d2198c33101e922f66ce80f4917329ac07a48b7a07203d200fc01f01e922d613b8dea916709dc8d448af84ee419a0fcc27703f122ae13b9322915309dc83a48a784ee4c22451c2771af9124e24980f490a7214c07a417984ee05e23ffc7ff01e918a631480f4914309dc4d341a984ee06a205ac2770169224613b9098911f09dc98a477d84ee1df2181c2770605223696180f48b83170407a441f84ee107a445c27720b113de13b84f690bf09dc42f45dd84ee1772055c2770155222613b91e090ff09dc8e8480f84ee203a436ce8f01e90e461c880f490d709dc8eb486784ee45aa432c9b701e9218ea1080f4894b129407a4861a10203d2426cd9f01e90eb613b83ac909309dc95044e989d203d241cc277239520de13b930a906b09dc989483184ee463a416c2772081209e13b929e903b09dc8d8481b84ee490a40cc27721211cd613b8734902b40c407a47f984ee41223f8c277204d0b0e16180f4858b0b1407a41f383e603d20ffc27703fd0af615e80f4856b0ad407a42c7858e03d2160c2c101e90aae15580f4855f0abc07a42b7856e03d215dc2bb01e90afe15f80f485670acc07a40d781ae03d2158c2b101e90ab615680f485530aa407a42a1854203d2153c2a701e90a9615280f484d309a407a42a3854603d2135c26b01e9033e06780f4864709dc19146358c6a03d218ec31d01e90c6618c80f48c7309dc31c42d385a603d2166c2cd01e907d60fa80f48c6f18dc07a42c9859203d218bc31701e9033606680f481a7034c07a426784ce03d2234cd6b0db635720abc15708d11f7600784768347068c0124781852a347a3bcccaf052a32f23a0c2891de91c9e70e904d07a9) (ReplayFast.packedGroup 6 0x42e6a1810b198522961bc84ad114923de6028bfd0536303a479c3c712c923c69388379075d23be74b86771d4123b680b886e91d333546868f4b1a1515e62bc90ee91ab3acc7318229188d1f466d284df16691dd68378aa88d4300dc68e407988be1f343e887750dfe1a8405e807887c7172c2e48fd484df23541378a5707c62d5a46ac26f16f9188e1e283bf16e5185e1b686230c2e0b2a200c8f311d223b446a83fb11fe10041e290d911de0dec1ed8f830f0a048447e83010a7e315a46ac8ed11e20f5c46a88f691d323a4479d27311e51dee38c848e8b0f0164012450f8c4619ea0cbc1970b0e15f48e286bb0f6e1dec3d587210a1d25ae1eb818c92c314049ec4935819e0092499c69319c5216667388591a1116fe2df863885333d1c14c8e7a895b47c40a184ac89873c2c2618f46926313ac98d468d88c22bba1fad321090507c6346828d07ea30ea0bbc1f102ed24be5f98be305362fba496cfc7145a03845344489a00a12242d049299bca38941408db8924f3864707829f1961243e02480450371240e755829b1fb5235e6dc8e43053638923f3c7e71fc922e66a98fef053622e2461cfad11860a2414d8e6a91873c8c1408eac917b30e41448c44917332946a94891806e392a437cf2d1f760a0475a440b88163ed2434c63112cd216613d8cf6909b0a2469448499eae2244147483b9942401a403c01b001a03623f9c1c1109206e20f8c1f10fe60a4c146827b1b5a070465647f39bb20a1c1408caf038236ba174c2e91e851e263c48abc8fcf1f9c14482811d451f9e734829b1e291f4e01d804303111e760bc800b20651e4e33a866705a51e260dd81c110751d661178bfc8eaf38bc729829b1b85186e0568f4e82f702dc30d82ca81cf123426783df01ce05ec0e589d10a32344a3a3c9df0f6d0c9e1b889d2857b079c15e431787f20c9a00ec01d055d008e00d802281eb0c5c07a4725863222f238ec31911710c5611383148d0f41e4164436d9cb60b2a017c02f06d9192618f88d6892718d4249426d84da0b322eec5dd00d10b2692282c88b470d6c91041eb83d61a1c20b415f8aea12a485b81611fee19241aa90290316048c0dc839702bd126613f85a28407089c24c41c78f46080c3d187890f3a416c219857f038e041c5db464d81ce2ce463a44118c9a1042169cef105a51aae51789791f2e244234bc5b303ca16fc31c87d28d1b2bac61d4303861a0c0c592462183ae212492244e38c42138c4c242bda2a60af2328ccc10c87391c08b8dfe8bf701641a64109821217ec64f81171a6917ee0888e948b8721ac41691168b8340541f68c4c8b4b035c0f982d28a17142c87d82931999142e87d8df3053236ba208c451073f181c8d243639846309c10f8c20858f346c14a8cf4858707fc6e988c2857b02a403180248563330c72982971c01098e9388f4e83270e7c0c942118e5e1ac20fbd0c907421fa20bece2519720a646dc417b82021edc3928793277a142c4d94069824201a2081c42f0fce170a034c10300d218dc31a82c7001e05ec329842f0dce1594345928282f7040c31b800f0b85040e034927302f60d541bc806902f60b1c16183971b4e00340fb931f001e18dc31a842f0d162c4c08182bd043a05f43ab41859eea3bf41768ec882fb0b1c034817b03ee1a1c00786370c6a10bc3458b131c8e05f408b8cc082fb0af416382c30562040c9398069072e208c0bd81f70d0e0d546d3800f0c6e18d4217868b1626003498f821d02fa104412a808d1c8e024c3c28825030a08143f941858ca6083c0c282db1d75083e76082e11e65081649a80e51265061616d82d504c505f6034817b03ee1a1c72c417b80d24a3c70e41038cca194403486370c6a003c21785c30dbe4a3c34581f71f3101a60348759028e18ac1db83490e9e2f82063c42f215901a616182bd24e6031c2fe817b040a01a412a83790d26003c34b82c3018e17f415e820500d2095493987b502061a4c16386ab02fa114453c871d01fe14720bec5fb0ca63962034c17b0eb216940be8185041e01a410992eb042e0d8c1ae85f90c8642ca034c20f02f61d642d2818502fa1a4c00780690e7a0d8c10886430d1a170239ed27306f1083e349800f0e7a083c34b473d8b4a05ec1ba8759030a05f43498bf5251916960bd8693001e49cc2d2837b041a1a5a2d2c17b093f49cc1c04205820605ec3ac803d0302216406385a502f61d640c081030d2618dc15882c7093e194c39e8d2d018e17bc116817b0d260ac493988090e5641a41bd834b1e6a0b54102473d8d263bba24fc73d1d82336c77580a5093e202239ec22d030200f42e692730e7a07749658d1919d6201c22b8e028e7b17bc395873320d21ebc43b860308ae0dec8d0834b10de35e22d2c693018e173415882c7057a169477e8cfb1eea3b2411187230e564b2a382c1810279169634982bd0ca63de2081c1030d260af46ff41038b4a1a4c1638d2d05861d6415882c7109a0af4335813900b205ec0c086530d26031c2fe800f24e6442c2e0838106f6469453c845102051696063822d020a1a4c2e682b100624b2c3988707017e02946f6417b8d26031c2e682b1058e0af479f8d031e0a08b401892cb014a1cc4383908b0d26003c0bd85eb0d2d05ee3ac82c3057a031c2fe85a504b200f412982c70d263cfc68185cd045a))) (q (q (ReplayFast.packedGroup 6 0x2e4a001c78501920c2c00180f10922072418681ef14762f1c1db807f26b907be86484910f0a1fac24a80ff125a1a4c6ac41c98f0a0c2c0908a4914da23d4402876f127e28b2078c785061629c41db80f1024203544328a4914be1aec0728543147629b41f086cb028e17fc3c581ee81e30c2c86481c90a12194c07841c98f0a29b453883b714760df43188a6481e31a4c3c2830b0cc228b41808f7100ff18c42a24003819201fc00181c8817f197c96e881480071a4c082800d1c9a0924034812101aa219418e8e511982000c22182a91c7a03c46f640039bfe33046e0803110121cc438380bf000602842518861087a38f2124d0c9033e157c28487eb062e09dc329860e839301fc18581c90242067c28487eb092a0c5c32980ff064a0cb430781ed04924dfc48883030d563562124c3b713a60b5c3dc41c986160edc0e4925713a624243e1876f11a2288a0e4c57d0616244452590ed100643f42ca8a6680ff15f418581c904920b0c1378a4b08ca01fa161c53f18a62a745184249861604841248a3d21b6241a124c12106162a74488855314cd0726185800d076e0b0c09082ff068a092453391892762072453043458afa14fc34f93870f4e49a43f68631203605d4281877f028e1f9452c8a2908b60f6c180895285ff003451c8a3723124ec451a81c99006153404787a503910b0e185857d219201a406a8865063a0d1429f82c3146a28c453f8803100243f43d88597138e132c17f8a06868b01a418583b704de292c93690ed0ff620043ad874f071a0d1412d81ed07210b0e34f885d0f4e290426584d30cfa193c52241c9a03e140c0a3843124ed03261cc80c90d260724090819f0fd614242af8495062e194c1cd8e7304ee33f407f8d551ab209fc6ba42778586456409e878b24a907261cc90c904ee0e741f681c9063a01ac06a8ce124d62bb45d084d917510fb63c28496839316041db8535222a2df44a78593216a1edc2ae86b5152e04045bb8b0f0c9e03744c181c8873b1e145d98b7924ae2ec213bca3f14ae1e1492b8a5481930e6400683ed0d2609dc86480c9073a1b6c1838e3284ef0edc090827714ae28cc1be8631149d09de3c28277092f2ed4003854484ef125c09083b704ee18c45d4449782420edc13b8a9d0c622d421f6c78517622ecc54e8b5287331e14006917b14f2455c36d90c90d260e740648399176103263c280c916f62ed492c8b54873b01a4265867d06320de470e40c995da478c5be80c916810e665d98b7910ba2d4a1cbcc7b25ae30f21a0ce0704a90b5e3a683448587023498e424994de0c2c5d9423f897e19f2078c613040900760d781b7019e125a006c00d003a04840348673049203541618671027a04e465a82cd01e22b1c93890f481e319cc00e824901aa19c409e8cb502720164161823f01e2003434981a50c0a181c95641a5a2162b1c007842b034a105a161c23f003a092406a867324e60e041279332847f007412480d50ce601a4090867110ca0bfc09e823f02710926349801d024249cc1db85fd072e09241cc82d7091e0b0c18583411ff109261cb800d24e6387412483808733003433883990ce6007465a82c11922306408c8cfa849309241ccc38b036233021cbc6710ce6190c939801d02420edc2fe82d7091e43141618ff908020c2c1a0d0df0f720f4c865917b18a10b5e00e878502420edc2fe895712fe1aec365848e8587253c8838964840b173c251863320a2000a0d2c1b100d2300416686270fd103c633985d71c3a03c40d681b1028e175c93986710c160de41c090f30e0a19444cf40f18bae176c006838a803b06940948693003a175407886731ce503c6349801d0b5a352c0d2401d8ce60694094800d03622b1c0db81af24e6003c1a082c30c560a445fd801d221603c410242c3834a04a400681b1158e06dc0d79273001e4324885866501e23034102c3790c0e1a3c1cc8e72834b069444588890d26340c79f82970cca3e520d2c6650d2619cc0d2400da4e6417410282d707360e5c33986710cb219948e0933f001a0b0c739401d834a007473942d7a192081211fd353196a43d4166420593b641744ef87850cb219c43398121001e17f416b8379073a0cd4306824f047e13bc2dd86f107a60fb42aa88df21ea42fc4bd848f040a25bc4b9918912fd08161db820512a6083e10782db05aa3baa29dcba521be05d21f6c121136d0b5e82e89df0cb219c43398121001e0d541ba86f122f61af435f901127d614ec00d801506aa048419c934f003a03541f680f911b60b5c4e549df8cb2048400789db07020dec1aa84ef0de1276e82e8e1c8a5314a46f88e1b1bba4b3465849d18266147469f89cb920a0c2c49b49b787fe1bc24d6c78516f649345d849ab803609d24d4c5a3223d1f4618687d091c7238c29846f18dce42cc37848e78052239a4d3c3c5061629ea307d0c90736183a445c2491115028e23080a2934702c4054826c9343388c7158c2b1c4e37cc6fa8d38933f1dec248419387320e6c0c9498387a642cc183498183ca07a41654299853233d24b1c78512c6251c54e896492f729e44a38965129e21744b1491d9f9622f426c8920809b00fc02648ff9aca12746af48b3808a22ca437c86f11da0a2414d8e7091fb02ac24148bd955a24745554281990a22f414d828118c50a7633b866d0539) (ReplayFast.packedGroup 6 0x3e4074833b04dd03a6001848310de102c461828108c20f8c45c810f01d22bbc4348ebe84db201c136426f8006067c05687f107460eb40d98d9084db4cfc3704253865a40aa11fc0030ead0836001828e83ef000c3d941ed8006129a0dbc1b71e620a7c67641b7850e21320c2c20f0309069669a81a51a6506460c88396836b117c79540a5814a239a0d8c4cf0a1a187a0d7c03b0152161a0d6c12d06450686179909709622fac2d340038d26000c72c41938092216a0a5c02d2125048628781d681e322d431c842b0c8e1b7a064cea7185902ce0f4869680d3091c45340378526305a018c295053e304a015cef7050e33d200ec85915ae2b82006c00d1c5237ec1498cbc801b003414f8778801b37cc14b8cb28007106c9e8801d0062000c034879d17c9000e00e82a3048e08d4018826d001a000c34990b907ba197c4e880b11e9e16b40ff89312199000e00e82a90582003415182350166000c1bd855f269e03c2006c00306f600741518247046a02cc018826d0006003c00687850cfa193c09086930d862f6c2e381f50bce00ac39a8831027a1474064402b8906337c01b8017245e22446188dd111621f440158aee8243091c86482c111be03fc28e840109221dec0a582ba816702cc00e80031cf902ce05981b5035a00740c9881b024206bc16084290bca000c4b088c7028e07b4018826d001a0edc34280f1047e04e424884010a820d247068750816700740c985e50d0a0074463800312c2064c2f2881b058206bc0d88121020a10a4018826d0fd202cc08480f1899600c413680030cbe06844c180f0836306d40d68105006209b4006851d01fe1a143f484bd047d06be0c981af003a06c4341937e83630a8c00e8237046a206c1608429118e0874018826d0cbe193c09e80ff1c3230a46ee8df1014e34da064c0c9091d06be151801d046e08d440d82c1085208740188252832700740018961118e00c40d78193055106be151801d036208dc11a88c7043a00c413690e703ea0b040db81af041a07dc129c6db0a5107de13681af001e442c2158bdb216506de00e8031118e094a0d8c01d000625844638031036206dc0fb8253a1ce04820fbc2a910d607da0dbc00306f6007486482a9054607d4018826d0006003c00685c50cfa132c0d080f107a6260c1b7842b0a5a0e7a078c78501e21e141db8985145a2e3c51241b1803a01240018961118e00c4136800f032604840d786a9004605420d7c30707fe38420c9d0c903620f9c0da83a10325069616a8d30803b0a8c018800d035e007470e919126f1007600e800d00620a8c0d78259007a094c1378003041a06dc157812102a2006c0a188610d2606920dbc06903620b320d7c26f0242000c1bd801d04de01a41518031001a06c416681af06ba1b547fa8255108e1fa20d7c26f00d200c400e81b1059a000c1bd86a9247e02fe13a900f249d0076137803104da000c3c281210586007415782d7269e0dec1aa90b3017e4b7432f864f0d26391c08488eb019312448628400803b09bc16193d100d200c416681af036e033c1c882a30192048419c8003001a0dec1ac835706b60d5412a869305fe005480890b30c9e007217fc3390062000c007800d004a025c197846d0bd22f6c378867d0ade11bc23d86d081e30c2c0788b2285af38743939271135509e609e92e7027109be13782c3006209e430785dd1b8109e6137827905871a4c1c54279858609e4864839b25550b0e0188ac084df00c40d8882106ee1874001826e854709b400182d705460bfc1618031001a16a417f82c30062003486193af26fe00249e642d785ae048217fc2d7058600c41368003001a0bfc090834f05450bfe03482c105521ce46f88e191962377470991bb0fad0b5e161803121920bfc34982d703f2209c41742d785ae208217fc1b124aa38741ea928f0c1d0aee3c282bb05fe26b41858a6c85ff150417f878312d6291a17fc30b12aa2de215dca2b06162c82151c55705460c2c3a94277912a262a018c03104ee000c18c8380856b088c45d42a39532266c5448955141500c613b82b505460aec034800d05fe1b6c33b8e1b1c2a38646588e171bba36c425080a50062402217fc27705460aec034800d0cc219dc6588e1b1c22385c70c8ddd1c2a18442e484a1014a0bc481e42778d2609dc70e42d787420e6c4358ac718021fa2161c003070109de86480030fd60dea137d23f1e9d09b600190e08493150479741ef8c26080a0e4c52509fe22fa0afd089174d03c658792571649032606b81f304d901fe29f89d3216a1edc3dd87c30ab2416c3d8876f0d5e103c21184088007032400683b7000645ec0b0848b22561b6c864806900fe03c492b917b07a6057c86f8b4882bf14fc34f87a718ae0bf466240f1a2f60f4c1db88e10afa01a48bd83d310ea0bf433e84cb05fa24ac06d800f15da2cf4184848f02be16c42ba853317a616f45e18597091a1d1a03fd17b07a6003c3c2807f05fa03c418481c9172e2f544bf87a90aea200c5e790cf1789072649580db03922db45a5894b0b0216c42ba8a7f16d62d9437c8b5e8393322c34f815f0aea14cc35787ed203603945c540f18f0a2cfc58b80e5161901fe3c2807f172e2f547c6909b11e901fe3c283b7080e1d943b387690eaa432c3d88a7d00fe2db447a8b4a80ff1e1434f86f32006)) (q (ReplayFast.packedGroup 6 0x19c01a82630493015c97e8f9f150227cc8d140578006372a01ac00305a6019c6b88785012e49cc165825b055e09642e88263006a3d3463483a706960dfc4314035800617441408c8705c202140f08a93122a266401a805709ba051c12442818006014c0428e2a84c7000c16982cb1302193c30b80ff250a0fec004848884b3000c7508e79187e014c0428e9d0cbe1b6c74b8e9302320b7446640858c220b3201ac003190e307c30885f1006a021431f42538006279a108cd9106ae47c20f5c16906d1078630885f10c66107431f41b18006162a000c63f0002021610887e280f7000c7e08d6b1dba015602a906480cf0b54042807b00ce4f2405bc0031c5902060018e2e80f7000c36d8e2e80cf000c717800300f6021430b878500ce0b5404b89810596078405b85a5015a196404086930bd1020600186590cbe47ec0cf864b0c8e18ec5ed8515066207ac361857703664de41298ffb01023e84364896d12d2259c0d8896e84370fec0ed41e18c8e03fc12c83fb0cb2182c35b408580060b54033807b0596078412c867d0d261e1404b80ad1302087415785a509ea115c042821b08ea08ec1318e991a8e30fc6f486c484c7000c1318d631c76320a131c0030ba218442f686c50f961f343d6872d0c7e4b54835423b800639e47a490af18d1086e0018457055e086c73c8f451e92077493d86c48437000c308823b05ce086c74c85ed113a1b1212cce89068108ee0018d688437000c10d81dd1f4d086e00187330f5e1b1471340858006115c10e8fb71e9a3a7410d8e89010a11d46b380251f4a12b40ee823d0e563b6c83488568437000c74e8f4d043a095464382bd0b1200b46b387310dfe210a0f0c0030d261e14033860d09ea3efc00182d50c1a01ec04b81e100ce0b2c05b898109de0874157821b1c46000c24e8e248437000c3088e9f0006174431987d90e5e1ac40ee874318061c52063c275085e441204bc003059602b4131804280f70b5418c8043012e000c18c804300ce0b5473a86610cee19cc47688c30816000c2f682af0c22087427b88b9096220fc31e87e30f9e1b1422b846108b6456c140823b1da9019e00182d50c9e01ec59780670632010c433880722b6025c73a88b90cee19cc626803b0006230c15782811f42043c4344097a4e21dda033c00300f62cbc32782d513020b2c0568097018e125436080672382404c29586a70d46131c9fc84c9082e19c43b582552526005484690f680cf000c3c282d500f6025c1658981165e193c033852b0d4e1a8c36c84c9082e182c9574067815a031c93984950c9e2cbc85682f1098e4fe433885630ad221ac12a82590436019c2988d0110d9086e001821b0b5646b44d042f18c9e02b406390ad07461254297851f0a5a149422888e304aa182c33885c305e21bba063c64f04ea3fd431284c9098a14ac22986df017e19c412a825906ba500204bc003059602b4597864f007622a493980c704ea3fd431284c90a3e14ac2928453017e1c5404b8de10b3d031e00192730596260432784950926031c127867b05ee16bc17983a31fe24704436852b0ac64fe2179c19f092a2cbc17942f7833e1b0424a864f165e10bc37383a305e70bcc012808106f50bce00a809705af11dc9a840c78006124c36084950c9e2cbc38e842f018e1b9c1d18e1d1b1a1a442db93790ce2131c6268453029a025a03dc0030c9e0b5405482d706322604165807b05e601cc9f942f3892a0bdc18c82f304a90bde36092b707f63e7a179c4930d82193c303860b085e105c37383a305e31a4c885407b80060b5c18c82cb24e60b54054864f13e63fd417887f7105201ec12a86710d661b8a178c00305ae0c6416590f51fea27cc001864f234616ec18c898105aa1694376850124e21c5419a8d9085af000c16a80a90c9e12bc10e82af05ae207447682cb1cea184433b86731186102c2f6863d0fc61f3c3628461050200ec06c42d7815203dc86680d881ef000c07b42d580060b4c1068318859b0b8406242c180060dfc67f8ecd18f23e1c7c28229022a128448f41ff8b9607fa0e7c0b1039e0e941d842bb906a0aaa002c2e120e20c4c0028f3d0e950abe0018e288553195c33686de8547000c1e28fb08533000c78c800305320a341498cca8393149c0e4428f96f634445ba42878006032c098831f06420354143887f11ee39d411f8f4f10d61fc433c85bb0e2a49c48f888a5070221449a94287800603542d682870eee0c7c92a87b3000604b40928131063e16b43bb80d50cae19a42ef83f507923c4c6b58fc11f422b945454287850e16b40658dda850f000c3c480d484df247445e891f09be2ac2136c00320aa355a11fc0031cea1cd41c742398006118426582a5054e33246a28e9b022a30dc270879b0fb5081e0018e2683ff17bc103860282ef000c02281ff0b5a186c0bb41bb800638b472882951bfd03e60018abe81d3000c0dd4043800608340f6804327961eca021c003041a22ac403927303da0c8c10e823f0cee19cc3308047008600ec2418d9123e208e4074888f10de102c461828108c20f8c2f686030f961eb46d387e701f209b408784af119222e2136c5a705ee0bc431e86111d7d03e649c895107ae256a074c00324e607b4191820d008647c411c8d910076011c013800b115608fc33b86730cc20e0c360826d07f6) (ReplayFast.packedGroup 6 0x198433b8323010a23bc6a38e9d034212c411c8e66810b000c19180c3010a321c60e8c810c2217b40d084b118b218f415287e10e063052042c003064608bc46c87330f5e02146b38d6108c21b12042c003045e0c8c02880c7010a3eba063c32311b21ccc3d786f70e561eb411782fd0c2217b461b86c50c7e18f42c1846305f6038448d84211241030e00185d11ac63edc7d5861103423c341528d090186128459b4085821e052a02ac06700aa017410892eb018d0156001808500aa013c03382af1dba397c6a786eb02563b141168ed90cb219c40d88edb10223b5a095c0031dba19cc330867706463b6476d8ed70bda18440d084b11d7a18f415287e10e063352042c00300aa013c03382af010a08043308677025608446a78edb1dae09bc0d082a51d79084697a92f70d5216ac2db85f904361b842b5821106c21122108c00300ba08fc8c88210847f00f40c1809484370d7422442018006301476e92ed25ea017497b88410a4219e435485f906ce0d741b285311b1a060c3f7408580061e14169927300760154027806703c2031c6a780851d89031e00192f5213a14241b64085800601b403d82e705c63b6c7ce92f5213a0fe41b6407b952624545448a95022202bc83d8a050f7624ac46e91190896266202ac003009e0abc063807b05a6025c01d81e10492000402a8e2a8003000c6b38d570c2217c404282e10001078600182d324e60b2c0568981009e019c3278617033e086c69c8cfd0d5602bc502890101c2283203dc0030402013c15781e104b23a846b5807b1f72198c11f85ef1f660eac6878e350ebe3c4a12cc00303c2080402780670f0a0abc3308677025609642f7824904be359c7d783ab11d20a943af8f1084bf000c30880551ac20ca465182a51aa20bb4549891509be37f2124c0031a8e015474e40c7818e0784124866100060784124804f00ce0abc095867704b2088c4778d471d3a068412f8e67054a332212cc0031ac63edc7d5825f034234241528f0c8493000c16641e18006013c03382af0ce619d432e8fc11ad63ecc095825f03420bda063c0c70492196400180c7049219c416980970402013c15781b104b239e44498f4d1e8e17440f0849d08f23d1212cc003043e351c74e88111d2d09260018af71ea106c600182d300762604027806703621702063c00325523d2410f8e98809f000c033804f04b20804140824905a60b2c4d180c704a50926001804f04b20a04100806724e60b5402c82f10cee19cc1248e8b02ce098c160873685e3000c7508f8b044625f47dc8fc320ba364a16ac00304022204339903b1d410a0600182010c9e0a04330865d059b3684750428180060a0212cc003009e019c12c864f1f223b74330828185a63a2412942598006013c033825905a60b2c4d180c704a646dc75b42598006013c03382590cee19cc12481670162098c140800324e6220474593f30583468c1bc4249800619cc16682d51101013e0018067006a0924095804f04b219dc33982c1059a0b5472f8edb1dae3b646278461215d0b5605492fd20e62a7c7f992bf0ade468a160c003055e059c131826f05034bf48d18f9e84df000c72f8edb1dae0b5466a425980063b7497e80630eba4fb439b81668257000c19186eb071e39d49d0888e809f000c12480350f0a0abc095804f099619dc33a88ef1f8232247dc85890e561ccc3d687af05023814465404f800604ac124803500ce0abc17f867305e609bc308804f018a0bb416088ef187e3a647338461054a0962160c0030c22031417682c118b20a9417842c18006174430880c505da49cc1008589074e39bc395834b0f5a0a041818f0b054a0b0481f8f7c8607134426683b485ff000c7508fc11f663224308876106520bde78982a51a1d09be001812b049200d4157826f250a0a9425782f305021f8c3f086f50e7e3c6c7858e671e1a413c62c42f380063a747d78fb7209e321a137c0030256092401a82af02ce23e4257823904de1cac3d682f105023ebc8278fb68503184414042f18006321c6408c1505ab1844194426f800617444ba92d5182908e600188ef187e3a7411c8e988257000c124803500ce1e14157812b11de3a8474e84cb04de19cc22b82cd1d3209666a28a208257000c02c8249006a019c15782590cee3f3c7e081671a1e184447c92cf09ca21cc020812a84b3000c02c8201049200d403382af04b23ebc7d986110be219cc16681671a0e23e44ba84af0e561eb431e425980060164124803500ce1e1412c8673059a059c05888f90e6e09bc3ef807304e90b3674487f7201635c42a687c7089a11fc0b0856908da1b648bd425980060abc6028fc10cf218441948d0f1d120a943fb900b1ae246ac2a687df0c12058442a842f21ad0926001803500ce0abc32786610cba198c7c88ea1047e3ee47d98edd209e3224744805911f2059a01ac003006a0924327861722ae03fa124c003059609244d182d3012e019c15780c704b20b3407f93ed095e013c71580030c2217c4042863d18d216643f142cd80e6000c4d182cb04ea098c8d1806724e623c2140c5f10c79098e36089f28493000c01a817105a6025c1658067055e098c12440c7800626047e78e8927e6402c33e87df0c12031a131c0030c9e3e4474492851dba3b1472f8c4f009e197c419825b82323b5a01ac0030596)))) (q (q (q (ReplayFast.packedGroup 6 0xd6e001903e86b3000c781434f80063a321a4c003199d0d1600187fe8683000c5ac433f80064a4219dc003070d0ce6001868683af000c0eb43358006207a07dc00301f5026e001809a8667000c1c2433180061672169c00305a50cbe0019264865b000c958432980060db2164c00305910c860018d08862f000c76c431580063a62185c0031f4d0c1e0018d04860b000c7d44303800631fa17fc0031e110bde0018f4485eb000c71142f180063b52177c0031f490bae0018fae85d3000c64342e380063eda16fc0031a190b660018fc085ab000c71542cd80063a82165c0031ccd059e0018166858f000c6d942c180060b2a15ec00317d90a5e0018bee837f000c0df41bd800606f2148c0031f550a2e0018c828503000c7a4426d80063b5a132c0031829098e0018cb284bf000c640425b8006313a12cc0031be5094e0018c2a8493000c707423f800631a211dc0031e1508e60018f0c8457000c789421b80063bca108c00318b108060018c1c83c3000c69c41df8006343a0ecc0031f6506e60018fb8836f000c76e41b180063e2a0d0c003191105be0018d6a82d7000c7a8414b85260a5c157414985220aba095c0030f11043e0188c7281ff000c07f86891a0d03fe14f82c6818f3d941498d1a81870a5413240c1800606dc14540a780063892051c0031251025e0019218810b000c1bc833e80f7000c0dc40678006105202ac1110629014691190f4809f000c0dc81bf0ac2109a026c00103ca191c327804d009e014407f8831016243d40f985a12255014600187850002192c327804d043a020432c865f0db6013c3b88051055e01546b08fab1a0e0a5c7108f85046a3b5a02ac00300021dc4157805500f633546518d0900ce21dc123873b182a1ebc60d407b800608743278785055e0a5c2508b2d00f61e7c234407b800603041718ed280ab00043b8823500aa019e0018cfe80ab000c1578001046a193c3c284a1165a356c00182e31f05014600182af1e923d1c7a18cf1094201446ab80551d8a21c40518c6880ab0bd4596405180060abc2e48cf11e8e381c0288ec518d23984014868c809f000c04086db0cbe1964375804d0c9e00043c282af03ae01140278f491e8e172402a82bd00a201ec76281df18d101560018ef31e863d1c10e8d5705de015436482371d8a052426a84df137101560018943126e4f7c033404f8006020436d86d30cbe1bac157804f00aa09fc13687410e123c2c1718111128624dc033c7c9015e45b448240558006013c040865f0cb2013410e864b00020abc02a8871046a019c6ad8003014e31e2033c0031e01015600180551e1a354475e8f0b02224b1202ac00305d6075c022821d055e015403380a71a9d019e0018c4f048e3b3202ac00300aa3eac6b181110f82417a02ac003055e184c2e485ef0406126483f84571ac2129447f404f800600040eb80450102197c32c864f055e0af4028804f189e019c62c85c904fe184c101845708860e22027c0030c9e075c94280810cb2000402282bd009a014412b915301fe1b6c36b865f03ca0abc027827f0e823c3475e8f0b05ba05ac08c86fb1b29013e0018fd7008a07940fa804f06ea05bc78180030802123c0a890f0809f0ccc34985c4809b49cc327804f009a3e440288055000602141188f0e810b000c03382251dba196476c40678006322432c8c8280ab000c7a88ec518d21964441404d8006013c327864b0002015432c865f0db637cc1038231044e019c026830512c602148b68cfc810b000c6a788711839019e00182270d92019c4388d4e80cf000c0888e24809b07944a189370bfe02bc49c8905009a0764495819903b6148c2968da3090d0156001804f0c9e192c00087851ea235ac02a80671f72196c7d98111128224f4267893a80cf000c1188227191221c476e404f809e020202ac00305be0b6476e8f13128a40d4975404f8006193c32580010f0a0abc32c865f0db6013c7c880ff00a2015459d8fd700ce2a545498997150d019e0018c4900ce01ec841825a80f7000c1748ec480cf246c4918921123214fc4b540558006014407f8e61123624548bd83811f06298c1ed891680a3000c02c8e8911f2075a027c003009e41f43648b3b10e20bac5448a8f1526135c7a38d611dae3eac785830d0ff9013e001891b124624540578901125645b41bf891707b63e0a000c0030f0a0abc033804f00aa0204375808505a6025c00086591d6e035c0f0400180061e141578067009e015404086eb010a0b4c04b80c30ba201446b38d57183a1844115800125aa353c39587ad00f6245431f86c90bda19c46b1407b800601ec1b5891b124602bc480407b800614bc46e87c480a3000c3c28067009e015404086eb055e021406182d3012e01ec6438f4d00a208ac08688cd1066246c49082e3129101ee00182af0f0a019c027805501021bac04280c30ba20b4c04b82cb0c22031c33e8eb700f64b54395872d0f5a1d2443d823b1e92115c2f68e7f09e901ee0018c6905ce01ea063c0030dd6021406186710d92031c6348c8105ce204448a84c704a6114c97840c78c2202b402880c71cde2334419891b124624842c182e705f6151c21040c7800608ac1298f39261e1e5c3548509017d030e0018e791a8e30fc74e810d05ce24544a189371d6e094c057930f11ba2412042c0030ce6) (ReplayFast.packedGroup 6 0x226a1ffd273112d0fde9398b4087eb49cc5ba43eba4e627321f3d27316f50f5e9398898876b49cc58743ada4e62c721d5d27316410ea69398b22873749cc5834397a4e624da1c5d27313610e069398a5686ff49cc52a437ba4e628ca192d27314a50b0e9398a3e850f49cc5124251a4e6262a0d5d27316ad02ae9398bb4812749cc5aa408593220b22033c66500cd012e161804313220a1c04981bf06f626440218097050e024c0df81ab064a010c4c88287012606fc02580ab09e202120d5c99127d616ec128932103ed024e2b685730125012e4c88287009606ac2d784408357264414380970086316c9f581bf0e0207dc1cd83a9075902164c882871c3a025c021808518b64fac7f881bf06aa06ac1bdd321073506ae0d58325875218640fb41ab875a0e02042c991050e025c02184ff0d160214049c19f03560eaa042d2731322025c34585bb09fe0a1c70e8043037e0214361825117ca07dc334929707e902169398043037e003c042837b0c1a024c57a88fc8587010c4c89023037a0b0c0cd819f20990a1e05b8dc106863622021c32506fe0c941cb804324e222843bb81f6808738741cb81b3064a0f5c0fb80ad00860e2c1da828687af090492a4397864a01ec106841f04820e5a1e7d27100850dfe336835387920202192c32502ef07b40bb800c864b2f941c381a79d0a0e9205cc025034e13a413380b8811f023c035418da4e60c8c150409b8136055e241806a82a7393c724845b1c7d03969d682d2813f0e14335800280ff49cc592404d8ca60132035c0e500fe2c44939807f013e03944e7878502ae2e743e1876f0c4601fc072806b02a623ec53c8b4281cb01ac3c28157013e15f41de832507ae24340c689ef01ca2702192c78502ae495c595418d94f2054e04f83eb2202263204fd13902ae0fac0a98a610a7e01fc520809f00d5054e89c815700fe01ac8bd848b07a6054c0c68b8682a745ec1e9913902a6055a0c6c53f0319054e2be90a500d501fe3c2815700d615f40a983c700fe03dc530832517122caa192c78500d601fc0ab85351785054e03581530f0a01fc530878500d601fc1928b2b00d60f7c1bf432582a60c942c6913906a50c961be806b02ae054c0cf807f13de29845958bb91786039c7fc83e70f6e193c24a810116c20f3c8c080db064a25ba0a9c3fb02a50dfe03580ff02ad0dc606783ca82a71e148bd806b02a601fc4f741538f0a055c2a0837106fe3fdc893814702a644742c9437180d61e140ab83f700fe25bc53c8309173a0dc45b043f780d601fc59543f38796035c03d43ed94e626921f5c9a700d50cd61ef939085a30b445ce406ba4e601ac3c2815714f22d3c54e8ba080d749cc3c28157066a01ac4ad8b9920f61edc0808a4d07d61254a0b8b4e87d749cc3c2815700d6256c5cc8a4d07ce13d406f9112866b49cc5268b7300d6256c3c281571636267408087b713a62e82035d273149a01ac5d0407f866a02bc0ab853f00fe193c88289d30d3242c219ac0af02ae01fc24a8a9d14690c9e1848326864b13ac89284c508a6158c9ff81bc82af49cc5cf815707d6297a0abd27307da2e1419a832503862f145cf83f313da01fc594849516be1a7c0ab8ac312d90fce1f68b8507e6455c52f43eda4e60fdc1f68a5e87ef49cc5cf8a7916be03945e243f3a4e60fb65cf83eb815e2f12138c0d7126901fe1f3878504e2297452f89d3153a1ee451a90cb11ea29042848a270c760f1403f42e5877a029a138c78504e245ec2459157201a0f4c172818d831a0ef45a183eb170506360c690df17050b965c28b5f0e3e2f02138c78507ce0fb453c8270809b1984026427196be270444388850afa2e743dc87c321961dbc4f083c5121a103c13882e500fd0fb6939834b06f60f1412443e787ce1e145de43e7977e0fb45c083e714b62eec54e8b5b07ee43144f443ed87ce296c5df853f24e62e6c5dd88f510021ec453c913b16b50f9e9398b9b015e2efa0ecc6650cce0762196c303094609920f8c03b007e0b4a04dc09b065a11840f8800287c70b1c12c82d304c61994329820705aa1734116880924f618020ecc305034211740ec41fd871a07f21f0ce511bda37fc6ea81ef1c9905162128144825704ac3ce806682bf49cc0af84dd223506a693981a8824318d409043dd83ca07a41ee81f681ff0f144a440c781fe031c15743b582f23d3c93880430b5a034422281ed008604c4096831f0ce6120c1e48e1d055e000c22c83b51b1d0f762d985be87ab0c241ef86ce859b49cc1ff41498aca15cc0df40c380ce0f5406181490599030e06193e287ab05ac0618f72879b078c91b43b79a5235dc0838c988007000c7d040b3800602ca006c003001904860018120803b000c00e43b5800622020f8c00303e10a76001829c8767000c26143b1800623a21d7c00311dd0eae0018848874f000c46b417d800605f21d2c0030a150e860018792873f000c2d2439d800637121cdc003125d0e66001883a872f000c493417b800605ea1c8c0030d910e3e0018620871b000c48743898006244a1c3c0030fe50e160018d3a8703000c384420b8006082a1bfc00311190df600183b286f3000c1e6437780060fca1b9c00306e50dd6001897686df000c1d7436d80061c921b5c003116d0da60018d9a803f000c00f4367800639821b2c0031159)) (q (ReplayFast.packedGroup 6 0x20c433f4035805e00b43358034805f00b442f8667026d00b6000800d06ca217c4994029800205ac0d080c3021a22cc0b7400580520014016867709e202a405a8254805b00a4335865f0cee00bc0f682c700ae094c07d8207005a05e2017c029005e13b405ac06b088600ce129820708be0bd2017c0290cee001433582af0cbe1c6c0178457016a015c07d803305a902e611f817b050102d611f825b05160844029c5c904fe07ba017c06b088613d405a80f3095e18441a7802f047e084417089710ec609fc8da402f8c820c6c176821a800b00a433582af0cbe19dc16980b9000a0004129802f04b100ce3088053018900be0898262800b0414278844300d602d4079802f047e0994181832d00660012017c05301ca0a0401782f681cb0b846bd8ea4817300a43358677001900d609b885f09c100a60148035027a000c05482550886228c06a403580062864014800107220d9c12a8129006900a6330866d0052050419182af02ce115c072814106460004157818d00ae045405c82df056e0bca05cc1150172073418a8321005a1ac4152872b0e4608e205cd04f01710636191826d05d60a442e486c508321f3411d872d031a16241d741838372068411481b682cf059c21f800282cf000c023835b00010506001804b0631039612d828b05d2097c3628a210f9612843918265054a084205cc35b0b920adc15282f31b320b2a02fc04b070900a618f831d00061fe408280a90cc219b40b3829d068200a440c807b0b5a48f2014c2af04de172402f839908c20ec40148aee80bf096c174825f1e96080200dc67301010056116833b00be01ec0e7803d06ea054400a801b028245847bf87ef22561f1c13c405f85c601ec0e7803d03821a4c0c1822d06e602e400086510cd6197c169841f20ee16bc19d807b029a0cfc28482670ac20cdc02f86d9071102e6171807b039e00f40e0814d0bf608b41b9837500fa039420f80b906750b8e1168e1e821304e40848000845b073c1ce849e839f4f440e7849e83b301ec0cf83890b46013a0e7c13300f605340a781c1069a01940e781d9033e013c4d4838906be1cf20ecc36b072a43d20e7c20b10be0b4a0e0c339071a0b22099c1330a3a00020bcc0530bde088c93a4129815205e400082590252094c335835882531994094884f00d619ac09341298152213c17a81e3058e081c2e6817904b204a422b81c103ba1ccc3d792e30ca60b520e0c179115206ca054c0a901aa06cc0e08e8503d9070606a80d1246906ce1e680f88347173c24e87bf101902a6098812d01a2035433686730692000c7ff87768027004c05481a282f7117c17b417986460afa094c2c7045a081a093c0a705ea116c103409f83b2027a021c043037903ce17482ef08be0b8a05ac25b05e2117c18b40038906000c035401181960c2c06883cb0d4a004409280f3085a049c2d080d5016a07040bc80f8816b02d450c8129090601ac1e48002816b14040bd82c1039e02d41d181b320d90c2e1ee80d484d713c403541a3a2ce068a0e6c1cd06461fe465d8131025a120c035826b0616117471c430b839a0c8c65d81311c8109ae0e68323197604b461741cd856e32ea026c45f00d500060ce804d08da0004246846f000e163426784bf0896130c22684950f8e193c23d85690ade42cc20983d3210a1002000c46f009a11b400080070002160c026846d0a7e4a6c26187b70f72416c8658a7f08f6142424a83970c760734225404d833a013413542a9833206f42b283fb06fa03dc00f83f284d729e40ce848884bb113403540bf903a02fc13590f4833b0f1434980b682bb1524035404d8696130a000c785000224444bf848d0afa0f140ce8959009a25340ae8346800312341e28001129a0aa412e83ba8553122c200425d870625fc2be897f091a29dc486400184ba256435d800084bb12344bf9157128610043b688fa800312344bf825d102e479c2008161091e25cc29a8001055e1b3431b8635100610bc87e91e3277a20944bc854d20c21f1a000c97f12e618ac0008a19091e1a4c576849d061509764bf848d09a60cac4a684ef12b2479c200839322f624ac40e894306f2097436c86d505520abc3188972872713bc4ac86bb06562534269897f091a24448bf83930d8e1c8413f90cb0d9913be246897f09a60cac4a684ef0802123c29a915723fa2442277c48d12fe134c195894d173a1f0c3b788fb12850cae269832b077701344ac432b865612344bf8b9d0f861dbc5a289428657134c4bf848d0802122c488804d20322562026d0a1009a1422180c26904ce0caa0edc1e70012004c03181da84bb0eec12e8301043509861e38c8e814b098405244e9a2e201aa270c67d1062075a0d6d27303590a3e939828e84ef49cc13b44d7a4e6260a269d27311e513269398774898749cc4b144bfa4e61c5a25ed273155112b6939883c894f49cc4604323a4e60c8a252d2731549128e9398ba2893349cc5274497a4e62ea2249d27316a112469398ba6891b49cc4b24489a4e6251a23dd273129d11be939895c88db49cc4854469a4e62eba232d2731755118e9398b1e88a749cc5bb4451a4e62942225d27312bd11269398bac888349cc5bc4429a4e62d4a211d273176110869398aa6883b49cc4ee441ba4e6279220ad27313c5102e93989be881349cc5be4407a4e6) (ReplayFast.packedGroup 6 0x97404784c101b615bc26b81ca81db114c147914481af035c3c2818e81af10241fb800f23ca1102068c00f0a8e1eac20687ba8033006400740778a821eac3dd91190f624d1427d851b21461ab2035c041036d003e03b800f2272063a007c077033a0f5c22083f5001e0344076814700f6035c067851100d6062a076c7190881003e2208719028e0fd403d80bb00da03b4161800f09ba152c06e83b481db003c49580db08823fe43dc87c320361c4c1fa84dd01da01b408d80bb15c601ea076c3f508823fe43dc901b203e051c8c480350c8901de4ec83eb0f0a063c05789890022274c3e1876f07d60f1403b840e811f09740bd84c680fb199465a82d280d7462401a4043888246241fa400fa272063c008800f148e010c06880d5149601ec0a390c1099600740004043801e004489c8a47031e023c8c48a42801f010c007807b028e44e40c7871921b9003e03d814f028e003c89c818f088201f41fa80ed15ce11dc01a8131204a01aa076c07b028e063c84a84cb051e03b409a40d18792001203ec4412272063c0478ae707e9010e00780d5019603441e4800500fa11dc212804283f30f140c781f903f6004410089d5173a1f0c3b78b63162908060c790df07b647d44d741fb831e07ec40590de83f7063c4ea8da9148d07e60c781ad03f2202c86f818e83f3063c0d690dd148d06b6008917b07a614ea0c7cb97031e2d2c0d683e7078a2c5c35c8b93061235ba0c7c1ad07ce2e5c0fd848b14922c5c0c78d6d0ed21ec40fc41fb87ce275c0d68b170f2a29e452441f98a364d145c941b1834209740d841ad8022331a0b1c1630fb901ae035934b035907de1e2830901c212ea082c10524950266082809883df04146c34095820a025206cc10501b103f608280fc813b041404e413d820a0c8a000c13d000104d609a8000827304e4000413b827600020bdc17b0001077e135800081230244000408f811e000206ac0d50001073e2758000824b049400041cd89e60002097c12f0001022604480008247048c00040d181a20002066c0cd0001034e06980008197032c000407d80fa0002076c0ed000100460088000803b007400041c78b06469a0e0c3a30601031606282068183030405341b38a6e071a052c27d0149066e0cd82d682070fc408140138016004a011c1b3126500860108022837f08d422c409988ae02620dcc457087906de22b843e80d7121c03541b188fe01aa0d6c48100d50686272806a831b11cc035418388ea01aa0bdc4e700d505e6235806a82df18340354091812201aa0b5c60500d5059e21d806a82971824035414188fa01aa09bc47100d5020e041806a8117022c0354131889e01aa096ca6d06fe0f1421982f482532354774822f2211043e2b3867115090436276806a811b023400040fb826e000207ac1d7069a04ca015c3b300560a4c13d8ce481e7309c37e8115195d026e742809a81d7317c22d846118b903967908f1d08ba318200dc48300d60394075801b18dd03ae22d846118d90396241806b1ec631c422e8f5a806300c400240c9851a36da062cdbb051a37e2060cdb9051a37da05cc3c3000901e603c80b902960bda01bc37702961e041904031821e00c401b40b980f2052c14f8f5c80f333cc68b8295060d0136241804c809302bc4fd4011802201ec00e8373095201e453c923f2056012407b912b01ea1682024c01103321e140df801d14f201ec1b984a92056387c03c86490a9e1a4c91f821d124a1584816810506de37c402480eb0b421b6429884550b6a09d47828d03259a271205ac0c30f3a0ac2054c50714fe110204fcc3324a637fa042ce85036501e60088014806b1534035402f847a211200ec31d003a19b401786a1063a0c7c0fc831d005e0074336820c805f007433b86730cc219b418e831f024a02a401a80790eee16b40174079803a19b418e831f0cc219cc33b8125015200d43fc81f680bf08541ae8e1c806b06b405d848300d601e402f8b3b006a073203cc1ad090601ac05d80851676073462f828900f10216241806b120601e414d80c880f3204c7e6405f80be118422d8c410536323202fc05f05363aa47588c430f32352202fcc9308ba3f4a01ac46108b632341448c5c805f03442224029a15a0b34372401d863a0c7c014880f07920072014c73d079206c200ec005025a03040fd828280373d6422f8f62800b007400d802900961e340018131000a0c8a00dc01d0052012c00d8003026200bc74283cf0eed00be01782c7003a0abc142822b0cee0abc142801d009608ac3398002805300a400e802f006a19dc8234035805200bc00e804b000619cc823402f809600bc00e402980960074014802f8cde19a400140298096006c001801d0cc619dc157802904a6060c02f83050372077c0db82d900f21b1200dc01b003900a600e90570692007402588390cde000a002c21d046609041228005036100760bb801d264200a2016c48500d500a60148177003a027c03584f1005a019c0014029805e05dc00e866b005100be00080a704a6046412c402d8006482c41a401d801a00bc164802d088600b4035802f010a007405c80b508be0312016c03509e200b201ac035010b00bc04240c584ca09f410840b5860e09f417f40858cca0f0201ac003010a00be017802d006a02d4278806b0186110c04f40b5826e))) (q (q (ReplayFast.packedGroup 6 0xd0c80f8420807f006400a803f0006008c990804300ab36e47248e370cca194c0ee85d31c8208247224043805e1324184835109ba2a3201fc0030046006401780c1061a1322011c015007e0352001c01503c6000c70c800300320054011804301aa20d43fc8295024d010e0218e1480a7129480e84208087136c26f84d51562471c55740238006008c0fe8e16805f16140ae859a804700540f185fd0cfa00bc02180d5019620b40114043802a078c2fe867d0006010c01188af052a20c418680a700ae01540f0404385563772017c01503c617f433e800300a637247c885f500e9000e00a81e3071a4ebc001845903fa1ce491a90770556171c7268e3d1c8e116c1f04003871a4ebc00a81e31ca20e349d780150006391c14a80cf01aa079408c81111866010c6a0400383fa006400a838d03ca0a5c10380a70e7248d4093800305ea035406782ab005e127408880431a6206940ff4043835e35c402c819a8033006410e804300460d140348085043a01ba034c21d00d2006406680d7012a2d1c06840d7843a010c011801901ae19941a240e78a12003a06bc0690f4232d400c40cd843a010c01180190cce0d12021c069003208740218095057603340688671186903466088c271ef60002066c043043a00640348095057603346e38cab022600043388dd6819b0894021821d003201a404a82bb019a19c470040cd81e6000204ac363010b021411082251b5d021603484b71b8d010e0348019043a02140218095028203346e48187013a1e840688018819b006404a8141010a010c10e80d7030e027406680d18cca03541694095810a01a41b4821d012a035c0688daf0686127c0c08d8081a300640688085012a19c4021821f1b72199432c82d31b7a36fc308915108f236dc2e7849d25f21f543d68971095e12c46978123061e057a06bd1371b61034604280cd80d21e8204ac08500d237246d58369043a127c0c083431afd021600c821d05760052034c019012a087400c808500d22d1c09940958be6087497b408f807605940b480950199021600c85f3043a46dc97b810f00b501d697b805a80d336d400c405b91b604ea021c01900ce07b201fc08503d9006610e803f011e010c54280d109f200640f8805d03ce0b0416980ad004a1404975805a803301a400c402f807601740f380d504e2109404a818126a2061c0bf8357043100660218a85011e034427c803f005e010c04780d109f201d400c40d1844e087c6dd406980d20acc07f4069834e010e01f821d01ce035c06881e30bc2010c011877d00d204ca021c21d055a00645fc804281a303b406b80e7007e034407f82ab005e006207fc21d002903be84e827481a3035c047821d01de075c09980b125fa41cc06885b521b243d2077c21d008a4ebc61982311c9903b610e820a81af00fc06b808e81cf023c01f821d08b2035e06b87911baa089c72640d781ae08c488140d79b9e0894617408f807e37e404788d31b8e088c6d787911bfd023e5f3803f043a01d4047835d0032035c542805d25d6016c0d382b30029016e169805b0cf9035e59d801481a3018c7c88f171cba073c33e408f843a4bd41098a8500124ebc6ff4075807e08741ab81bf25ea2a1201fcdf12186087401f806f83c6005201fd0c3043a092470c8e17052a089c7e48dc900ba00fc975867d1c3604bc3088cb125920814709403fa186087470b8fc9007e089c6e4805d17d2025404c803500de087470b82271b924bdc7e4406f8bee059497a4043858a04cc01f833880330ccc1f7800f8032003c0578074801f00640378043146200640088043001e0c24582400f8f0a063c00782d1003101d60218019169a01be3c281f88087010c58c807514f2010c525801916320f7c0378147001e144c0c7406f80862c64037818f00eb29e40218a4b00320f7c0078b8d238e13a43268b9080df29e40218a4b00320f7c0078155171a15ec073927f17221edc08083350396036c047864f039e1312021c019015e003c00c8a790086063c068808f0a8e1eac3e1876f0f6e416c2be8a431446098403780bf148a133c06b801d01aa077c03a863b24ba458c06d85190b1e03ea06bc30901c20ee403d407594f2003c00c8043031e151c3d587c30ede288c13080d101aa4d3c03a40bf84ba0684888408f8ac615c40de406f94f2003c00c8043031e151c3d587c30ede288c13087b720b615f452183d101de28241b6806f148a1044327842b00eb135c07f406f89b215445db82e705f60fb2021ca79003202bc52191c7148a288c37484e900862edc53a8cb701b618ec0e6807480871e3c80d815b148d0066204800f0f0a063c4e987bb081a035c00c82c322da0ff435483f5008602ec9a7909f11ca1b8405f81d68087102406b8785031e0064161801109ba45b406d89d30f861c4c3dd87b107fe101c007808f023601bc316862f00e23ff4356869d0d36460a00cc40901ae1e140c789d30f7644643db8101003203b402183f481db003c076863b0c9e071422940ed801e05540e180ed037a15941da84d723b103b60ca85730e520f4c859408f88121e140c789d3038e1ee2021c4090f0a063c4e987bb22321ee400c807b01761e1c2be80d50c6203b40e784090f0a063c2be89d30f721e1c3dd9119003201ec05d80d50c6203b4327800f02aa1edc08080430386) (ReplayFast.packedGroup 6 0xc403c82b108be19c401b406f9ec231dc22f8f6e80d30f941ec838a80ab03ec42f8004803709a40074005800a006c13d805480bf177c2ec867c8097037c1434047808e0434004402780e6003a005d0d9001d0026005806f008e060c0d0800925d2178c025809e8017011c0c680090bc63934023800902ce178c2d5808300ea01bc0c18a190016009c16980450cee41cc6e18cc31ca60ae46eb40279432011c04180090bc6059c2d985ad00be0dc4013809680bf2864023818300de01d404180090bc6059c00581a10176036c265843105fa0c6408f870f0e221e1c3de907b15662ac48638ab4801716cc0cc800b019e074a013c2c107460ca2005c5ab05a601143318677010a0edc005821700be076a005c00b19ba34ac65382f91bf9002e15c927d1dd9002602381a1010601d4037818d030628649e3844505a6002400580270cc60c6433b80fd00d2021487287330f5e212c04385cd0c0617b47f440878b92180c36285eb042e3bb2042cd4d188e041c6694083a7064c8403d4075808e06340c18a19010a28640238137030605e40c6821d010619dc0c8807510f22ffc5fb822f17b1020e10e8082810b1ed433b81288107101403a8c0b0eb22f7203ac36127d101be02381de80d7095400a404780d6286402381b90c6e0b4a035c6770372178c72c40699a4a35cc0838c96808f011c0db405d8662099c0e083f903d5016e1fd800e80af0fe4007405582ae03ac072404b8cee3962016c1ef0ce200b2022c31903ea0b4a012c08b0049010603581b701a60002012c0830049008e0118258807f0e0c1b54039802e0104700803f0006012c08c8117186a330c01d80451c9e1a0415982c50c5237bc6e180391c06375c11e8e1e808b380408c80451869013626d84df0921012e0208e01000600fc06a8001012201ac0a98045849e387a020c01d002e0d4c020862b057e01144294041802e0104661804580f6042c08a8c3512fa387a020ce5306a6020400b82b7054a370c6f78613008230d40d18e3f1cb2408c022404186a60adc6e180cf063202040208d430fee35c47448163008b0d0c6c540419ca60d4c1528def0c260adc6e185d1002e011472b8679212e11e43a28e3f0dee1c2c02040458cba4bb472782b51bad010e0488000805f3994069802e8083174424e8436807f008c70040399cca054a00bc0171b7200fc71b80410146379401c80191bee0b040ee872b0f5a010c7208e490ca6391416d86150bda18fa021c017008200e416086651c9100e60268e49007e0114020801701460c6400e8bf10cda010c330803b1c8a00e40f3805d22ba084c10b8099006a023c2fb40399c82005c6dc803f1c6e00e402080a31bca37348de87230e56439201fc0171b72029c1a18e472046361200bc041007e012c25a8016809b19cc724404b807e012c12182b700f6021c723404b9c2a00fc15b804b008a064c03d404b807e090439c40459c8230b40268e36807f01046f28df70006008c0fa81f3008a00fc61682c51c86184c70a885b046a39046e685c90406117c7328e36808b37dc02580028083011465c80411a7a042400e8107185a01541508243027901560228cb9008234f4084801d020e30b40be82a71c92010e721817d063232e46dc80a70ce6198472286111c8e010c96791bd067a01741098e1506ae3822021c5b9204601ea020c0451972029c0208df725a20074721829f05420c646dc80431c8a1844724867300aa4b3c03d85b92046391a02ace411b7202c48de822f00c64bf46168e5d21b203ba021c6611c910106020804505fa00fc00180430097091c70a404385fa0b4c3298e488083011417e803f0032008c0018e4500a636e416980411c6e0774396874900860c4c1708dcd047a3852021c2fd0006008c022803f00a6012c72280590085014e156824b0cf9010e02282fd007e006401182d30086010402a404b85fa00fc01e807a808b01146fb800300460acc1cf80451bee008c1598e43055636e42e88019009602b40f480a700ae38c4201805280af01146fb8023055636e4053833d0686391c7048d851c2a0d5490f405381aa0f4c1e587f71cba30b403192d51b9a1cb416e8310808b012c05682a525a204941d3804501b1012e69e805700a6012a02bc0a71bee016c01182ab1b720cf41a18e091b0a38540a1843880970a9402590571d0a0e9a025c2a51b9a3a1472183a70f1a4fd47208c2d027e012c71b40539d0a0a9471a83a71c8a415c17c8dcc808702640828043016204241268e14808736e405381e9068611dc6c24041807e36e465c80230032177c02084791cca49f4720403f8dfa0002017c00101220224732402380462f94742885f0211008e0118003001a48dc056882d02de19f2011c003005e008c07c81ed0c3a18e4305803e804705dc01792470bc224cc0228e65008609ec01140439bc6116c22e8de7106e3092017c0a701820a5413d8e43248e3792011c127106e0012001c003005e03e40f6861d0c72000c01780c103da008c2ea803f8bbe0314093845b019100be0118019002a02ec06a805306122a3480e8a908047000c00c802f004600fc16080430612015c0348a8d09ba2a4a034c2e5001d015e1848a8d152613740538db9080638c41d1833d1c11010e0018019004600bc2648db9003200bc25e84a50b2a1ee480d84c9014e)) (q (ReplayFast.packedGroup 6 0x3c3c284150002272489d87f50ede13f44dd401180220ff40064011801a016c3c2800f1402272434f89fd197e1052007c00d033a1e14055800f002600d400890b680271e1421184a7092224ac00084330026051c0a7814d0a0a1bb40d9844880271e14000804d0156003c21184a7092245ec49580db02c201ec0c480bb00261f4c0368073179a056c22487a30c9e29e40518711075201448178089041e0472007c78508461244008800f006a4d0434f8a79012500463c284230a7212442bf84a71256036c0008147029e053437692270892141c28b916e801f1e1421184a7092245ec0b0892b0c8a0cbc03d80590ac6004c01d814506aa024c34f8e89268202fa006c00d033a1e14003801100fe0044000800f002a125c2ca87b7020246040d54015801e00440009127092e16543db8101133a1aa404f80830ab611a2008c001001e14fc89385930f6e040400883ad2302267424986a9013e020c2ad84a28023003c29f91270b261eec3d8801107564dec00a86f30735005600084dd010e005a008c00f0002137400b853f224e164c3db8101133a021c000800f0a7e449c2c987b70202460406e84dd002e00440d092e921fd003e00a87bb0f621ee480d8499064a14d41c0815b21d2140c0a38431012e00d400780150f6e416c000849909ba0a1c256878502ca002422892e900ea26cc80084470c76233c280887d1f122f7c0678025005900260d881a104ba052c0b591950d2a0022007c0150f72432c3c380010932137405e84ab0c62156400740158002165424c4011800216543dc901b0356056c214400f87921b32006c00d0002003c0088251083a0e2c26e8595002e1edc0809181010e102a008c00f001a0004008898f130a13742ca8309002e1f0c3b78015013e13f44c3401580024ba42718d350cee350a008c011015e26f2008c00f0002004400a801b09ba02bc4fb401b87be000406e80170e1a19dc259815900da02ec87c4015800200e426583d503410046007800107be33bc024400f8f0a33a2006c785000200344ca841526ca26ea006c001001a1374007825109720e2a007c001001a000426e801700d216543e1876f1612011c3dc90cb0d760ef416786cd057a0bd44c2849b032d003620e898f136a0ef41394009a3be105a002c001004e193c001c08f00b6020c00f800e80031e1400e800501aa00340018001008600e403e83c50082049a001c0050012077c008801d01aa0054001800d078a02041f18671071a00cc01486a90041004600e80d5002a003404680108007003400e800301720354008c00103be00241e280810ce200ca001c01d001a0044046800280230074008800d003602bc0018a65131e024403b817480370034057806d003a00440068003012200ac4ca801b025e01ec0a3817307d1006e008800d003a005c2668a690c9e008c00d812c80470f1c0114003802a0264001806101a900ae2c1806d0022024426c9189002e04bc03d8147159a264a00dc05f005d003600d802b001900a68158248801b40ac9e84005803a00340148005018900a600e80c3001a0314335866500024c8402a400d803a00a4097800c8053007401e401b803a006c0148031006e04bc01ec3c9004500de00e802926420e1c06180670cd60152018c0c5003500a600e801500f602340a7838f000202d40ef866b036e00c200dc01d002200ac06a801500f602340a780010036196c1d0885b0ce2227c014401b81aa007400a808d0002132c008913900f600dc003912703be14f42c887b92196406c0998063028e01ac01e803f0152035400e8015011a000432f8133006e018c03581f504ae019403d809b003610bc0e48426807f035400e81d7002a0234099803700c6095c03281210cf6022c03c80ad0dba013a01ed2470cd6195434980a9030a029201bc01d01aa005489c808d000200240ef813300f605340a7821d013611dc07a834d014219ac3338655006e326c963806e80570074015800d005600745f280950e6a039a006c00d1266491c1d2402b8056035403d8147003a005404d8011007a075c1698045073e00fc0e68087077e001c35d925102e900ae354801d0136004401580d5002a01ec0a3803d03ae0b4c022839f007e073c0ef81cd000e2b9c59387b720b6008409980db176e1192010c07b011a008201fc0010272014c12380b1010a017201ec0d5029201ec00e80150d5218d431b8b1300ae000409c808d007a00fc010c247046e00840a8402b8022007405986e9000e0304062866b1d0a00aa062c01d02ed030600e9237003a0e1c07c402b8086136401540b38d52007404d80c3101e03a42f080f08087010c00a4007800e0dfa04dc0b301aa0dca04bd13b06f50176354805c80af015c04b405581360152002d2470256264433586650009006e00d863503ad001e24880070155029664e8f791e6a0294696402b80560a6492380c6813304bc00a406980d20262030c3c304b1003e030800e80bb017400740ad83b2003a054c3830151029e8ab800e81470aa4007409f892a003a028c38300a102661c18276812f040c00740958706223a00fc01f001d023e07b800e81170e0c87a40898706208a043c55f001d02161c1900e81071b040074079833e003a030d12b0ee6018407e407581c203742284073835e01640cd8104806f3c7c0da8c648063) (ReplayFast.packedGroup 4 0x693000a06743c2800102e206a40ce87850002108c002924d001606743c28006800300240028001000601c40ce85410afa164c3dd9119230e15e421440098f0a00040ce8003009a00140b88017069601c472c8c330cee197c338866b013a002400c8dff1caa39340dd8dd50bda0b842334009847a3872001c0050a8200040ce857d0b261edc08087850006057c26e80bf0c9e15bc004849301ce468c1d6899d093100260ce80010006137454e84968007003453c800d0002005c0d08003033a002492b81aa801b000400b81a125d235040ce800100ea012c2314009800a0d2c0b8902b1c390016008800f0012000420e84dd0af6003420d853f0b221ee48658a7f0009004600680a70d260efc05b400f8012003400780a7077a06b2007c0090002003c2ca8011000a0032008c7b921962784004400f936a000400489f713a61f0c3b7800d059e0c9c04189c32346027c31d81f713e10026006801302da00443c2800f140227d420a882b000227f400a88f50ff6200c35483fd22da416c3d280db086a056c218800913f213440719001088e18ec0e84015801e1e1400989f5082a000404f80870d2627e426882a280271e140078a01118a004a008c00d0332148c00881d48027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27061 : (runProg 6 (evenMask 217) (s27061,get4 s27061 0) p27061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h64 h78 h80 h87 h90 h102 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z5048 u124 124),Z936,Z936⟩,⟨Z1625,(R (R Z6562 u28 28) u58 58),Z1625,Z1625⟩,⟨(R Z2650 u56 56),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z175,Z4472,Z175,Z175⟩,⟨Z1100,Z5322,Z1100,Z1100⟩,⟨Z1885,Z6850,Z1885,Z1885⟩,⟨(R u120 Z2892 120),(R Z7432 u58 58),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4768,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1203,(R (R Z5496 u106 106) u124 124),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6997 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3372,(R Z7588 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z605,Z4921,Z605,Z605⟩,⟨(R (R Z1465 u90 90) u124 124),Z5718,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7176 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3654,(R Z7704 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R Z5223 u87 87),Z992,Z992⟩,⟨(R Z1675 u80 80),(R (R Z6764 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2719 113),(R (R Z7362 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z4520,Z194,Z194⟩,⟨Z1122,Z5368,Z1122,Z1122⟩,⟨Z1959,Z6886,Z1959,Z1959⟩,⟨(R u43 Z3015 43),(R Z7460 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z378 u16 16),Z4794,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u120 Z1247 120),(R (R Z5545 u87 87) u106 106),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u107 Z2229 107),Z7028,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3462,Z7618,Z3462,Z3462⟩⟩,⟨⟨(R u109 Z657 109),Z4954,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1501,(R Z5758 u124 124),Z1501,Z1501⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7255 u28 28) u58 58),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3710,Z7776,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4220,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,Z5259,Z1026,Z1026⟩,⟨(R Z1780 u102 102),Z6786,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2810 u56 56),(R (R Z7383 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),Z4570,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1138,(R (R Z5423 u87 87) u102 102),Z1138,Z1138⟩,⟨(R Z2043 u111 111),(R (R (R Z6930 u16 16) u58 58) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7499 u58 58),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4821 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1315 26),Z5653,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2249 43),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3521,(R (R Z7651 u28 28) u64 64),Z3521,Z3521⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4993,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u62 Z1528 62),(R Z5802 u106 106),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2518 113),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3763,(R Z7795 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4346 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1063,(R Z5282 u124 124),Z1063,Z1063⟩,⟨Z1856,Z6813,Z1856,Z1856⟩,⟨(R u120 Z2875 120),Z7406,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z310,(R (R Z4682 u106 106) u124 124),Z310,Z310⟩,⟨Z1155,Z5464,Z1155,Z1155⟩,⟨(R Z2072 u56 56),(R Z6961 u28 28),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7549,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4862 u106 106),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1394,(R Z5677 u124 124),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z7139,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3609,(R Z7672 u64 64),Z3609,Z3609⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5015 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1583,(R Z6165 u64 64),Z1583,Z1583⟩,⟨(R u113 Z2555 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3820,(R (R Z7842 u58 58) u64 64),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z5197,Z960,Z960⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6682 u58 58),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2666 120),(R (R Z7347 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z179,Z4480,Z179,Z179⟩,⟨Z1104,(R Z5330 u87 87),Z1104,Z1104⟩,⟨Z1889,(R Z6855 u64 64),Z1889,Z1889⟩,⟨(R u113 Z2934 113),(R Z7443 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z356,Z4773,Z356,Z356⟩,⟨Z1209,(R (R Z5524 u87 87) u102 102),Z1209,Z1209⟩,⟨(R u43 Z2210 43),Z7004,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3388,Z7598,Z3388,Z3388⟩⟩,⟨⟨(R Z612 u80 80),Z4926,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1471,(R (R Z5726 u102 102) u106 106),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3675,(R (R Z7739 u28 28) u58 58),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R Z5227 u87 87) u102 102),Z999,Z999⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2731,(R (R Z7366 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),(R Z4532 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,Z5377,Z1126,Z1126⟩,⟨Z1966,(R (R Z6917 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7469,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z385,Z4802,Z385,Z385⟩,⟨Z1270,(R Z5554 u87 87),Z1270,Z1270⟩,⟨(R u107 Z2234 107),(R Z7033 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3467,(R Z7625 u58 58),Z3467,Z3467⟩⟩,⟨⟨(R u109 Z664 109),(R Z4960 u106 106),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,(R (R Z5765 u102 102) u124 124),Z1510,Z1510⟩,⟨(R u49 Z2505 49),(R Z7270 u58 58),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3716,(R Z7781 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z5263,Z1030,Z1030⟩,⟨(R u43 Z1789 43),Z6793,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2816 120),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z273 u14 14),Z4596,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1142,(R (R Z5428 u87 87) u124 124),Z1142,Z1142⟩,⟨(R Z2048 u111 111),Z6937,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z7510 u58 58),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨Z463,(R Z4843 u106 106),Z463,Z463⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),(R Z5657 u106 106),(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u107 Z2273 107),Z7077,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3546,Z7655,Z3546,Z3546⟩⟩,⟨⟨(R Z748 u16 16),Z4997,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z5820 u102 102) u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u49 Z2523 49),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3769,(R Z7814 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4360 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,Z5293,Z1077,Z1077⟩,⟨Z1862,Z6820,Z1862,Z1862⟩,⟨(R u120 Z2879 120),Z7415,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z323,Z4734,Z323,Z323⟩,⟨Z1159,Z5468,Z1159,Z1159⟩,⟨(R u120 Z2083 120),Z6967,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7560 u64 64),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4869,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1409,(R Z5687 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z7143 u58 58),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3616,(R Z7677 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5022,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1598 u63 63),(R (R (R Z6254 u16 16) u28 28) u80 80),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨Z2574,(R (R Z7328 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3854,(R Z7850 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z5203,Z982,Z982⟩,⟨Z1652,(R (R Z6715 u16 16) u80 80),Z1652,Z1652⟩,⟨(R u49 Z2682 49),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,Z4494,Z186,Z186⟩,⟨Z1108,(R (R Z5334 u87 87) u106 106),Z1108,Z1108⟩,⟨(R u45 Z1899 45),(R Z6872 u58 58),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7452 u28 28) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z363,(R Z4781 u124 124),Z363,Z363⟩,⟨(R Z1223 u56 56),(R Z5533 u87 87),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2216 43),(R Z7014 u58 58),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3395,Z7602,Z3395,Z3395⟩⟩,⟨⟨(R Z616 u80 80),Z4930,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1489,(R Z5735 u124 124),Z1489,Z1489⟩,⟨(R Z2457 u16 16),(R Z7200 u58 58),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3683,(R (R Z7761 u28 28) u58 58),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4198 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,Z5247,Z1008,Z1008⟩,⟨Z1731,(R (R Z6775 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u62 Z2754 62),(R (R Z7371 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4544 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,(R Z5392 u102 102),Z1130,Z1130⟩,⟨Z2006,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2006,Z2006⟩,⟨(R (R Z3077 u28 28) u64 64),Z7480,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z395,(R Z4810 u124 124),Z395,Z395⟩,⟨Z1299,(R (R Z5561 u87 87) u102 102),Z1299,Z1299⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7054 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3495,(R Z7629 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z714 78),(R Z4969 u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1516,(R Z5774 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2509 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3733,(R Z7785 u58 58),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4254,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,Z5270,Z1036,Z1036⟩,⟨(R u107 Z1827 107),Z6798,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2867 120),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4626 u102 102) u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1146,Z5449,Z1146,Z1146⟩,⟨Z2053,(R Z6944 u58 58),Z2053,Z2053⟩,⟨(R u127 Z3238 127),(R (R Z7530 u28 28) u64 64),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4850,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1383 u28 28),(R Z5664 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),Z7098,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3569,(R Z7659 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z767,(R Z5004 u102 102),Z767,Z767⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5838 u106 106),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u49 Z2529 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3799,(R Z7822 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z159,(R Z4388 u87 87),Z159,Z159⟩,⟨(R Z1091 u87 87),(R Z5304 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1874,Z6824,Z1874,Z1874⟩,⟨(R u120 Z2883 120),Z7420,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z333,Z4740,Z333,Z333⟩,⟨Z1163,(R Z5475 u106 106),Z1163,Z1163⟩,⟨(R u120 Z2094 120),Z6973,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3317,(R Z7568 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z565,(R (R Z4877 u102 102) u106 106),Z565,Z565⟩,⟨Z1444,(R Z5699 u124 124),Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R Z7161 u58 58),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3620,(R Z7683 u58 58),Z3620,Z3620⟩⟩,⟨⟨Z906,(R Z5029 u102 102),Z906,Z906⟩,⟨Z1604,(R (R Z6270 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u49 Z2588 49),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z5212,Z986,Z986⟩,⟨Z1662,(R Z6729 u58 58),Z1662,Z1662⟩,⟨(R u113 Z2712 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z190,Z4514,Z190,Z190⟩,⟨Z1112,Z5363,Z1112,Z1112⟩,⟨Z1944,(R Z6880 u64 64),Z1944,Z1944⟩,⟨Z2999,Z7456,Z2999,Z2999⟩⟩,⟨⟨Z372,Z4788,Z372,Z372⟩,⟨(R u120 Z1240 120),(R (R Z5539 u87 87) u124 124),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2223 43),(R Z7020 u58 58),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3433,(R Z7611 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4938 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1494,(R Z5753 u102 102),Z1494,Z1494⟩,⟨(R Z2482 u111 111),(R Z7238 u28 28),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3691,(R (R (R Z7768 u28 28) u58 58) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4210,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1020,(R Z5252 u106 106),Z1020,Z1020⟩,⟨Z1755,Z6780,Z1755,Z1755⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7378 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z244,(R Z4560 u102 102),Z244,Z244⟩,⟨Z1134,(R Z5419 u87 87),Z1134,Z1134⟩,⟨Z2021,(R (R Z6926 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7485 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4817 u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1305 u90 90),(R (R Z5569 u87 87) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2245 43),(R (R Z7059 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3501,(R Z7643 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R (R Z4973 u87 87) u106 106),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u26 Z1520 26),(R (R Z5793 u102 102) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2513 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3759,(R Z7790 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,(R Z5277 u102 102),Z1041,Z1041⟩,⟨Z1838,Z6809,Z1838,Z1838⟩,⟨(R u120 Z2871 120),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4652 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1151,(R Z5456 u102 102),Z1151,Z1151⟩,⟨Z2060,Z6956,Z2060,Z2060⟩,⟨(R u127 Z3244 127),Z7534,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4856 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1389,(R Z5672 u102 102),Z1389,Z1389⟩,⟨(R u45 Z2309 45),(R Z7116 u58 58),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3578,Z7667,Z3578,Z3578⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5009 u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1575,Z5982,Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3813,(R (R Z7832 u58 58) u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4400 u87 87) u106 106),Z164,Z164⟩,⟨Z1096,Z5317,Z1096,Z1096⟩,⟨Z1879,(R Z6839 u28 28),Z1879,Z1879⟩,⟨(R u120 Z2887 120),Z7425,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4744,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1167,(R Z5483 u102 102),Z1167,Z1167⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6978,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3337,Z7573,Z3337,Z3337⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4886 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5711 u106 106),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7170 u58 58),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3641,(R (R Z7687 u58 58) u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z931 u90 90),Z5037,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u127 Z1611 127),Z6330,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2617 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z5193,Z941,Z941⟩,⟨Z1627,Z6574,Z1627,Z1627⟩,⟨(R Z2651 u56 56),(R (R (R Z7343 u16 16) u28 28) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z176,Z4476,Z176,Z176⟩,⟨Z1101,(R Z5324 u124 124),Z1101,Z1101⟩,⟨Z1886,Z6851,Z1886,Z1886⟩,⟨(R u113 Z2921 113),(R Z7433 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4769,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1204,(R Z5500 u124 124),Z1204,Z1204⟩,⟨(R Z2176 u58 58),(R (R Z6999 u28 28) u58 58),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z606,Z4922,Z606,Z606⟩,⟨Z1466,(R Z5719 u106 106),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3656,(R Z7733 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R Z5224 u87 87),Z993,Z993⟩,⟨(R Z1676 u80 80),(R (R Z6765 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2720 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4524 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1123,(R Z5370 u124 124),Z1123,Z1123⟩,⟨Z1962,Z6892,Z1962,Z1962⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7464,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z380,(R Z4796 u124 124),Z380,Z380⟩,⟨(R Z1248 u87 87),(R Z5546 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2230 107),(R Z7029 u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3463,Z7619,Z3463,Z3463⟩⟩,⟨⟨(R u109 Z659 109),Z4955,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,(R Z5761 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2490 49),Z7258,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3712,Z7777,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4224 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5260 u102 102),Z1027,Z1027⟩,⟨(R Z1781 u106 106),Z6788,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R (R Z2811 u56 56) u63 63),(R (R Z7384 u16 16) u80 80),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z270,Z4572,Z270,Z270⟩,⟨Z1139,(R Z5424 u87 87),Z1139,Z1139⟩,⟨(R Z2044 u111 111),(R (R (R Z6931 u16 16) u64 64) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u109 Z3150 109),(R Z7502 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4823 u87 87) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),Z5654,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2250 43),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3524,Z7652,Z3524,Z3524⟩⟩,⟨⟨Z724,(R Z4994 u102 102),Z724,Z724⟩,⟨(R u26 Z1530 26),(R (R Z5804 u106 106) u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2519 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3764,(R (R Z7796 u58 58) u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4348 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R (R Z5286 u102 102) u106 106),Z1065,Z1065⟩,⟨Z1857,Z6814,Z1857,Z1857⟩,⟨(R u120 Z2876 120),(R Z7410 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z315,(R (R Z4684 u106 106) u124 124),Z315,Z315⟩,⟨Z1156,(R Z5465 u102 102),Z1156,Z1156⟩,⟨Z2080,Z6962,Z2080,Z2080⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7554,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4863,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1395,(R (R Z5681 u102 102) u106 106),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z7140,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3613,Z7673,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5016,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,(R (R Z6234 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u113 Z2556 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3821,(R Z7846 u58 58),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5198,Z970,Z970⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6686 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u120 Z2667 120),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z182,(R Z4484 u102 102),Z182,Z182⟩,⟨Z1105,(R Z5331 u87 87),Z1105,Z1105⟩,⟨Z1890,Z6864,Z1890,Z1890⟩,⟨(R u113 Z2937 113),(R Z7444 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z357,Z4774,Z357,Z357⟩,⟨Z1212,(R (R Z5526 u87 87) u106 106),Z1212,Z1212⟩,⟨(R u43 Z2212 43),Z7005,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3390,Z7599,Z3390,Z3390⟩⟩,⟨⟨(R Z613 u80 80),Z4927,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1477,(R Z5727 u102 102),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3677,(R (R Z7740 u28 28) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4102,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,(R (R Z5229 u87 87) u106 106),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6770 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2734,(R (R Z7367 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),Z4534,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R Z5382 u102 102),Z1127,Z1127⟩,⟨Z1967,(R (R Z6918 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u107 Z3045 107),Z7474,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z386,Z4803,Z386,Z386⟩,⟨Z1292,(R (R Z5556 u87 87) u124 124),Z1292,Z1292⟩,⟨(R u107 Z2238 107),(R Z7035 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3488,(R Z7626 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z702 78),Z4961,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1513,(R Z5768 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2506 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3718,Z7782,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R Z5265 u124 124),Z1031,Z1031⟩,⟨Z1807,Z6794,Z1807,Z1807⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7388 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4604,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1143,Z5443,Z1143,Z1143⟩,⟨Z2049,Z6940,Z2049,Z2049⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R Z7511 u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z475 26),Z4844,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨(R u107 Z2275 107),Z7078,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3547,Z7656,Z3547,Z3547⟩⟩,⟨⟨(R Z749 u16 16),(R Z4999 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u78 Z1548 78),(R (R Z5823 u102 102) u106 106),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2525 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3793,(R Z7815 u58 58),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z139,(R Z4374 u87 87),Z139,Z139⟩,⟨Z1078,(R Z5295 u124 124),Z1078,Z1078⟩,⟨Z1864,Z6821,Z1864,Z1864⟩,⟨(R u120 Z2880 120),Z7417,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z328,Z4736,Z328,Z328⟩,⟨Z1160,(R Z5470 u124 124),Z1160,Z1160⟩,⟨(R u120 Z2085 120),(R Z6969 u58 58),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7564 u58 58),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4870 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1410,Z5688,Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z7144 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3617,Z7678,Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5023 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1599,Z1599⟩,⟨Z2575,(R (R Z7329 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3858,(R (R Z7851 u58 58) u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z983 u87 87),(R Z5208 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1653,Z6719,Z1653,Z1653⟩,⟨(R u49 Z2688 49),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z187,Z4496,Z187,Z187⟩,⟨Z1109,(R Z5335 u87 87),Z1109,Z1109⟩,⟨(R u109 Z1930 109),Z6874,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),Z7453,(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z365,Z4784,Z365,Z365⟩,⟨(R Z1224 u56 56),(R (R Z5534 u87 87) u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2217 43),(R Z7015 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3399,(R Z7604 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R Z617 u80 80),(R Z4931 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1490,(R Z5738 u106 106),Z1490,Z1490⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7201 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3684,(R (R Z7762 u28 28) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,Z5248,Z1016,Z1016⟩,⟨Z1742,(R (R (R Z6777 u16 16) u58 58) u80 80),Z1742,Z1742⟩,⟨(R Z2757 u56 56),(R (R (R Z7375 u16 16) u58 58) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4554,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5398,Z1131,Z1131⟩,⟨Z2017,(R (R Z6923 u16 16) u80 80),Z2017,Z2017⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z7482 u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4814 u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1301 u90 90),(R (R (R Z5563 u87 87) u102 102) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2242,(R (R Z7055 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3496,(R Z7630 u58 58),Z3496,Z3496⟩⟩,⟨⟨(R u78 Z715 78),(R Z4970 u87 87),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1517,(R (R Z5776 u106 106) u124 124),Z1517,Z1517⟩,⟨(R u113 Z2510 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3735,(R Z7786 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4256,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,(R Z5271 u106 106),Z1037,Z1037⟩,⟨(R u107 Z1828 107),Z6801,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2868 120),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z285,(R (R Z4628 u102 102) u106 106),Z285,Z285⟩,⟨Z1147,(R Z5451 u124 124),Z1147,Z1147⟩,⟨Z2054,(R Z6945 u64 64),Z2054,Z2054⟩,⟨(R u127 Z3239 127),Z7531,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z512,Z4852,Z512,Z512⟩,⟨(R Z1385 u28 28),(R Z5666 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2300 45),Z7103,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3570,Z7663,Z3570,Z3570⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5005,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1572,(R (R Z5840 u106 106) u124 124),Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3800,Z7823,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4389 u87 87) u102 102),Z160,Z160⟩,⟨Z1093,(R Z5313 u87 87),Z1093,Z1093⟩,⟨Z1875,Z6825,Z1875,Z1875⟩,⟨(R u120 Z2884 120),(R Z7421 u58 58),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z335,Z4741,Z335,Z335⟩,⟨Z1164,Z5476,Z1164,Z1164⟩,⟨(R u120 Z2095 120),Z6975,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3321,Z7569,Z3321,Z3321⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4880 u102 102) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1445,Z5708,Z1445,Z1445⟩,⟨(R u109 Z2327 109),(R Z7166 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3632,(R Z7684 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z921,(R (R Z5030 u102 102) u106 106),Z921,Z921⟩,⟨(R u127 Z1605 127),(R (R Z6278 u16 16) u80 80),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2605 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),(R Z5216 u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1664,(R (R Z6732 u16 16) u80 80),Z1664,Z1664⟩,⟨(R u113 Z2713 113),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z191,Z4515,Z191,Z191⟩,⟨Z1113,Z5364,Z1113,Z1113⟩,⟨Z1949,(R Z6882 u64 64),Z1949,Z1949⟩,⟨(R u43 Z3002 43),Z7457,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z375 u16 16),Z4789,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1241,(R Z5542 u87 87),Z1241,Z1241⟩,⟨(R u43 Z2224 43),Z7023,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3434,Z7612,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4942,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1497,Z5754,Z1497,Z1497⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7246 u58 58),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3694,Z7772,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,Z5253,Z1021,Z1021⟩,⟨Z1773,Z6781,Z1773,Z1773⟩,⟨Z2787,(R (R Z7379 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4564,Z247,Z247⟩,⟨Z1135,(R Z5420 u87 87),Z1135,Z1135⟩,⟨Z2022,(R (R Z6927 u16 16) u80 80),Z2022,Z2022⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7486 u58 58),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4818 u87 87) u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1306,(R (R Z5572 u87 87) u106 106),Z1306,Z1306⟩,⟨(R u43 Z2246 43),(R (R Z7061 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3506,(R Z7647 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4974 u87 87),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1521,(R Z5796 u106 106),Z1521,Z1521⟩,⟨(R u113 Z2515 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3760,Z7791,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4304 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5278,Z1042,Z1042⟩,⟨Z1849,Z6810,Z1849,Z1849⟩,⟨(R u120 Z2872 120),Z7399,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨Z1152,(R Z5458 u106 106),Z1152,Z1152⟩,⟨Z2062,(R Z6957 u58 58),Z2062,Z2062⟩,⟨(R u127 Z3246 127),Z7536,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u43 Z530 43),Z4859,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1390,Z5673,Z1390,Z1390⟩,⟨(R u45 Z2310 45),(R Z7128 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3589,Z7668,Z3589,Z3589⟩⟩,⟨⟨(R Z776 u111 111),Z5012,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1577,Z6010,Z1577,Z1577⟩,⟨(R u113 Z2552 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3816,Z7833,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z165,(R Z4404 u87 87),Z165,Z165⟩,⟨Z1097,Z5318,Z1097,Z1097⟩,⟨Z1881,(R Z6843 u28 28),Z1881,Z1881⟩,⟨(R u120 Z2888 120),Z7428,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z348,(R Z4745 u106 106),Z348,Z348⟩,⟨Z1168,(R Z5488 u106 106),Z1168,Z1168⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6980 u58 58),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3351,Z7574,Z3351,Z3351⟩⟩,⟨⟨Z593,(R Z4889 u106 106),Z593,Z593⟩,⟨(R (R Z1462 u90 90) u124 124),Z5712,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z7172 u58 58) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3649,(R Z7688 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z932,(R Z5039 u124 124),Z932,Z932⟩,⟨(R u127 Z1614 127),(R Z6342 u58 58),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2626,(R (R Z7339 u16 16) u80 80),Z2626,Z2626⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z958,(R Z5194 u87 87),Z958,Z958⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6598 u64 64),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2660 120),(R (R Z7344 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z177,Z4477,Z177,Z177⟩,⟨Z1102,(R Z5328 u87 87),Z1102,Z1102⟩,⟨Z1887,Z6852,Z1887,Z1887⟩,⟨(R u113 Z2924 113),(R Z7434 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,(R Z4770 u87 87),Z353,Z353⟩,⟨Z1206,(R Z5521 u87 87),Z1206,Z1206⟩,⟨Z2177,Z7002,Z2177,Z2177⟩,⟨Z3375,(R (R Z7595 u28 28) u58 58),Z3375,Z3375⟩⟩,⟨⟨Z607,(R Z4923 u87 87),Z607,Z607⟩,⟨Z1467,Z5720,Z1467,Z1467⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7182 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3658,(R Z7735 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z995,(R Z5225 u87 87),Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6766 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2725 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4528,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,(R Z5374 u102 102),Z1124,Z1124⟩,⟨Z1964,Z6897,Z1964,Z1964⟩,⟨(R u107 Z3041 107),(R Z7467 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z382,(R Z4799 u87 87),Z382,Z382⟩,⟨Z1254,(R (R Z5548 u87 87) u124 124),Z1254,Z1254⟩,⟨(R u107 Z2232 107),(R Z7030 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3464,(R Z7622 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u109 Z660 109),Z4956,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,(R (R Z5762 u102 102) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2491 49),(R Z7263 u58 58),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4228,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z5261,Z1028,Z1028⟩,⟨(R (R Z1782 u102 102) u106 106),Z6789,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R (R Z2812 u56 56) u63 63),(R (R Z7385 u16 16) u80 80),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4580 u124 124),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1140,(R (R Z5425 u87 87) u106 106),Z1140,Z1140⟩,⟨(R Z2046 u111 111),Z6933,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u109 Z3151 109),Z7503,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z455,Z4838,Z455,Z455⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R Z5655 u102 102),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u43 Z2251 43),Z7069,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3525,Z7653,Z3525,Z3525⟩⟩,⟨⟨(R Z746 u16 16),Z4995,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5808 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2521 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3765,(R Z7806 u58 58),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1068,(R Z5287 u102 102),Z1068,Z1068⟩,⟨Z1858,(R Z6817 u64 64),Z1858,Z1858⟩,⟨(R u120 Z2877 120),Z7411,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z318,(R Z4698 u124 124),Z318,Z318⟩,⟨Z1157,Z5466,Z1157,Z1157⟩,⟨(R u120 Z2081 120),Z6965,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7556 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4865 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,(R Z5682 u102 102),Z1397,Z1397⟩,⟨(R u109 Z2316 109),Z7141,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3614,Z7674,Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5018 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,(R (R Z6242 u16 16) u80 80),Z1586,Z1586⟩,⟨(R u113 Z2557 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3825,(R Z7847 u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z5201,Z971,Z971⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6694 u58 58),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2673 120),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z184,Z4488,Z184,Z184⟩,⟨Z1106,(R (R Z5332 u87 87) u102 102),Z1106,Z1106⟩,⟨(R u45 Z1892 45),Z6865,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2942,(R Z7448 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z359,(R Z4778 u106 106),Z359,Z359⟩,⟨Z1215,(R Z5527 u87 87),Z1215,Z1215⟩,⟨(R u43 Z2213 43),Z7006,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3392,Z7600,Z3392,Z3392⟩⟩,⟨⟨(R Z614 u80 80),Z4928,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1487,(R (R Z5729 u102 102) u124 124),Z1487,Z1487⟩,⟨Z2435,(R Z7192 u28 28),Z2435,Z2435⟩,⟨Z3680,(R (R Z7746 u28 28) u58 58),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,(R Z5230 u87 87),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6773 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 Z2742 62),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z5385,Z1128,Z1128⟩,⟨Z1969,(R (R Z6919 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),Z7475,(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z391,Z4806,Z391,Z391⟩,⟨Z1293,(R (R Z5559 u87 87) u102 102),Z1293,Z1293⟩,⟨(R u107 Z2239 107),(R (R Z7036 u58 58) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3489,Z7627,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z703 78),(R Z4963 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1514,Z5769,Z1514,Z1514⟩,⟨(R u113 Z2507 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3721,Z7783,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4242 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5268,Z1032,Z1032⟩,⟨(R u107 Z1815 107),(R Z6796 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2819 120),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z276,(R Z4612 u124 124),Z276,Z276⟩,⟨Z1144,Z5444,Z1144,Z1144⟩,⟨Z2050,Z6941,Z2050,Z2050⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7522 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4846 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1381 u28 28),(R Z5660 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2277 107),(R Z7081 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3564,Z7657,Z3564,Z3564⟩⟩,⟨⟨Z750,Z5002,Z750,Z750⟩,⟨(R u78 Z1553 78),(R (R (R Z5825 u102 102) u106 106) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2526 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3794,Z7819,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4378 u87 87),Z141,Z141⟩,⟨(R Z1089 u87 87),(R Z5298 u106 106),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1867,Z6822,Z1867,Z1867⟩,⟨(R u120 Z2881 120),Z7418,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z330,(R Z4737 u87 87),Z330,Z330⟩,⟨Z1161,(R Z5473 u102 102),Z1161,Z1161⟩,⟨(R u120 Z2092 120),(R Z6970 u64 64),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u127 Z3300 127),(R Z7565 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4871,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,(R Z5693 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z7150 u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3618,(R Z7680 u58 58),Z3618,Z3618⟩⟩,⟨⟨Z883,Z5024,Z883,Z883⟩,⟨Z1601,(R (R Z6257 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u49 Z2576 49),(R (R (R Z7330 u16 16) u58 58) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3859,(R (R Z7852 u58 58) u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z984 u87 87),Z5210,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1655,Z6722,Z1655,Z1655⟩,⟨(R u49 Z2694 49),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z188,(R Z4504 u124 124),Z188,Z188⟩,⟨Z1110,(R (R Z5337 u87 87) u124 124),Z1110,Z1110⟩,⟨(R u109 Z1931 109),(R Z6876 u58 58),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),Z7454,(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z366,(R Z4785 u87 87),Z366,Z366⟩,⟨(R Z1226 u56 56),(R (R Z5536 u87 87) u106 106),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2218 43),Z7017,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3401,Z7608,Z3401,Z3401⟩⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨Z1492,(R (R Z5740 u106 106) u124 124),Z1492,Z1492⟩,⟨(R (R Z2459 u16 16) u64 64),Z7218,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3686,(R (R Z7764 u28 28) u58 58),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,Z5249,Z1017,Z1017⟩,⟨Z1744,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1744,Z1744⟩,⟨(R u120 Z2764 120),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4556,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1132,(R Z5403 u106 106),Z1132,Z1132⟩,⟨Z2018,(R (R Z6924 u16 16) u80 80),Z2018,Z2018⟩,⟨Z3105,Z7483,Z3105,Z3105⟩⟩,⟨⟨(R Z401 u80 80),(R Z4815 u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1302 u90 90),(R (R Z5566 u87 87) u106 106),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2243 43),(R (R Z7056 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3498,(R (R Z7632 u58 58) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4971 u87 87) u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1518,(R Z5780 u124 124),Z1518,Z1518⟩,⟨(R u113 Z2511 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3756,Z7787,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4258 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1038,Z5272,Z1038,Z1038⟩,⟨Z1833,(R Z6805 u64 64),Z1833,Z1833⟩,⟨(R u120 Z2869 120),(R (R (R Z7395 u16 16) u58 58) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4632 u102 102),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1149,Z5454,Z1149,Z1149⟩,⟨Z2056,Z6950,Z2056,Z2056⟩,⟨(R u127 Z3241 127),Z7532,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4853 u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1387,Z5667,Z1387,Z1387⟩,⟨(R u45 Z2301 45),(R Z7105 u58 58),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3572,(R Z7665 u58 58),Z3572,Z3572⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5006 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1573,(R (R Z5854 u106 106) u124 124),Z1573,Z1573⟩,⟨(R u113 Z2549 113),(R (R (R Z7318 u16 16) u58 58) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3810,(R Z7828 u58 58),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4391 u87 87) u102 102),Z161,Z161⟩,⟨(R Z1094 u87 87),Z5315,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1876,(R Z6827 u58 58),Z1876,Z1876⟩,⟨(R u120 Z2885 120),(R Z7422 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z341,Z4742,Z341,Z341⟩,⟨Z1165,(R Z5481 u102 102),Z1165,Z1165⟩,⟨(R Z2097 u102 102),Z6976,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3322,Z7570,Z3322,Z3322⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4883 u106 106),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1447,(R Z5709 u102 102),Z1447,Z1447⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7168 u58 58),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3633,(R Z7685 u58 58),Z3633,Z3633⟩⟩,⟨⟨Z922,(R Z5031 u102 102),Z922,Z922⟩,⟨(R u127 Z1608 127),(R (R (R Z6286 u16 16) u58 58) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2614 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z5217,Z989,Z989⟩,⟨(R Z1672 u80 80),Z6739,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z192,Z4516,Z192,Z192⟩,⟨Z1114,(R Z5365 u102 102),Z1114,Z1114⟩,⟨Z1955,(R (R Z6883 u58 58) u64 64),Z1955,Z1955⟩,⟨(R u43 Z3007 43),Z7458,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z376,Z4790,Z376,Z376⟩,⟨(R u120 Z1243 120),(R (R Z5543 u87 87) u102 102),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2225 43),(R Z7025 u58 58),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3437,Z7613,Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4944 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1498,(R Z5755 u106 106),Z1498,Z1498⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7247 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3707,Z7773,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4214,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5255 u124 124),Z1023,Z1023⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z6783 u28 28),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R (R Z7381 u16 16) u58 58) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z263,(R Z4566 u106 106),Z263,Z263⟩,⟨Z1136,(R Z5421 u87 87),Z1136,Z1136⟩,⟨Z2026,(R (R Z6928 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7492,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4819 u87 87),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1312 26),(R (R (R Z5574 u87 87) u106 106) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2247 43),(R (R Z7062 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3517,(R Z7648 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4976 u87 87) u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u62 Z1523 62),Z5797,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2516 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3761,(R Z7793 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4314 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,(R Z5279 u106 106),Z1044,Z1044⟩,⟨Z1850,Z6811,Z1850,Z1850⟩,⟨(R u120 Z2873 120),(R Z7401 u28 28),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z308,(R Z4664 u124 124),Z308,Z308⟩,⟨Z1153,Z5459,Z1153,Z1153⟩,⟨Z2064,(R Z6958 u64 64),Z2064,Z2064⟩,⟨(R u127 Z3255 127),(R Z7538 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4860 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1391,(R Z5674 u106 106),Z1391,Z1391⟩,⟨(R u45 Z2311 45),Z7137,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3591,Z7669,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5013 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R Z6026 u64 64),Z1578,Z1578⟩,⟨(R u113 Z2553 113),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3817,(R Z7835 u58 58),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4412 u87 87) u124 124),Z172,Z172⟩,⟨Z1098,(R Z5319 u102 102),Z1098,Z1098⟩,⟨Z1883,(R (R Z6847 u28 28) u64 64),Z1883,Z1883⟩,⟨(R u120 Z2889 120),Z7429,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4746,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1201,Z5489,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6981 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3352,(R Z7576 u58 58),Z3352,Z3352⟩⟩,⟨⟨Z594,(R (R Z4891 u106 106) u124 124),Z594,Z594⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5714 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3652,(R (R Z7695 u28 28) u58 58),Z3652,Z3652⟩⟩,⟨⟨(R Z933 u90 90),(R Z5042 u106 106),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u127 Z1617 127),(R Z6346 u64 64),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2628,(R (R Z7340 u16 16) u80 80),Z2628,Z2628⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z5196,Z959,Z959⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6622 u58 58),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u120 Z2661 120),(R (R Z7345 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z178,Z4479,Z178,Z178⟩,⟨Z1103,(R Z5329 u87 87),Z1103,Z1103⟩,⟨Z1888,Z6853,Z1888,Z1888⟩,⟨(R u113 Z2928 113),(R Z7442 u58 58),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,Z4772,Z354,Z354⟩,⟨Z1207,(R Z5522 u87 87),Z1207,Z1207⟩,⟨(R Z2178 u58 58),Z7003,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩,⟨⟨Z611,Z4925,Z611,Z611⟩,⟨Z1468,(R Z5722 u124 124),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7184 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3672,(R Z7736 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z4096,Z35,Z35⟩,⟨Z996,(R Z5226 u87 87),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6767 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2726 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4530 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R Z5376 u106 106),Z1125,Z1125⟩,⟨Z1965,(R Z6900 u64 64),Z1965,Z1965⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7468,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z383,Z4801,Z383,Z383⟩,⟨(R u26 Z1255 26),(R (R Z5551 u87 87) u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2233 107),(R Z7032 u58 58),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3465,Z7623,Z3465,Z3465⟩⟩,⟨⟨(R u109 Z663 109),(R Z4958 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,(R Z5763 u102 102),Z1507,Z1507⟩,⟨(R u49 Z2495 49),(R Z7264 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3715,(R Z7780 u58 58),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4232 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R Z5262 u106 106),Z1029,Z1029⟩,⟨Z1784,(R Z6792 u64 64),Z1784,Z1784⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4592 u102 102),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1141,(R Z5426 u87 87),Z1141,Z1141⟩,⟨(R Z2047 u111 111),Z6934,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),Z7507,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨Z459,Z4839,Z459,Z459⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),Z5656,(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u43 Z2252 43),Z7073,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3545,Z7654,Z3545,Z3545⟩⟩,⟨⟨(R Z747 u16 16),(R Z4996 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 Z1534 62),(R (R Z5817 u102 102) u106 106),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨Z2522,(R (R Z7308 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3767,(R Z7813 u58 58),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4352,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z5289 u102 102) u124 124),Z1076,Z1076⟩,⟨Z1859,(R Z6819 u28 28),Z1859,Z1859⟩,⟨(R u120 Z2878 120),Z7414,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z320,(R Z4700 u124 124),Z320,Z320⟩,⟨Z1158,(R Z5467 u106 106),Z1158,Z1158⟩,⟨Z2082,Z6966,Z2082,Z2082⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7559 u58 58),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4868 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,(R (R Z5684 u102 102) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z7142,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3615,(R Z7676 u58 58),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5021 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R (R Z6246 u16 16) u80 80),Z1589,Z1589⟩,⟨(R u113 Z2558 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3830,(R (R Z7848 u58 58) u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z5202 u106 106),Z972,Z972⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z6698 u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R Z2678 u124 124),(R (R (R Z7353 u16 16) u28 28) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z185,(R Z4492 u106 106),Z185,Z185⟩,⟨Z1107,(R Z5333 u87 87),Z1107,Z1107⟩,⟨(R u45 Z1898 45),Z6870,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7451 u28 28) u58 58),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z360,Z4779,Z360,Z360⟩,⟨Z1218,(R Z5532 u87 87),Z1218,Z1218⟩,⟨(R u43 Z2214 43),(R Z7008 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3393,Z7601,Z3393,Z3393⟩⟩,⟨⟨Z615,(R Z4929 u102 102),Z615,Z615⟩,⟨Z1488,(R Z5732 u106 106),Z1488,Z1488⟩,⟨(R Z2456 u64 64),Z7193,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3682,(R Z7756 u28 28),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z5232 u87 87) u124 124),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6774 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u62 Z2751 62),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4542 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R Z5390 u102 102),Z1129,Z1129⟩,⟨Z1996,(R (R Z6920 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z7479,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z392,Z4808,Z392,Z392⟩,⟨Z1296,(R (R (R Z5560 u87 87) u102 102) u106 106),Z1296,Z1296⟩,⟨(R u107 Z2240 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3491,(R Z7628 u58 58),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z705 78),(R Z4968 u87 87),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1515,(R Z5771 u124 124),Z1515,Z1515⟩,⟨(R u113 Z2508 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3722,Z7784,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4244 u124 124),Z88,Z88⟩,⟨Z1035,(R Z5269 u102 102),Z1035,Z1035⟩,⟨(R u107 Z1819 107),Z6797,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u127 (R u120 Z2821 120) 127),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4624 u102 102),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1145,(R Z5448 u106 106),Z1145,Z1145⟩,⟨Z2051,Z6942,Z2051,Z2051⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z7526 u28 28),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4849,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1382 u28 28),Z5663,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7086,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3566,(R Z7658 u58 58),Z3566,Z3566⟩⟩,⟨⟨Z764,Z5003,Z764,Z764⟩,⟨(R u78 Z1559 78),(R (R Z5829 u102 102) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2528 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3795,(R Z7821 u58 58),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z158,(R Z4384 u87 87),Z158,Z158⟩,⟨(R Z1090 u87 87),(R (R Z5300 u106 106) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1870,Z6823,Z1870,Z1870⟩,⟨(R u120 Z2882 120),Z7419,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z331,Z4739,Z331,Z331⟩,⟨Z1162,Z5474,Z1162,Z1162⟩,⟨Z2093,(R Z6972 u28 28),Z2093,Z2093⟩,⟨(R u120 Z3310 120),(R (R Z7566 u58 58) u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4873 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R (R Z5695 u106 106) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z7152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3619,(R Z7681 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u26 Z894 26),(R Z5026 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u127 Z1602 127),(R (R Z6258 u16 16) u80 80),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2579 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z985 u87 87),Z5211,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1658,Z6727,Z1658,Z1658⟩,⟨(R u113 Z2708 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z189,Z4513,Z189,Z189⟩,⟨Z1111,(R Z5355 u102 102),Z1111,Z1111⟩,⟨(R Z1939 u102 102),(R Z6877 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),Z7455,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z369,Z4787,Z369,Z369⟩,⟨Z1239,(R Z5537 u87 87),Z1239,Z1239⟩,⟨(R u43 Z2222 43),Z7018,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3432,(R Z7610 u58 58),Z3432,Z3432⟩⟩,⟨⟨(R u45 Z634 45),Z4937,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,(R Z5744 u124 124),Z1493,Z1493⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7236 u58 58),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3688,(R (R Z7766 u28 28) u58 58),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R Z5250 u102 102),Z1018,Z1018⟩,⟨Z1754,Z6779,Z1754,Z1754⟩,⟨(R u120 Z2773 120),(R (R Z7377 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4558 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,(R Z5409 u124 124),Z1133,Z1133⟩,⟨Z2020,(R (R Z6925 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7484 u58 58),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z402,(R Z4816 u87 87),Z402,Z402⟩,⟨(R Z1304 u90 90),(R Z5567 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2244 43),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3500,(R Z7641 u58 58),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z717 78),(R Z4972 u87 87),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1519,(R (R Z5790 u102 102) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2512 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3758,Z7788,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4276,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1040,(R Z5274 u124 124),Z1040,Z1040⟩,⟨Z1837,Z6806,Z1837,Z1837⟩,⟨(R u120 Z2870 120),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4640 u102 102) u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1150,Z5455,Z1150,Z1150⟩,⟨Z2058,Z6954,Z2058,Z2058⟩,⟨(R u127 Z3242 127),Z7533,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4854,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1388,(R Z5669 u124 124),Z1388,Z1388⟩,⟨(R u45 Z2305 45),Z7109,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3574,(R Z7666 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5007,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1574,Z5970,Z1574,Z1574⟩,⟨(R u113 Z2550 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3811,(R Z7831 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4392 u87 87) u102 102),Z162,Z162⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨Z1878,(R Z6828 u64 64),Z1878,Z1878⟩,⟨(R u120 Z2886 120),(R Z7424 u28 28),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z344,(R Z4743 u102 102),Z344,Z344⟩,⟨Z1166,(R (R Z5482 u102 102) u106 106),Z1166,Z1166⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6977,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3328,Z7572,Z3328,Z3328⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4884,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1456,Z5710,Z1456,Z1456⟩,⟨Z2329,(R Z7169 u64 64),Z2329,Z2329⟩,⟨Z3635,(R Z7686 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5033 u102 102) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1610,Z6302,Z1610,Z1610⟩,⟨(R u113 Z2616 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R Z5219 u124 124),Z990,Z990⟩,⟨(R Z1674 u80 80),Z6755,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z193,Z4518,Z193,Z193⟩,⟨Z1115,(R Z5367 u106 106),Z1115,Z1115⟩,⟨Z1956,(R (R Z6885 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u43 Z3009 43),(R Z7459 u58 58),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4791 u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 Z1246 120),(R Z5544 u87 87),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u107 Z2228 107),Z7027,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3460,(R Z7617 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4952 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1500,Z5756,Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7248 u28 28),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3708,(R Z7774 u58 58),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,Z5258,Z1024,Z1024⟩,⟨(R (R Z1779 u102 102) u106 106),Z6784,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4568 u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1137,(R Z5422 u87 87),Z1137,Z1137⟩,⟨Z2038,(R (R Z6929 u16 16) u80 80),Z2038,Z2038⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7497,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z429,(R (R Z4820 u87 87) u106 106),Z429,Z429⟩,⟨(R u26 Z1313 26),(R (R Z5578 u87 87) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2248 43),(R (R Z7065 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3519,(R (R Z7650 u28 28) u58 58),Z3519,Z3519⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4992,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5799 u124 124),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2517 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3762,(R Z7794 u58 58),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4316 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1045,Z5280,Z1045,Z1045⟩,⟨Z1853,Z6812,Z1853,Z1853⟩,⟨(R u120 Z2874 120),Z7402,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z309,(R Z4676 u106 106),Z309,Z309⟩,⟨Z1154,(R Z5461 u124 124),Z1154,Z1154⟩,⟨Z2067,Z6959,Z2067,Z2067⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7547,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R u107 Z542 107),Z4861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1393,Z5675,Z1393,Z1393⟩,⟨(R u45 Z2312 45),Z7138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3593,(R Z7671 u58 58),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,Z6146,Z1580,Z1580⟩,⟨(R u113 Z2554 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3818,(R Z7841 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z173,Z4470,Z173,Z173⟩,⟨Z1099,(R Z5321 u106 106),Z1099,Z1099⟩,⟨Z1884,Z6849,Z1884,Z1884⟩,⟨(R u120 Z2891 120),Z7430,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4748 u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1202,(R Z5494 u106 106),Z1202,Z1202⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6992 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3357,(R Z7577 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4895 u124 124),Z599,Z599⟩,⟨(R Z1464 u124 124),(R Z5717 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z7174 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3653,(R Z7703 u58 58),Z3653,Z3653⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5044 u106 106) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1619 u87 87),Z6474,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2648,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2648,Z2648⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27061 ok27061)
