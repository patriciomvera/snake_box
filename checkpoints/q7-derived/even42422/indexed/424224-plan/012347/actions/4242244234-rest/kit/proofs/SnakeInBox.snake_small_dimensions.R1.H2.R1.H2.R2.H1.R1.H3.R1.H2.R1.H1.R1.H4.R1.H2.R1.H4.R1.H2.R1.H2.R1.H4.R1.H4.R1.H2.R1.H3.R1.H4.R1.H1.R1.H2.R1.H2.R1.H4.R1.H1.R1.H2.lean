import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28730 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13426111840296) (lf 3589) (lf 3589)) (node (lf 23802500775) (lf 7894102402167838) (lf 23802500775) (lf 23802500775)) (node (lf 31329718981) (lf 15420037840968) (lf 31329718981) (lf 31329718981)) (node (lf 67478193) (lf 6697697377021990) (lf 67478193) (lf 67478193))) (node (node (lf 107185) (lf 17480967322678) (lf 107185) (lf 107185)) (node (lf 8470687283) (lf 7895065817026600) (lf 8470687283) (lf 8470687283)) (node (lf 7755433910044820) (lf 34421718636) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8989227831901374) (lf 16241447172144) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 15281266963606) (lf 10878089968664) (lf 15281266963606) (lf 15281266963606)) (node (lf 5660817894048289818) (lf 30096277548) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 108187) (lf 34423771144) (lf 108187) (lf 108187)) (node (lf 213313) (lf 34414305340) (lf 213313) (lf 213313))) (node (node (lf 24874667685) (lf 13764316401688) (lf 24874667685) (lf 24874667685)) (node (lf 34275679903) (lf 7473267544726582) (lf 34275679903) (lf 34275679903)) (node (lf 29151847) (lf 8174478674646052) (lf 29151847) (lf 29151847)) (lf 213919))) (node (node (node (lf 10231303) (lf 26222821420) (lf 10231303) (lf 10231303)) (node (lf 8386960926004366) (lf 14589757528094) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 14649955909) (lf 17483234340948) (lf 14649955909) (lf 14649955909)) (node (lf 32946899156) (lf 6486041923969066) (lf 32946899156) (lf 32946899156))) (node (node (lf 77335) (lf 13770118172736) (lf 77335) (lf 77335)) (node (lf 33200369319) (lf 13217510218796) (lf 33200369319) (lf 33200369319)) (node (lf 114393) (lf 7329637663262728) (lf 114393) (lf 114393)) (node (lf 213273) (lf 8319478382252080) (lf 213273) (lf 213273))) (node (node (lf 87715) (lf 11565293129752) (lf 87715) (lf 87715)) (node (lf 31291) (lf 7894104549651502) (lf 31291) (lf 31291)) (node (lf 48719) (lf 13488094214158) (lf 48719) (lf 48719)) (node (lf 210255) (lf 16799546006590) (lf 210255) (lf 210255))) (node (node (lf 31321313929) (lf 14588961663000) (lf 31321313929) (lf 31321313929)) (node (lf 17068593) (lf 7472855764734010) (lf 17068593) (lf 17068593)) (node (lf 61196969) (lf 12254094320676) (lf 61196969) (lf 61196969)) (lf 26212325400))) (node (node (node (lf 40178311) (lf 13424771230766) (lf 40178311) (lf 40178311)) (node (lf 50684591) (lf 12804386478120) (lf 50684591) (lf 50684591)) (node (lf 8389164252630158) (lf 34418280484) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25854794575928) (lf 16240641865770) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 6564361) (lf 14595423774792) (lf 6564361) (lf 6564361)) (node (lf 7664849433) (lf 17479207775276) (lf 7664849433) (lf 7664849433)) (node (lf 23374409) (lf 6486037360566280) (lf 23374409) (lf 23374409)) (node (lf 197927) (lf 8316592432643122) (lf 197927) (lf 197927))) (node (node (lf 5299825684776764422) (lf 6415533324393496) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062723103) (lf 7895478939196462) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 11289874155540) (lf 118501) (lf 118501)) (lf 210267)) (node (node (lf 16105367754402) (lf 8948396622106654) (lf 16105367754402) (lf 16105367754402)) (node (lf 100933) (lf 7261750335934528) (lf 100933) (lf 100933)) (node (lf 121453) (lf 32792148004) (lf 121453) (lf 121453)) (lf 20432569880))) (node (node (node (lf 9505146765057546) (lf 17478143769646) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 8527424342803602) (lf 7471616398224424) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 107209) (lf 14318369022008) (lf 107209) (lf 107209)) (node (lf 51034765372) (lf 17623906048042) (lf 51034765372) (lf 51034765372))) (node (node (lf 81563) (lf 15420862808142) (lf 81563) (lf 81563)) (node (lf 25952604825) (lf 14183076237356) (lf 25952604825) (lf 25952604825)) (node (lf 48733) (lf 32784807944) (lf 48733) (lf 48733)) (node (lf 219445) (lf 16798739124280) (lf 219445) (lf 219445))) (node (node (lf 7663276583) (lf 8949357889481752) (lf 7663276583) (lf 7663276583)) (node (lf 34276212411) (lf 7050093003833398) (lf 34276212411) (lf 34276212411)) (node (lf 28627557) (lf 16793092520980) (lf 28627557) (lf 28627557)) (lf 207213)) (node (node (lf 6589011471) (lf 7893277768440862) (lf 6589011471) (lf 6589011471)) (node (lf 102985) (lf 8951424842508352) (lf 102985) (lf 102985)) (node (lf 62773993) (lf 34423785508) (lf 62773993) (lf 62773993)) (lf 13770109259806)))) (node (node (node (node (lf 75399) (lf 14182428744744) (lf 75399) (lf 75399)) (node (lf 25681548967) (lf 13215365890078) (lf 25681548967) (lf 25681548967)) (node (lf 7614145052117128) (lf 17482429013068) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17624191836336) (lf 13491315439654) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 47000211) (lf 25007265850) (lf 47000211) (lf 47000211)) (node (lf 5586648824694721558) (lf 15415736571944) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 48729) (lf 5991119685426184) (lf 48729) (lf 48729)) (node (lf 67486401) (lf 8316592164207664) (lf 67486401) (lf 67486401))) (node (node (lf 17055257) (lf 6766277536267288) (lf 17055257) (lf 17055257)) (node (lf 25145726619) (lf 6767929756511278) (lf 25145726619) (lf 25145726619)) (node (lf 8811378329097370) (lf 11289068849166) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 222127) (lf 16386939738172) (lf 222127) (lf 222127))) (node (node (lf 31319216807) (lf 13764327936024) (lf 31319216807) (lf 31319216807)) (node (lf 8950050334530718) (lf 8951423500331062) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 61198023) (lf 6274934884556836) (lf 61198023) (lf 61198023)) (lf 221565))) (node (node (node (lf 39657095) (lf 51157036) (lf 39657095) (lf 39657095)) (node (lf 8737021485) (lf 7473264323501086) (lf 8737021485) (lf 8737021485)) (node (lf 11688645606021706) (lf 15346766466084) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 31780407) (lf 8174891796815914) (lf 31780407) (lf 31780407))) (node (node (lf 40185491) (lf 14594341644352) (lf 40185491) (lf 40185491)) (node (lf 8668436978558102) (lf 14591904996396) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 108231) (lf 6203875186985992) (lf 108231) (lf 108231)) (node (lf 210207) (lf 34423791664) (lf 210207) (lf 210207))) (node (node (lf 5263725831013024772) (lf 8948395816800280) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17070637) (lf 7261198164197422) (lf 17070637) (lf 17070637)) (node (lf 114383) (lf 34396993550) (lf 114383) (lf 114383)) (node (lf 203089) (lf 8319481066606660) (lf 203089) (lf 203089))) (node (node (lf 8175442375036040) (lf 17475181277208) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34544647857) (lf 14181197191226) (lf 34544647857) (lf 34544647857)) (node (lf 28628555) (lf 17616119817252) (lf 28628555) (lf 28628555)) (lf 13424765463576))) (node (node (node (lf 27022135943) (lf 13426113413166) (lf 27022135943) (lf 27022135943)) (node (lf 90793) (lf 14178781255720) (lf 90793) (lf 90793)) (node (lf 13040393805) (lf 15348110221354) (lf 13040393805) (lf 13040393805)) (node (lf 128635) (lf 8316591358901290) (lf 128635) (lf 128635))) (node (node (lf 24870464137) (lf 26894725192) (lf 24870464137) (lf 24870464137)) (node (lf 17068569) (lf 14593515615276) (lf 17068569) (lf 17068569)) (node (lf 31769177) (lf 8174887233413128) (lf 31769177) (lf 31769177)) (node (lf 199979) (lf 13493731358776) (lf 199979) (lf 199979))) (node (node (lf 24607805063) (lf 11977609993240) (lf 24607805063) (lf 24607805063)) (node (lf 8471207455) (lf 8951422426589230) (lf 8471207455) (lf 8471207455)) (node (lf 117411) (lf 11702191019028) (lf 117411) (lf 117411)) (lf 211297)) (node (node (lf 8199099941) (lf 13215362734110) (lf 8199099941) (lf 8199099941)) (node (lf 28506688194) (lf 8950600208781376) (lf 28506688194) (lf 28506688194)) (node (lf 122479) (lf 7331840444631076) (lf 122479) (lf 122479)) (lf 17476664491032))) (node (node (node (lf 54337159) (lf 13218609922102) (lf 54337159) (lf 54337159)) (node (lf 16016933) (lf 6768203829113896) (lf 16016933) (lf 16016933)) (node (lf 108227) (lf 34418290744) (lf 108227) (lf 108227)) (node (lf 130687) (lf 6697286402335792) (lf 130687) (lf 130687))) (node (node (lf 49102491) (lf 15421668114516) (lf 49102491) (lf 49102491)) (node (lf 24878076056) (lf 17481623703596) (lf 24878076056) (lf 24878076056)) (node (lf 42571) (lf 8175849306094600) (lf 42571) (lf 42571)) (node (lf 214327) (lf 32798964796) (lf 214327) (lf 214327))) (node (node (lf 14107824679) (lf 7260782894543896) (lf 14107824679) (lf 14107824679)) (node (lf 25954180767) (lf 13218598649910) (lf 25954180767) (lf 25954180767)) (node (lf 28625445) (lf 6203878945082404) (lf 28625445) (lf 28625445)) (lf 218023)) (node (node (lf 14911036967) (lf 7049402587835422) (lf 14911036967) (lf 14911036967)) (node (lf 14114132551) (lf 14183076239432) (lf 14114132551) (lf 14114132551)) (node (lf 62771921) (lf 6696735304340518) (lf 62771921) (lf 62771921)) (lf 14594742986782)))) (node (node (node (node (lf 99987) (lf 17480963652648) (lf 99987) (lf 99987)) (node (lf 32128196267) (lf 13215377424414) (lf 32128196267) (lf 32128196267)) (node (lf 8177645701662856) (lf 30096277580) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65923827) (lf 32792672294) (lf 65923827) (lf 65923827))) (node (node (lf 22293011) (lf 14593536337978) (lf 22293011) (lf 22293011)) (node (lf 25684176563) (lf 7895890450753576) (lf 25684176563) (lf 25684176563)) (node (lf 42567) (lf 7328125834763272) (lf 42567) (lf 42567)) (node (lf 222127) (lf 8176266991667248) (lf 222127) (lf 222127))) (node (node (lf 38679886872) (lf 7469964983286808) (lf 38679886872) (lf 38679886872)) (node (lf 17205419664538) (lf 7471617203530798) (lf 17205419664538) (lf 17205419664538)) (node (lf 49757) (lf 16789869710350) (lf 49757) (lf 49757)) (node (lf 209221) (lf 34422185020) (lf 209221) (lf 209221))) (node (node (lf 24876765861) (lf 15413589088280) (lf 24876765861) (lf 24876765861)) (node (lf 8740698681) (lf 7050093540704314) (lf 8740698681) (lf 8740698681)) (node (lf 64868007) (lf 6908253586874404) (lf 64868007) (lf 64868007)) (lf 215423))) (node (node (node (lf 52252295) (lf 28505319468) (lf 52252295) (lf 52252295)) (node (lf 20897309677608) (lf 7895889108576286) (lf 20897309677608) (lf 20897309677608)) (node (lf 6020121941324106766) (lf 15348108648484) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66973427) (lf 6697285597029418) (lf 66973427) (lf 66973427))) (node (node (lf 41758355) (lf 25812594752) (lf 41758355) (lf 41758355)) (node (lf 94777) (lf 12806265531436) (lf 94777) (lf 94777)) (node (lf 126687) (lf 8174200038640648) (lf 126687) (lf 126687)) (node (lf 203041) (lf 8386548860481586) (lf 203041) (lf 203041))) (node (node (lf 30645766818) (lf 13214557427736) (lf 30645766818) (lf 30645766818)) (node (lf 8740697647) (lf 8950048037044270) (lf 8740697647) (lf 8740697647)) (node (lf 12391577405141072) (lf 8177087061991438) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 214357) (lf 8390126299830352) (lf 214357) (lf 214357))) (node (node (lf 5372024291182269986) (lf 6555859302240286) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34410429624) (lf 7473268081597498) (lf 34410429624) (lf 34410429624)) (node (lf 65919723) (lf 8386546981433380) (lf 65919723) (lf 65919723)) (lf 13426107645976))) (node (node (node (lf 27022144137) (lf 14179608861742) (lf 27022144137) (lf 27022144137)) (node (lf 25146779283) (lf 17477328721960) (lf 25146779283) (lf 25146779283)) (node (lf 23102650358856) (lf 15349185540144) (lf 23102650358856) (lf 23102650358856)) (node (lf 66975475) (lf 8176266186360874) (lf 66975475) (lf 66975475))) (node (node (lf 12664958429320) (lf 28505319500) (lf 12664958429320) (lf 12664958429320)) (node (lf 31748633) (lf 13769684058156) (lf 31748633) (lf 31748633)) (node (lf 31765017) (lf 7331012052807688) (lf 31765017) (lf 31765017)) (node (lf 198961) (lf 32797390904) (lf 198961) (lf 198961))) (node (node (lf 8104385361822854) (lf 6556820569615384) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062194735) (lf 6768205708162102) (lf 17062194735) (lf 17062194735)) (node (lf 118435) (lf 12251946837012) (lf 118435) (lf 118435)) (lf 218465)) (node (node (lf 14642600485) (lf 14589757511710) (lf 14642600485) (lf 14642600485)) (node (lf 101959) (lf 25801300032) (lf 101959) (lf 101959)) (node (lf 62772943) (lf 8317827504185380) (lf 62772943) (lf 62772943)) (lf 13423693290526))) (node (node (node (lf 14179607584390) (lf 26220206134) (lf 14179607584390) (lf 14179607584390)) (node (lf 16019989) (lf 12804402738216) (lf 16019989) (lf 16019989)) (node (lf 11969020535546948) (lf 67151420) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 13449173378055230) (lf 8175442357940272) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 57750676) (lf 17483252431956) (lf 57750676) (lf 57750676)) (node (lf 8471737907) (lf 34124372012) (lf 8471737907) (lf 8471737907)) (node (lf 6237280849675981850) (lf 16793894684680) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 215355) (lf 16244131530812) (lf 215355) (lf 215355))) (node (node (lf 14105727525) (lf 8949632767390744) (lf 14105727525) (lf 14105727525)) (node (lf 25684700831) (lf 7472855227863094) (lf 25684700831) (lf 25684700831)) (node (lf 61196997) (lf 8174203796737060) (lf 61196997) (lf 61196997)) (lf 214393)) (node (node (lf 8468059687) (lf 7893827524258846) (lf 8468059687) (lf 8468059687)) (node (lf 14112033289) (lf 17481623705672) (lf 14112033289) (lf 14112033289)) (node (lf 67492585) (lf 12116923801638) (lf 67492585) (lf 67492585)) (lf 26213937182)))) (node (node (node (node (lf 9710085) (lf 26220194860) (lf 9710085) (lf 9710085)) (node (lf 32123997839) (lf 7472852006637598) (lf 32123997839) (lf 32123997839)) (node (lf 61710027) (lf 15420843147342) (lf 61710027) (lf 61710027)) (node (lf 32946899156) (lf 17623904999462) (lf 32946899156) (lf 32946899156))) (node (node (lf 28628560531) (lf 26221277242) (lf 28628560531) (lf 28628560531)) (node (lf 25684176551) (lf 8952246255009832) (lf 25684176551) (lf 25684176551)) (node (lf 36375) (lf 5992631513925640) (lf 36375) (lf 36375)) (node (lf 208137) (lf 8177091625394224) (lf 208137) (lf 208137))) (node (node (lf 20003) (lf 11565284741144) (lf 20003) (lf 20003)) (node (lf 17070651) (lf 6768204634420270) (lf 17070651) (lf 17070651)) (node (lf 59095765) (lf 8315213211259918) (lf 59095765) (lf 59095765)) (node (lf 212301) (lf 8177093504442430) (lf 212301) (lf 212301))) (node (node (lf 31321313957) (lf 7895475986406424) (lf 31321313957) (lf 31321313957)) (node (lf 17071673) (lf 13219135520826) (lf 17071673) (lf 17071673)) (node (lf 12674634408839208) (lf 8385997225615396) (lf 12674634408839208) (lf 12674634408839208)) (lf 11222520970264))) (node (node (node (lf 9291426234108932) (lf 51179564) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 25950510761) (lf 8952244912832542) (lf 25950510761) (lf 25950510761)) (node (lf 32132404879) (lf 15972892200996) (lf 32132404879) (lf 32132404879)) (node (lf 64868023) (lf 13079533877290) (lf 64868023) (lf 64868023))) (node (node (lf 48049799) (lf 26894702664) (lf 48049799) (lf 48049799)) (node (lf 31748663) (lf 14180660309036) (lf 31748663) (lf 31748663)) (node (lf 126615) (lf 7330049980126216) (lf 126615) (lf 126615)) (node (lf 199973) (lf 16241715607602) (lf 199973) (lf 199973))) (node (node (lf 5298136284355380230) (lf 14588952205336) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740695583) (lf 13767280726062) (lf 8740695583) (lf 8740695583)) (node (lf 17622443339984) (lf 5992633124538388) (lf 17622443339984) (lf 17622443339984)) (node (lf 210263) (lf 34423823470) (lf 210263) (lf 210263))) (node (node (lf 25010198178) (lf 7259546749259806) (lf 25010198178) (lf 25010198178)) (node (lf 35395) (lf 15418158792762) (lf 35395) (lf 35395)) (node (lf 62772939) (lf 14315683870756) (lf 62772939) (lf 62772939)) (lf 26212341784))) (node (node (node (lf 73231) (lf 15416559452206) (lf 73231) (lf 73231)) (node (lf 12806297306258) (lf 7893279110618152) (lf 12806297306258) (lf 12806297306258)) (node (lf 59089615) (lf 16246162642992) (lf 59089615) (lf 59089615)) (node (lf 65918651) (lf 17620147937322) (lf 65918651) (lf 65918651))) (node (node (lf 14868143221896) (lf 34134096972) (lf 14868143221896) (lf 14868143221896)) (node (lf 16255308313) (lf 15418957791276) (lf 16255308313) (lf 16255308313)) (node (lf 59093705) (lf 14311925774344) (lf 59093705) (lf 59093705)) (node (lf 207153) (lf 16793907267640) (lf 207153) (lf 207153))) (node (node (lf 6587436581) (lf 7260508016634904) (lf 6587436581) (lf 6587436581)) (node (lf 5733016363415923742) (lf 7471893155181622) (lf 5733016363415923742) (lf 5733016363415923742)) (node (lf 124611) (lf 16792287211540) (lf 124611) (lf 124611)) (lf 199017)) (node (node (lf 10562741395806756) (lf 6415534129699870) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 52792967) (lf 14182013508672) (lf 52792967) (lf 52792967)) (node (lf 66969263) (lf 17623367602212) (lf 66969263) (lf 66969263)) (lf 13425303909406))) (node (node (node (lf 46472841) (lf 15417633194038) (lf 46472841) (lf 46472841)) (node (lf 21173666604052) (lf 7894516061208616) (lf 21173666604052) (lf 21173666604052)) (node (lf 29181184661) (lf 32804535358) (lf 29181184661) (lf 29181184661)) (node (lf 9024756340350174) (lf 13080339183664) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 16530959) (lf 17484863044704) (lf 16530959) (lf 16530959)) (node (lf 16524801587) (lf 17482429013036) (lf 16524801587) (lf 16524801587)) (node (lf 128733) (lf 16795505303560) (lf 128733) (lf 128733)) (node (lf 201023) (lf 15970863194172) (lf 201023) (lf 201023))) (node (node (lf 7663276553) (lf 7472301445513240) (lf 7663276553) (lf 7663276553)) (node (lf 34275686047) (lf 14592978753590) (lf 34275686047) (lf 34275686047)) (node (lf 62245541) (lf 6485628801799204) (lf 62245541) (lf 62245541)) (lf 199555)) (node (node (lf 14910510607) (lf 7049677465744414) (lf 14910510607) (lf 14910510607)) (node (lf 5912387943877872648) (lf 8951013599386696) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 67492529) (lf 12254362756134) (lf 67492529) (lf 67492529)) (lf 26216519720))))) (node (node (node (node (node (lf 5637) (lf 13770111881256) (lf 5637) (lf 5637)) (node (lf 25682075307) (lf 12803060560926) (lf 25682075307) (lf 25682075307)) (node (lf 31325522569) (lf 8952250549977160) (lf 31325522569) (lf 31325522569)) (node (lf 17624191848656) (lf 7331016079339558) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 27963497608) (lf 13219146793018) (lf 27963497608) (lf 27963497608)) (node (lf 8470687271) (lf 13766475419688) (lf 8470687271) (lf 8470687271)) (node (lf 8600134121530516) (lf 67234003) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 67501793) (lf 16378886649904) (lf 67501793) (lf 67501793))) (node (node (lf 15281266963598) (lf 6132958833949720) (lf 15281266963598) (lf 15281266963598)) (node (lf 25684698795) (lf 17484844941356) (lf 25684698795) (lf 25684698795)) (node (lf 128715) (lf 5992632319232014) (lf 128715) (lf 128715)) (node (lf 215361) (lf 16248963387452) (lf 215361) (lf 215361))) (node (node (lf 22726658697) (lf 7261744967225368) (lf 22726658697) (lf 22726658697)) (node (lf 6768549873409182) (lf 7895480012938294) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 27577895) (lf 8385584908751908) (lf 27577895) (lf 27577895)) (lf 215421))) (node (node (node (lf 37556871) (lf 26886311980) (lf 37556871) (lf 37556871)) (node (lf 8386960926002318) (lf 15414394394654) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 14651005509) (lf 17484844953696) (lf 14651005509) (lf 14651005509)) (node (lf 64342228) (lf 12117460672554) (lf 64342228) (lf 64342228))) (node (node (lf 8139287) (lf 25812572224) (lf 8139287) (lf 8139287)) (node (lf 25683650215) (lf 13767268129836) (lf 25683650215) (lf 25683650215)) (node (lf 111303) (lf 8174062599686152) (lf 111303) (lf 111303)) (node (lf 214297) (lf 16799273900080) (lf 214297) (lf 214297))) (node (node (lf 91811) (lf 7470652178059288) (lf 91811) (lf 91811)) (node (lf 16021037) (lf 12805208044590) (lf 16021037) (lf 16021037)) (node (lf 65119) (lf 14312731080718) (lf 65119) (lf 65119)) (node (lf 213327) (lf 34423798846) (lf 213327) (lf 213327))) (node (node (lf 6486041818646664) (lf 8951419473799192) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 11263474171670576) (lf 7895068232945722) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 61182633) (lf 8315765919867940) (lf 61182633) (lf 61182633)) (lf 11979106311192))) (node (node (node (lf 44372615) (lf 12805219316782) (lf 44372615) (lf 44372615)) (node (lf 90799) (lf 13216704911400) (lf 90799) (lf 90799)) (node (lf 8389164117101710) (lf 15348109172774) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 13237654827085880) (lf 16378081343530) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14955029) (lf 15420049113160) (lf 14955029) (lf 14955029)) (node (lf 16255315497) (lf 13768878748716) (lf 16255315497) (lf 16255315497)) (node (lf 31765077) (lf 12112897269768) (lf 31765077) (lf 31765077)) (node (lf 202023) (lf 16793100385330) (lf 202023) (lf 202023))) (node (node (lf 24607806119) (lf 6556270813797400) (lf 24607806119) (lf 24607806119)) (node (lf 8471211567) (lf 14179597589550) (lf 8471211567) (lf 8471211567)) (node (lf 120549) (lf 16789602846740) (lf 120549) (lf 120549)) (lf 212315)) (node (node (lf 6588487205) (lf 11978407434270) (lf 6588487205) (lf 6588487205)) (node (lf 11428729413) (lf 7472856570040384) (lf 11428729413) (lf 11428729413)) (node (lf 28613165) (lf 34402760740) (lf 28613165) (lf 28613165)) (lf 21917397016))) (node (node (node (lf 9505146765057542) (lf 17480965225518) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 16020019) (lf 7893828866436136) (lf 16020019) (lf 16020019)) (node (lf 115409) (lf 15972897443896) (lf 115409) (lf 115409)) (node (lf 26129804081212) (lf 16799540763690) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 79507) (lf 27700031566) (lf 79507) (lf 79507)) (node (lf 13219017609368) (lf 14595394670636) (lf 13219017609368) (lf 13219017609368)) (node (lf 47691) (lf 34395420680) (lf 47691) (lf 47691)) (node (lf 220469) (lf 34423795768) (lf 220469) (lf 220469))) (node (node (lf 6587436553) (lf 6768201681630232) (lf 6587436553) (lf 6587436553)) (node (lf 25954184879) (lf 13218587115574) (lf 25954184879) (lf 25954184879)) (node (lf 27576901) (lf 16799266560020) (lf 27576901) (lf 27576901)) (lf 205711)) (node (node (lf 14911036971) (lf 8948808938970142) (lf 14911036971) (lf 14911036971)) (node (lf 10890808901) (lf 15418964099136) (lf 10890808901) (lf 10890808901)) (node (lf 67493613) (lf 6204154091426854) (lf 67493613) (lf 67493613)) (lf 26213914654)))) (node (node (node (node (lf 83591) (lf 15419379335208) (lf 83591) (lf 83591)) (node (lf 23533014671) (lf 7261196016713758) (lf 23533014671) (lf 23533014671)) (node (lf 8177095005538440) (lf 15421642156108) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17624190787760) (lf 14315952306214) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 47001235) (lf 26221254714) (lf 47001235) (lf 47001235)) (node (lf 5588619561984091174) (lf 22580074536) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 45639) (lf 6202225919532040) (lf 45639) (lf 45639)) (node (lf 34560655552) (lf 16793099861040) (lf 34560655552) (lf 34560655552))) (node (node (lf 25443865) (lf 7047752515075096) (lf 25443865) (lf 25443865)) (node (lf 33737762475) (lf 7049404735319086) (lf 33737762475) (lf 33737762475)) (node (lf 113245) (lf 8174063404992526) (lf 113245) (lf 113245)) (node (lf 200005) (lf 32811046972) (lf 200005) (lf 200005))) (node (node (lf 24874667657) (lf 8950594840072216) (lf 24874667657) (lf 24874667657)) (node (lf 8950050333482142) (lf 15417621921846) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 61197991) (lf 6486041118662692) (lf 61197991) (lf 61197991)) (lf 210303))) (node (node (node (lf 43851399) (lf 27691621420) (lf 43851399) (lf 43851399)) (node (lf 8737021481) (lf 7895476791712798) (lf 8737021481) (lf 8737021481)) (node (lf 14919441935) (lf 14522669618212) (lf 14919441935) (lf 14919441935)) (node (lf 31254071) (lf 16791219232810) (lf 31254071) (lf 31254071))) (node (node (lf 41759383) (lf 14594751899712) (lf 41759383) (lf 41759383)) (node (lf 8668024526163094) (lf 15416541862956) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126675) (lf 6485350165793800) (lf 126675) (lf 126675)) (node (lf 213279) (lf 12668290232370) (lf 213279) (lf 213279))) (node (node (lf 44124834) (lf 11977602127896) (lf 44124834) (lf 44124834)) (node (lf 31277) (lf 7472304398303278) (lf 31277) (lf 31277)) (node (lf 130783) (lf 16793090948110) (lf 130783) (lf 130783)) (node (lf 209233) (lf 17623912863812) (lf 209233) (lf 209233))) (node (node (lf 8175442375035016) (lf 11566090047518) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 34544644785) (lf 14593515624506) (lf 34544644785) (lf 34544644785)) (node (lf 28628523) (lf 12666411184164) (lf 28628523) (lf 28628523)) (lf 12803740038168))) (node (node (node (lf 44380809) (lf 13767291998254) (lf 44380809) (lf 44380809)) (node (lf 98993) (lf 14591099689000) (lf 98993) (lf 98993)) (node (lf 13040393801) (lf 29975148586) (lf 13040393801) (lf 13040393801)) (node (lf 65147) (lf 16793098288170) (lf 65147) (lf 65147))) (node (node (lf 29165431433) (lf 17481641819208) (lf 29165431433) (lf 29165431433)) (node (lf 31752761) (lf 15418152481836) (lf 31752761) (lf 31752761)) (node (lf 25473561) (lf 8315624722817032) (lf 25473561) (lf 25473561)) (node (lf 203051) (lf 14318368225336) (lf 203051) (lf 203051))) (node (node (lf 31052353159) (lf 7893276963134488) (lf 31052353159) (lf 31052353159)) (node (lf 17062196783) (lf 15416548180014) (lf 17062196783) (lf 17062196783)) (node (lf 120551) (lf 12114507882516) (lf 120551) (lf 120551)) (lf 213345)) (node (node (lf 14641550885) (lf 13765120645150) (lf 14641550885) (lf 14641550885)) (node (lf 30654171842) (lf 14182002497600) (lf 30654171842) (lf 30654171842)) (node (lf 17074789935) (lf 8176265381054500) (lf 17074789935) (lf 17074789935)) (lf 17480959458328))) (node (node (node (lf 45956751) (lf 13426115510326) (lf 45956751) (lf 45956751)) (node (lf 16016917) (lf 7049678807921704) (lf 16016917) (lf 16016917)) (node (lf 124627) (lf 31703737916) (lf 124627) (lf 124627)) (node (lf 13449173917031518) (lf 8315767530480688) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 49100435) (lf 28496949332) (lf 49100435) (lf 49100435)) (node (lf 13219017609368) (lf 27669338156) (lf 13219017609368) (lf 13219017609368)) (node (lf 63051) (lf 7331836686534664) (lf 63051) (lf 63051)) (node (lf 220471) (lf 34409577532) (lf 220471) (lf 220471))) (node (node (lf 14103629321) (lf 7471889128649752) (lf 14103629321) (lf 14103629321)) (node (lf 34276212399) (lf 8950049110786102) (lf 34276212399) (lf 34276212399)) (node (lf 26511909) (lf 6485353923890212) (lf 26511909) (lf 26511909)) (lf 203659)) (node (node (lf 8468585999) (lf 12528171117598) (lf 8468585999) (lf 8468585999)) (node (lf 14112034313) (lf 14595394672712) (lf 14112034313) (lf 14112034313)) (node (lf 62771889) (lf 16790412874790) (lf 62771889) (lf 62771889)) (lf 15415081746462)))) (node (node (node (node (lf 26080781446) (lf 23396637740) (lf 26080781446) (lf 26080781446)) (node (lf 32123999887) (lf 8950045889560606) (lf 32123999887) (lf 32123999887)) (node (lf 104011) (lf 17484844941388) (lf 104011) (lf 104011)) (node (lf 64349875) (lf 34403285030) (lf 64349875) (lf 64349875))) (node (node (lf 22295061) (lf 14594750326842) (lf 22295061) (lf 22295061)) (node (lf 24878343847) (lf 14591109146664) (lf 24878343847) (lf 24878343847)) (node (lf 61011) (lf 8383657005292552) (lf 61011) (lf 61011)) (node (lf 198921) (lf 8317004481071152) (lf 198921) (lf 198921))) (node (node (lf 38679904286) (lf 7892177451498520) (lf 38679904286) (lf 38679904286)) (node (lf 17205419660442) (lf 7893829671742510) (lf 17205419660442) (lf 17205419660442)) (node (lf 24422989) (lf 6204150870201358) (lf 24422989) (lf 24422989)) (node (lf 213321) (lf 67233852) (lf 213321) (lf 213321))) (node (node (lf 23800924809) (lf 20432590872) (lf 23800924809) (lf 23800924809)) (node (lf 8740698673) (lf 13219123986490) (lf 8740698673) (lf 8740698673)) (node (lf 60657319) (lf 7330466055086116) (lf 60657319) (lf 60657319)) (lf 217471))) (node (node (node (lf 6977933276680327) (lf 30107549740) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 20899323730988) (lf 14589766969374) (lf 20899323730988) (lf 20899323730988)) (node (lf 6020685853485732878) (lf 15349182394404) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64874167) (lf 8315766725174314) (lf 64874167) (lf 64874167))) (node (node (lf 48049811) (lf 26222850112) (lf 48049811) (lf 48049811)) (node (lf 17068599) (lf 13218583964716) (lf 17068599) (lf 17068599)) (node (lf 114327) (lf 6204150064894984) (lf 114327) (lf 114327)) (node (lf 205089) (lf 16792295075890) (lf 205089) (lf 205089))) (node (node (lf 59853474) (lf 13764315338776) (lf 59853474) (lf 59853474)) (node (lf 8740697631) (lf 7261747920015406) (lf 8740697631) (lf 8740697631)) (node (lf 15491736383696) (lf 16795506876430) (lf 15491736383696) (lf 15491736383696)) (node (lf 217429) (lf 34423808080) (lf 217429) (lf 217429))) (node (node (lf 5372023466279846922) (lf 6766965536346142) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34410429616) (lf 7895892866672698) (lf 34410429616) (lf 34410429616)) (node (lf 62248651) (lf 16792291405860) (lf 62248651) (lf 62248651)) (lf 13765812719640))) (node (node (node (lf 13766483841670) (lf 14182430317614) (lf 13766483841670) (lf 13766483841670)) (node (lf 32664022707) (lf 6556272961281064) (lf 32664022707) (lf 32664022707)) (node (lf 30253883081) (lf 28366108720) (lf 30253883081) (lf 30253883081)) (node (lf 66975467) (lf 17618537318442) (lf 66975467) (lf 66975467))) (node (node (lf 14863981684872) (lf 30107549772) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739115545) (lf 25789759532) (lf 8739115545) (lf 8739115545)) (node (lf 59093717) (lf 8175436989231112) (lf 59093717) (lf 59093717)) (node (lf 201009) (lf 34408003640) (lf 201009) (lf 201009))) (node (node (lf 8104935117636742) (lf 6767926803721240) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062194719) (lf 7049680686969910) (lf 17062194719) (lf 17062194719)) (node (lf 124651) (lf 16791481902100) (lf 124651) (lf 124651)) (lf 220075)) (node (node (lf 14645748269) (lf 15414394378270) (lf 14645748269) (lf 14645748269)) (node (lf 20746823) (lf 17480549963840) (lf 20746823) (lf 20746823)) (node (lf 62770895) (lf 8388196248887332) (lf 62770895) (lf 62770895)) (lf 12528863702046))) (node (node (node (lf 73353) (lf 14182432414774) (lf 73353) (lf 73353)) (node (lf 14961173) (lf 8949634914874408) (lf 14961173) (lf 14961173)) (node (lf 6128138514200037396) (lf 67216956) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6885977045520137278) (lf 8316179847344176) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 81439) (lf 30107562080) (lf 81439) (lf 81439)) (node (lf 8471737899) (lf 14596199980076) (lf 8471737899) (lf 8471737899)) (node (lf 114397) (lf 8177086256685064) (lf 114397) (lf 114397)) (node (lf 219451) (lf 16381571008572) (lf 219451) (lf 219451))) (node (node (lf 7661177353) (lf 7050088977301528) (lf 7661177353) (lf 7661177353)) (node (lf 34275686071) (lf 7895067696074806) (lf 34275686071) (lf 34275686071)) (node (lf 61196965) (lf 8314941286140964) (lf 61196965) (lf 61196965)) (lf 215971)) (node (node (lf 6319525391) (lf 12528182651934) (lf 6319525391) (lf 6319525391)) (node (lf 14114132489) (lf 7473269960645704) (lf 14114132489) (lf 14114132489)) (node (lf 62247633) (lf 7330466323521574) (lf 62247633) (lf 62247633)) (lf 17476666063902)))) (node (node (node (node (lf 18106885) (lf 25007256620) (lf 18106885) (lf 18106885)) (node (lf 6697148857535630) (lf 7895064474849310) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31461054146) (lf 8952251355283534) (lf 31461054146) (lf 31461054146)) (node (lf 64349412) (lf 16799539715110) (lf 64349412) (lf 64349412))) (node (node (lf 55913107) (lf 17479754382394) (lf 55913107) (lf 55913107)) (node (lf 25684176535) (lf 17477328760872) (lf 25684176535) (lf 25684176535)) (node (lf 60951) (lf 6203737748031496) (lf 60951) (lf 60951)) (node (lf 197903) (lf 8317829114798128) (lf 197903) (lf 197903))) (node (node (lf 22051) (lf 6133646028722200) (lf 22051) (lf 22051)) (node (lf 8740173357) (lf 12805196510254) (lf 8740173357) (lf 8740173357)) (node (lf 115421) (lf 6486038165872654) (lf 115421) (lf 115421)) (node (lf 215373) (lf 16795519459390) (lf 215373) (lf 215373))) (node (node (lf 31317117577) (lf 14176644799512) (lf 31317117577) (lf 31317117577)) (node (lf 17071665) (lf 8950049647657018) (lf 17071665) (lf 17071665)) (node (lf 12673603213496360) (lf 16791217659940) (lf 12673603213496360) (lf 12673603213496360)) (lf 13421544225816))) (node (node (node (lf 9293627404848132) (lf 34134096940) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 46489257) (lf 17475986583582) (lf 46489257) (lf 46489257)) (node (lf 8389164252632262) (lf 16246159497252) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17487962426550) (lf 13491852310570) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 78361) (lf 14183098522696) (lf 78361) (lf 78361)) (node (lf 8739122729) (lf 14592978742316) (lf 8739122729) (lf 8739122729)) (node (lf 8670640303869078) (lf 8174474916549640) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 202021) (lf 16379155085362) (lf 202021) (lf 202021))) (node (node (lf 5299825684777029154) (lf 15413589071896) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062723127) (lf 14591905011758) (lf 17062723127) (lf 17062723127)) (node (lf 52837) (lf 6203739358644244) (lf 52837) (lf 52837)) (lf 214359)) (node (node (lf 16105367754402) (lf 7470652983365662) (lf 16105367754402) (lf 16105367754402)) (node (lf 101059) (lf 8952248670928954) (lf 101059) (lf 101059)) (node (lf 62772907) (lf 15964957603876) (lf 62772907) (lf 62772907)) (lf 14178129583128))) (node (node (node (lf 10615537167) (lf 15419380908078) (lf 10615537167) (lf 10615537167)) (node (lf 16655125669538) (lf 8948810281147432) (lf 16655125669538) (lf 16655125669538)) (node (lf 59089615) (lf 16247773255728) (lf 59089615) (lf 59089615)) (node (lf 17488499299514) (lf 8319477576945706) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14868143220872) (lf 34142485580) (lf 14868143220872) (lf 14868143220872)) (node (lf 25952612009) (lf 25801293868) (lf 25952612009) (lf 25952612009)) (node (lf 59093657) (lf 15961199507464) (lf 59093657) (lf 59093657)) (node (lf 211253) (lf 17618540988472) (lf 211253) (lf 211253))) (node (node (lf 7661178405) (lf 7471614250740760) (lf 7661178405) (lf 7661178405)) (node (lf 25954186935) (lf 7894105623393334) (lf 25954186935) (lf 25954186935)) (node (lf 124579) (lf 13076581087252) (lf 124579) (lf 124579)) (lf 201065)) (node (node (lf 89647) (lf 6556271619103774) (lf 89647) (lf 89647)) (node (lf 60661447) (lf 8951012525644864) (lf 60661447) (lf 60661447)) (node (lf 62758575) (lf 8390120394250276) (lf 62758575) (lf 62758575)) (lf 13216058474526))) (node (node (node (lf 54861449) (lf 15419383005238) (lf 54861449) (lf 54861449)) (node (lf 21173128153108) (lf 13216719601704) (lf 21173128153108) (lf 21173128153108)) (node (lf 32940337813) (lf 34409588286) (lf 32940337813) (lf 32940337813)) (node (lf 9024756340341950) (lf 13492657616944) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 5155429569463331854) (lf 34134097016) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471209515) (lf 15421642156076) (lf 8471209515) (lf 8471209515)) (node (lf 113307) (lf 17620139024392) (lf 113307) (lf 113307)) (node (lf 203071) (lf 16245742149692) (lf 203071) (lf 203071))) (node (node (lf 14107828777) (lf 7894513913724952) (lf 14107828777) (lf 14107828777)) (node (lf 25683648159) (lf 15417615620150) (lf 25683648159) (lf 25683648159)) (node (lf 64342725) (lf 11704338502692) (lf 64342725) (lf 64342725)) (lf 201607)) (node (node (lf 14914706983) (lf 12803049026590) (lf 14914706983) (lf 14914706983)) (node (lf 28104298181) (lf 7895894745720904) (lf 28104298181) (lf 28104298181)) (node (lf 62235313) (lf 6697285060158502) (lf 62235313) (lf 62235313)) (lf 11979780283432))))) (node (node (node (node (node (lf 5639) (lf 26216536104) (lf 5639) (lf 5639)) (node (lf 32124526251) (lf 8949633572697118) (lf 32124526251) (lf 32124526251)) (node (lf 31329718921) (lf 17481623728200) (lf 31329718921) (lf 31329718921)) (node (lf 17624191848624) (lf 8175441015762982) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 39660179) (lf 13426116558906) (lf 39660179) (lf 39660179)) (node (lf 8470160935) (lf 8950596987555880) (lf 8470160935) (lf 8470160935)) (node (lf 8600133718083732) (lf 67234015) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 67501761) (lf 32795293744) (lf 67501761) (lf 67501761))) (node (node (lf 15281266961550) (lf 6414433812757528) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684694683) (lf 34124394540) (lf 25684694683) (lf 25684694683)) (node (lf 104091) (lf 6203738553337870) (lf 104091) (lf 104091)) (node (lf 217409) (lf 32809996348) (lf 217409) (lf 217409))) (node (node (lf 31317118629) (lf 7472851201331224) (lf 31317118629) (lf 31317118629)) (node (lf 8950050334534830) (lf 7895892329801782) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 29150759) (lf 16790412350500) (lf 29150759) (lf 29150759)) (lf 217469))) (node (node (node (lf 43848327) (lf 26894700588) (lf 43848327) (lf 43848327)) (node (lf 90673) (lf 21237897246) (lf 90673) (lf 90673)) (node (lf 5984586550283113540) (lf 14527762571272) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 126583) (lf 6697148158074922) (lf 126583) (lf 126583))) (node (node (lf 14430743) (lf 26222827584) (lf 14430743) (lf 14430743)) (node (lf 6697699689188502) (lf 23373831212) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126681) (lf 8314800089090056) (lf 126681) (lf 126681)) (node (lf 218393) (lf 17623907620912) (lf 218393) (lf 218393))) (node (node (lf 84517) (lf 7892864646271000) (lf 84517) (lf 84517)) (node (lf 17070637) (lf 8949635720180782) (lf 17070637) (lf 17070637)) (node (lf 48671) (lf 16236883769358) (lf 48671) (lf 48671)) (node (lf 215375) (lf 8317831799152708) (lf 215375) (lf 215375))) (node (node (lf 8175442375036068) (lf 15413595389976) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 25954185905) (lf 13768891338810) (lf 25954185905) (lf 25954185905)) (node (lf 16042568028328) (lf 8386134664569892) (lf 16042568028328) (lf 16042568028328)) (lf 13423691717656))) (node (node (node (lf 52761223) (lf 13425308103726) (lf 52761223) (lf 52761223)) (node (lf 50684585) (lf 13766462822440) (lf 50684585) (lf 50684585)) (node (lf 107089) (lf 15972892725286) (lf 107089) (lf 107089)) (node (lf 13237654827085880) (lf 32793720874) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14955017) (lf 15420057501768) (lf 14955017) (lf 14955017)) (node (lf 16255315481) (lf 24984450092) (lf 16255315481) (lf 16255315481)) (node (lf 23374361) (lf 6908249828777992) (lf 23374361) (lf 23374361)) (node (lf 208167) (lf 34423792690) (lf 208167) (lf 208167))) (node (node (lf 23532490375) (lf 6767377047903256) (lf 23532490375) (lf 23532490375)) (node (lf 8471211551) (lf 7895891256059950) (lf 8471211551) (lf 8471211551)) (node (lf 124645) (lf 17614236567572) (lf 124645) (lf 124645)) (lf 218459)) (node (node (lf 8200149547) (lf 12528165345310) (lf 8200149547) (lf 8200149547)) (node (lf 5840188786643076100) (lf 7895069038252096) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12814616116631596) (lf 8316590553594916) (lf 12814616116631596) (lf 12814616116631596)) (lf 20432586264))) (node (node (node (lf 41754247) (lf 12806293058614) (lf 41754247) (lf 41754247)) (node (lf 14968357) (lf 12529524829224) (lf 14968357) (lf 14968357)) (node (lf 43603) (lf 32797402680) (lf 43603) (lf 43603)) (node (lf 26129804081212) (lf 34423788586) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 95899) (lf 17482447125582) (lf 95899) (lf 95899)) (node (lf 25818393768) (lf 15420031537196) (lf 25818393768) (lf 25818393768)) (node (lf 63069) (lf 6909211901459464) (lf 63069) (lf 63069)) (node (lf 210231) (lf 13494536666172) (lf 210231) (lf 210231))) (node (node (lf 14105727527) (lf 7049676660438040) (lf 14105727527) (lf 14105727527)) (node (lf 25954184863) (lf 7472305472045110) (lf 25954184863) (lf 25954184863)) (node (lf 27576869) (lf 34423777300) (lf 27576869) (lf 27576869)) (lf 207215)) (node (node (lf 8468586023) (lf 6556821374921758) (lf 8468586023) (lf 8468586023)) (node (lf 14112034373) (lf 8952249476235328) (lf 14112034373) (lf 14112034373)) (node (lf 62773937) (lf 6274522836128806) (lf 62773937) (lf 62773937)) (lf 14182426123294)))) (node (node (node (node (lf 99975) (lf 22591369256) (lf 99975) (lf 99975)) (node (lf 32123999911) (lf 7472302250819614) (lf 32123999911) (lf 32123999911)) (node (lf 8177644761352328) (lf 28485658700) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17623922352304) (lf 15965226039334) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 7400970914441363) (lf 14181219474490) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619561984091158) (lf 17477328738344) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 61017) (lf 6483700898339848) (lf 61017) (lf 61017)) (node (lf 199555) (lf 17617733581872) (lf 199555) (lf 199555))) (node (node (lf 25461279) (lf 10878098357272) (lf 25461279) (lf 25461279)) (node (lf 13081846043802) (lf 12530318601262) (lf 13081846043802) (lf 13081846043802)) (node (lf 25475669) (lf 8314800894396430) (lf 25475669) (lf 25475669)) (node (lf 202053) (lf 34421659708) (lf 202053) (lf 202053))) (node (node (lf 31321313959) (lf 14176633788440) (lf 31321313959) (lf 31321313959)) (node (lf 8949980942916766) (lf 8952248134058038) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 64872167) (lf 12116655366180) (lf 64872167) (lf 64872167)) (lf 211867))) (node (node (node (lf 52240007) (lf 27700010028) (lf 52240007) (lf 52240007)) (node (lf 8737020457) (lf 14177450105886) (lf 8737020457) (lf 8737020457)) (node (lf 14918915655) (lf 15347303339044) (lf 14918915655) (lf 14918915655)) (node (lf 33353271) (lf 17615852953642) (lf 33353271) (lf 33353271))) (node (node (lf 40185479) (lf 15418975371328) (lf 40185479) (lf 40185479)) (node (lf 8668436978551958) (lf 23385365548) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 108183) (lf 11425702497288) (lf 108183) (lf 108183)) (node (lf 218399) (lf 6697698987634738) (lf 218399) (lf 218399))) (node (node (lf 30645766818) (lf 12527360038936) (lf 30645766818) (lf 30645766818)) (node (lf 97855) (lf 7894516866514990) (lf 97855) (lf 97855)) (node (lf 114335) (lf 7331837491841038) (lf 114335) (lf 114335)) (node (lf 211285) (lf 34423801924) (lf 211285) (lf 211285))) (node (node (lf 7931189803) (lf 6133646834028574) (lf 7931189803) (lf 7931189803)) (node (lf 25953923248) (lf 15418152491066) (lf 25953923248) (lf 25953923248)) (node (lf 29152811) (lf 8175440747327524) (lf 29152811) (lf 29152811)) (lf 13425302336536))) (node (node (node (lf 52769417) (lf 13770113454126) (lf 52769417) (lf 52769417)) (node (lf 91699) (lf 15415736555560) (lf 91699) (lf 91699)) (node (lf 13040392777) (lf 16246161070122) (lf 13040392777) (lf 13040392777)) (node (lf 63035) (lf 17617732009002) (lf 63035) (lf 63035))) (node (node (lf 29173822101) (lf 27700010060) (lf 29173822101) (lf 29173822101)) (node (lf 14963225) (lf 24995984428) (lf 14963225) (lf 14963225)) (node (lf 31765065) (lf 17615844040712) (lf 31765065) (lf 31765065)) (node (lf 207147) (lf 16242520913976) (lf 207147) (lf 207147))) (node (node (lf 6415535501558918) (lf 11977621527576) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062196767) (lf 8952247060316206) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 16791213465620) (lf 124647) (lf 124647)) (lf 215393)) (node (node (lf 14645746219) (lf 21226346526) (lf 14645746219) (lf 14645746219)) (node (lf 15696547384002) (lf 14594320930880) (lf 15696547384002) (lf 15696547384002)) (node (lf 12885122300288046) (lf 17618535745572) (lf 12885122300288046) (lf 12885122300288046)) (lf 21918930974))) (node (node (node (lf 54345359) (lf 13768365740086) (lf 54345359) (lf 54345359)) (node (lf 13388309) (lf 12804391203880) (lf 13388309) (lf 13388309)) (node (lf 108179) (lf 31730751548) (lf 108179) (lf 108179)) (node (lf 13449173917023294) (lf 12668021796912) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 79509) (lf 28505337940) (lf 79509) (lf 79509)) (node (lf 25818386584) (lf 30089975852) (lf 25818386584) (lf 25818386584)) (node (lf 38427) (lf 8176261622958088) (lf 38427) (lf 38427)) (node (lf 210235) (lf 14319978842172) (lf 210235) (lf 210235))) (node (node (lf 7663276581) (lf 7894101596861464) (lf 7663276581) (lf 7663276581)) (node (lf 34276212383) (lf 13768342933558) (lf 34276212383) (lf 34276212383)) (node (lf 62247653) (lf 11429460593700) (lf 62247653) (lf 62247653)) (lf 211321)) (node (node (lf 14914708015) (lf 7260508821941278) (lf 14914708015) (lf 14914708015)) (node (lf 14114132549) (lf 15420031539272) (lf 14114132549) (lf 14114132549)) (node (lf 67493585) (lf 6274935152992294) (lf 67493585) (lf 67493585)) (lf 15419376713758)))) (node (node (node (node (lf 9703941) (lf 26218093612) (lf 9703941) (lf 9703941)) (node (lf 25681546895) (lf 13765121708062) (lf 25681546895) (lf 25681546895)) (node (lf 20748875) (lf 34124394572) (lf 20748875) (lf 20748875)) (node (lf 64874163) (lf 17617730960422) (lf 64874163) (lf 64874163))) (node (node (lf 22292997) (lf 15418170064954) (lf 22292997) (lf 22292997)) (node (lf 24878343831) (lf 8951421621282856) (lf 24878343831) (lf 24878343831)) (node (lf 42519) (lf 7328538151626760) (lf 42519) (lf 42519)) (node (lf 201993) (lf 16793905170480) (lf 201993) (lf 201993))) (node (node (lf 38679904280) (lf 10878109891608) (lf 38679904280) (lf 38679904280)) (node (lf 17205014647962) (lf 12530330135598) (lf 17205014647962) (lf 17205014647962)) (node (lf 47701) (lf 6485625849009166) (lf 47701) (lf 47701)) (node (lf 214345) (lf 7331843934292030) (lf 214345) (lf 214345))) (node (node (lf 31319216805) (lf 17475181254680) (lf 31319216805) (lf 31319216805)) (node (lf 17071677) (lf 7472306008916026) (lf 17071677) (lf 17071677)) (node (lf 119401) (lf 8174890991509540) (lf 119401) (lf 119401)) (lf 219519))) (node (node (node (lf 70153) (lf 30115938348) (lf 70153) (lf 70153)) (node (lf 20899323730984) (lf 8951420279105566) (lf 20899323730984) (lf 20899323730984)) (node (lf 6020685853485730830) (lf 28362962980) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66973415) (lf 12667216490538) (lf 66973415) (lf 66973415))) (node (node (lf 41758343) (lf 17480559688768) (lf 41758343) (lf 41758343)) (node (lf 14970409) (lf 13768341875756) (lf 14970409) (lf 14970409)) (node (lf 126663) (lf 11700580406280) (lf 126663) (lf 126663)) (node (lf 206113) (lf 13080607619122) (lf 206113) (lf 206113))) (node (node (lf 85543) (lf 20421040152) (lf 85543) (lf 85543)) (node (lf 17062723131) (lf 7472854154121262) (lf 17062723131) (lf 17062723131)) (node (lf 17622443342040) (lf 8389842563551246) (lf 17622443342040) (lf 17622443342040)) (node (lf 218453) (lf 17623922301032) (lf 218453) (lf 218453))) (node (node (lf 5372024291182003210) (lf 7048440515153950) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17618139967664) (lf 14593525065786) (lf 17618139967664) (lf 17618139967664)) (node (lf 62248619) (lf 13078728570916) (lf 62248619) (lf 62248619)) (lf 13770107686936))) (node (node (node (lf 11279883) (lf 14591925725230) (lf 11279883) (lf 11279883)) (node (lf 32662972051) (lf 6767379195386920) (lf 32662972051) (lf 32662972051)) (node (lf 54894281) (lf 29976721456) (lf 54894281) (lf 54894281)) (node (lf 66975419) (lf 8177090820087850) (lf 66975419) (lf 66975419))) (node (node (lf 14868143221908) (lf 30115938380) (lf 14868143221908) (lf 14868143221908)) (node (lf 16257413673) (lf 14182002491436) (lf 16257413673) (lf 16257413673)) (node (lf 56994505) (lf 17616917786632) (lf 56994505) (lf 56994505)) (node (lf 203057) (lf 8316593237949496) (lf 203057) (lf 203057))) (node (node (lf 8104935922943110) (lf 7049401782529048) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062190623) (lf 12806270252086) (lf 17062190623) (lf 17062190623)) (node (lf 120515) (lf 17616115622932) (lf 120515) (lf 120515)) (lf 221537)) (node (node (lf 14645746213) (lf 21237880862) (lf 14645746213) (lf 14645746213)) (node (lf 54366919) (lf 7473268886903872) (lf 54366919) (lf 54366919)) (node (lf 62770863) (lf 8319476771639332) (lf 62770863) (lf 62770863)) (lf 13424767036446))) (node (node (node (lf 90767) (lf 14592999467062) (lf 90767) (lf 90767)) (node (lf 16009749) (lf 7050091124785192) (lf 16009749) (lf 16009749)) (node (lf 11969020535546900) (lf 67157564) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 34560925375) (lf 16792294551600) (lf 34560925375) (lf 34560925375))) (node (node (lf 16530971) (lf 30115950688) (lf 16530971) (lf 16530971)) (node (lf 8202774059) (lf 15420836846636) (lf 8202774059) (lf 8202774059)) (node (lf 113363) (lf 8317823746088968) (lf 113363) (lf 113363)) (node (lf 220475) (lf 32800540732) (lf 220475) (lf 220475))) (node (node (lf 14107824677) (lf 13214560583704) (lf 14107824677) (lf 14107824677)) (node (lf 25684696735) (lf 13768354467894) (lf 25684696735) (lf 25684696735)) (node (lf 64346853) (lf 17614509198372) (lf 64346853) (lf 64346853)) (lf 219513)) (node (node (lf 14910510631) (lf 8949358694788126) (lf 14910510631) (lf 14910510631)) (node (lf 5912387943877872708) (lf 7895482428857416) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62247601) (lf 8174891259944998) (lf 62247601) (lf 62247601)) (lf 17480961031198)))) (node (node (node (node (lf 3936775) (lf 26221245484) (lf 3936775) (lf 3936775)) (node (lf 8386960926004390) (lf 13765133242398) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 10891859525) (lf 15421648453716) (lf 10891859525) (lf 10891859525)) (node (lf 64349396) (lf 34423786534) (lf 64349396) (lf 64349396))) (node (node (lf 55915157) (lf 17480968371258) (lf 55915157) (lf 55915157)) (node (lf 33201943223) (lf 12530312829996) (lf 33201943223) (lf 33201943223)) (node (lf 6165082517612825622) (lf 11288263542792) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 206095) (lf 16795515789360) (lf 206095) (lf 206095))) (node (node (lf 84643) (lf 6415121007530008) (lf 84643) (lf 84643)) (node (lf 17070651) (lf 7260785847333934) (lf 17070651) (lf 17070651)) (node (lf 113365) (lf 12113702576142) (lf 113365) (lf 113365)) (node (lf 216397) (lf 16799277570110) (lf 216397) (lf 216397))) (node (node (lf 24876765833) (lf 8951007156935704) (lf 24876765833) (lf 24876765833)) (node (lf 17070649) (lf 13768879804474) (lf 17070649) (lf 17070649)) (node (lf 61197993) (lf 17615851380772) (lf 61197993) (lf 61197993)) (lf 13422886408216))) (node (node (node (lf 9293627408781830) (lf 34142485548) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 46489257) (lf 11979749611560) (lf 46489257) (lf 46489257)) (node (lf 7825252091006094) (lf 16247770109988) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 25854794584152) (lf 14316489177130) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 6565397) (lf 14183106911304) (lf 6565397) (lf 6565397)) (node (lf 8739122713) (lf 15417615608876) (lf 8739122713) (lf 8739122713)) (node (lf 111193) (lf 8315212405953544) (lf 111193) (lf 111193)) (node (lf 207141) (lf 32795818034) (lf 207141) (lf 207141))) (node (node (lf 5299825134215644166) (lf 20432574488) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740691487) (lf 15416541878318) (lf 8740691487) (lf 8740691487)) (node (lf 54887) (lf 6274108103346196) (lf 54887) (lf 54887)) (lf 217431)) (node (node (lf 31452649122) (lf 7892865451577374) (lf 31452649122) (lf 31452649122)) (node (lf 102083) (lf 17479744679994) (lf 102083) (lf 102083)) (node (lf 65918635) (lf 16239836559396) (lf 65918635) (lf 65918635)) (lf 14182424550424))) (node (node (node (lf 9502945590383622) (lf 23396675630) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 16654588003474) (lf 6767928951204904) (lf 16654588003474) (lf 16654588003474)) (node (lf 107215) (lf 34418286640) (lf 107215) (lf 107215)) (node (lf 51034773596) (lf 8390121199556650) (lf 51034773596) (lf 51034773596))) (node (node (lf 79387) (lf 14596220692558) (lf 79387) (lf 79387)) (node (lf 25952611993) (lf 17480549957676) (lf 25952611993) (lf 25952611993)) (node (lf 56988313) (lf 16236078462984) (lf 56988313) (lf 56988313)) (node (lf 212277) (lf 16795517886520) (lf 212277) (lf 212277))) (node (node (lf 5513169417) (lf 7893826718952472) (lf 5513169417) (lf 5513169417)) (node (lf 25954186927) (lf 12806281786422) (lf 25954186927) (lf 25954186927)) (node (lf 8530729332999330) (lf 32787953684) (lf 8530729332999330) (lf 8530729332999330)) (lf 207209)) (node (node (lf 6589011495) (lf 6767377853209630) (lf 6589011495) (lf 6589011495)) (node (lf 54365831) (lf 7895893671979072) (lf 54365831) (lf 54365831)) (node (lf 34288279215) (lf 16799270754340) (lf 34288279215) (lf 34288279215)) (lf 13426109218846))) (node (node (node (lf 90761) (lf 26220228662) (lf 90761) (lf 90761)) (node (lf 21173666596884) (lf 13766463885352) (lf 21173666596884) (lf 21173666596884)) (node (lf 32939281045) (lf 34415148094) (lf 32939281045) (lf 32939281045)) (node (lf 9024756338244798) (lf 14317294483504) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 25677346447) (lf 34142485624) (lf 25677346447) (lf 25677346447)) (node (lf 8471205403) (lf 28485658668) (lf 8471205403) (lf 8471205403)) (node (lf 128735) (lf 8319473013542920) (lf 128735) (lf 128735)) (node (lf 207167) (lf 16383181627452) (lf 207167) (lf 207167))) (node (node (lf 14105727497) (lf 13214572118040) (lf 14105727497) (lf 14105727497)) (node (lf 34275684015) (lf 24459122742) (lf 34275684015) (lf 34275684015)) (node (lf 64342693) (lf 6696735035905060) (lf 64342693) (lf 64342693)) (lf 211325)) (node (node (lf 14910508559) (lf 7260783699850270) (lf 14910508559) (lf 14910508559)) (node (lf 31325523653) (lf 14595404113992) (lf 31325523653) (lf 31325523653)) (node (lf 67490513) (lf 17616120341542) (lf 67490513) (lf 67490513)) (lf 13423695911976))))) (node (node (node (node (node (lf 4650039322884967428) (lf 14178803555368) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 32124526247) (lf 7050089782607902) (lf 32124526247) (lf 32124526247)) (node (lf 8177645701663940) (lf 14596199980108) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16386971771056) (lf 13078997006374) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 40708755) (lf 13770116599866) (lf 40708755) (lf 40708755)) (node (lf 8470160919) (lf 14178781272104) (lf 8470160919) (lf 8470160919)) (node (lf 45651) (lf 5780013451320328) (lf 45651) (lf 45651)) (node (lf 34560918209) (lf 34405906480) (lf 34560918209) (lf 34560918209))) (node (node (lf 7824008685366414) (lf 6555171302161432) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33738815147) (lf 6556823522405422) (lf 33738815147) (lf 33738815147)) (node (lf 128667) (lf 6485213532145678) (lf 128667) (lf 128667)) (node (lf 220481) (lf 34420609084) (lf 220481) (lf 220481))) (node (node (lf 23800925833) (lf 7895063669542936) (lf 23800925833) (lf 23800925833)) (node (lf 8950050334534814) (lf 14592988194870) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62771943) (lf 17615046071332) (lf 62771943) (lf 62771943)) (lf 219517))) (node (node (node (lf 52236935) (lf 42768428) (lf 52236935) (lf 52236935)) (node (lf 6589012521) (lf 17475986561054) (lf 6589012521) (lf 6589012521)) (node (lf 11687544482993220) (lf 15352396292104) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 33354359) (lf 7330466860392490) (lf 33354359) (lf 33354359))) (node (node (lf 14433815) (lf 14182435036224) (lf 14433815) (lf 14433815)) (node (lf 8668436978558118) (lf 14179586563116) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111255) (lf 17614233421832) (lf 111255) (lf 111255)) (node (lf 220441) (lf 16799542336560) (lf 220441) (lf 220441))) (node (node (lf 11817509) (lf 11565304664088) (lf 11817509) (lf 11817509)) (node (lf 33341) (lf 13217513373742) (lf 33341) (lf 33341)) (node (lf 115423) (lf 32786380814) (lf 115423) (lf 115423)) (node (lf 216399) (lf 16795521032260) (lf 216399) (lf 216399))) (node (node (lf 8174891678910600) (lf 8952244107526168) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34544647865) (lf 8950599403475002) (lf 34544647865) (lf 34544647865)) (node (lf 29153899) (lf 16791486096420) (lf 29153899) (lf 29153899)) (lf 12528862129176))) (node (node (node (lf 27017941639) (lf 13217536180270) (lf 27017941639) (lf 27017941639)) (node (lf 50684585) (lf 22568523816) (lf 50684585) (lf 50684585)) (node (lf 10892384841) (lf 34403296806) (lf 10892384841) (lf 10892384841)) (node (lf 25854790905912) (lf 34404333610) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 5047131659050690568) (lf 26886336584) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17068585) (lf 14181197181996) (lf 17068585) (lf 17068585)) (node (lf 25473609) (lf 7330462296989704) (lf 25473609) (lf 25473609)) (node (lf 197931) (lf 13081412925496) (lf 197931) (lf 197931))) (node (node (lf 24606232199) (lf 7048852026711064) (lf 24606232199) (lf 24606232199)) (node (lf 17062196791) (lf 14591914453038) (lf 17062196791) (lf 17062196791)) (node (lf 117443) (lf 6204151675507732) (lf 117443) (lf 117443)) (lf 207763)) (node (node (lf 14642600491) (lf 12803044300830) (lf 14642600491) (lf 14642600491)) (node (lf 30791799493) (lf 13769696645184) (lf 30791799493) (lf 30791799493)) (node (lf 62248164) (lf 17617730436132) (lf 62248164) (lf 62248164)) (lf 26212364312))) (node (node (node (lf 45948551) (lf 13425310200886) (lf 45948551) (lf 45948551)) (node (lf 14968341) (lf 8949360036965416) (lf 14968341) (lf 14968341)) (node (lf 109267) (lf 34408015416) (lf 109267) (lf 109267)) (node (lf 51031095356) (lf 12255704933424) (lf 51031095356) (lf 51031095356))) (node (node (lf 41760403) (lf 15421659725908) (lf 41760403) (lf 41760403)) (node (lf 25818393752) (lf 26875039788) (lf 25818393752) (lf 25818393752)) (node (lf 47643) (lf 7331424369671176) (lf 47643) (lf 47643)) (node (lf 213303) (lf 16243326221372) (lf 213303) (lf 213303))) (node (node (lf 7661178377) (lf 12802243720216) (lf 7661178377) (lf 7661178377)) (node (lf 34276212407) (lf 7894517940256822) (lf 34276212407) (lf 34276212407)) (node (lf 28625477) (lf 5992772710976548) (lf 28625477) (lf 28625477)) (lf 209263)) (node (node (lf 6589009423) (lf 6767927609027614) (lf 6589009423) (lf 6589009423)) (node (lf 9816541705) (lf 17480549986368) (lf 9816541705) (lf 9816541705)) (node (lf 67493609) (lf 11704606938150) (lf 67493609) (lf 67493609)) (lf 14590448019486)))) (node (node (node (node (lf 83603) (lf 26216558632) (lf 83603) (lf 83603)) (node (lf 25681548943) (lf 7894514719031326) (lf 25681548943) (lf 25681548943)) (node (lf 8177645701663880) (lf 17483234322508) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64875251) (lf 16240104994854) (lf 64875251) (lf 64875251))) (node (node (lf 76309) (lf 14182433463354) (lf 76309) (lf 76309)) (node (lf 5588619561984085014) (lf 14178792283176) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45591) (lf 9776435043336) (lf 45591) (lf 45591)) (node (lf 206083) (lf 7331842055243824) (lf 206083) (lf 206083))) (node (node (lf 25461273) (lf 7258858749180952) (lf 25461273) (lf 25461273)) (node (lf 17205419664554) (lf 7260510969424942) (lf 17205419664554) (lf 17205419664554)) (node (lf 25475661) (lf 11426507803662) (lf 25475661) (lf 25475661)) (node (lf 206149) (lf 32811572284) (lf 206149) (lf 206149))) (node (node (lf 31317118601) (lf 14588952221720) (lf 31317118601) (lf 31317118601)) (node (lf 98881) (lf 17479207809078) (lf 98881) (lf 98881)) (node (lf 62770855) (lf 6697147352768548) (lf 62770855) (lf 62770855)) (lf 213375))) (node (node (node (lf 43855495) (lf 28496930860) (lf 43855495) (lf 43855495)) (node (lf 10700453750265896) (lf 8951007962242078) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853485732934) (lf 14523474927652) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31247927) (lf 12254899627050) (lf 31247927) (lf 31247927))) (node (node (lf 48050839) (lf 15419385626688) (lf 48050839) (lf 48050839)) (node (lf 8668436843023510) (lf 17478134029356) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114375) (lf 7329775102217224) (lf 114375) (lf 114375)) (node (lf 220447) (lf 7331017689952306) (lf 220447) (lf 220447))) (node (node (lf 30645766818) (lf 12802238994456) (lf 30645766818) (lf 30645766818)) (node (lf 8740697655) (lf 13217524908078) (lf 8740697655) (lf 8740697655)) (node (lf 115297) (lf 8387368662370318) (lf 115297) (lf 115297)) (node (lf 212309) (lf 8319482677219408) (lf 212309) (lf 212309))) (node (node (lf 5370334616419582986) (lf 6415121812836382) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17618139967664) (lf 17479744657466) (lf 17618139967664) (lf 17618139967664)) (node (lf 62773995) (lf 8316178236731428) (lf 62773995) (lf 62773995)) (lf 13216056901656))) (node (node (node (lf 52777609) (lf 26218108974) (lf 52777609) (lf 52777609)) (node (lf 15494707) (lf 22580058152) (lf 15494707) (lf 15494707)) (node (lf 23100636305480) (lf 32804525098) (lf 23100636305480) (lf 23100636305480)) (node (lf 33355323) (lf 7331841249937450) (lf 33355323) (lf 33355323))) (node (node (lf 29173822089) (lf 28496930892) (lf 29173822089) (lf 29173822089)) (node (lf 31748649) (lf 17479744648236) (lf 31748649) (lf 31748649)) (node (lf 23368217) (lf 7330599735944200) (lf 23368217) (lf 23368217)) (node (lf 216365) (lf 16379960391736) (lf 216365) (lf 216365))) (node (node (lf 8104935923207842) (lf 8948808133663768) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8470158879) (lf 17478134067246) (lf 8470158879) (lf 8470158879)) (node (lf 118467) (lf 6486176410133524) (lf 118467) (lf 118467)) (lf 217441)) (node (node (lf 8200149541) (lf 14177439078430) (lf 8200149541) (lf 8200149541)) (node (lf 30657317570) (lf 15418957797440) (lf 30657317570) (lf 30657317570)) (node (lf 66969323) (lf 8177090014781476) (lf 66969323) (lf 66969323)) (lf 26213898270))) (node (node (node (lf 54353551) (lf 13770115551286) (lf 54353551) (lf 54353551)) (node (lf 16020005) (lf 7894103744345128) (lf 16020005) (lf 16020005)) (node (lf 109141) (lf 31733897276) (lf 109141) (lf 109141)) (node (lf 13449173914926142) (lf 6697698719199280) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 113301) (lf 17483244043348) (lf 113301) (lf 113301)) (node (lf 95803) (lf 31496236) (lf 95803) (lf 95803)) (node (lf 63003) (lf 8316999112361992) (lf 63003) (lf 63003)) (node (lf 212283) (lf 15969252575292) (lf 212283) (lf 212283))) (node (node (lf 6587435529) (lf 12802255254552) (lf 6587435529) (lf 6587435529)) (node (lf 25684700847) (lf 7261748993757238) (lf 25684700847) (lf 25684700847)) (node (lf 64344805) (lf 7329778860313636) (lf 64344805) (lf 64344805)) (lf 213369)) (node (node (lf 14911036943) (lf 7471615056047134) (lf 14911036943) (lf 14911036943)) (node (lf 10890807817) (lf 26875041864) (lf 10890807817) (lf 10890807817)) (node (lf 67493553) (lf 6486041387098150) (lf 67493553) (lf 67493553)) (lf 21918969886)))) (node (node (node (node (lf 18092549) (lf 24470383660) (lf 18092549) (lf 18092549)) (node (lf 32128196263) (lf 7261745772531742) (lf 32128196263) (lf 32128196263)) (node (lf 20223499) (lf 7895895551027278) (lf 20223499) (lf 20223499)) (node (lf 65922739) (lf 8177090283216934) (lf 65922739) (lf 65922739))) (node (node (lf 40184467) (lf 15419384053818) (lf 40184467) (lf 40184467)) (node (lf 33200369331) (lf 15415742873640) (lf 33200369331) (lf 33200369331)) (node (lf 60999) (lf 5851894024521736) (lf 60999) (lf 60999)) (node (lf 206089) (lf 17618538891312) (lf 206089) (lf 206089))) (node (node (lf 18979) (lf 8947708622027800) (lf 18979) (lf 18979)) (node (lf 8809174868251802) (lf 8949360842271790) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 47693) (lf 11701385712654) (lf 47693) (lf 47693)) (node (lf 211277) (lf 8176268870715454) (lf 211277) (lf 211277))) (node (node (lf 24874666633) (lf 7473263518194712) (lf 24874666633) (lf 24874666633)) (node (lf 8740696625) (lf 7894518477127738) (lf 8740696625) (lf 8740696625)) (node (lf 16267907625) (lf 8315628480913444) (lf 16267907625) (lf 16267907625)) (lf 221567))) (node (node (node (lf 9808654857) (lf 42790956) (lf 9808654857) (lf 9808654857)) (node (lf 20899323729960) (lf 15414400696350) (lf 20899323729960) (lf 20899323729960)) (node (lf 6020685853350202382) (lf 29973575716) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66973367) (lf 8316179042037802) (lf 66973367) (lf 66973367))) (node (node (lf 48053911) (lf 17480969944128) (lf 48053911) (lf 48053911)) (node (lf 14970393) (lf 24447577132) (lf 14970393) (lf 14970393)) (node (lf 102039) (lf 6907837511914504) (lf 102039) (lf 102039)) (node (lf 198949) (lf 13492926052402) (lf 198949) (lf 198949))) (node (node (lf 7394316839) (lf 14176633772056) (lf 7394316839) (lf 7394316839)) (node (lf 8740695599) (lf 7895066622332974) (lf 8740695599) (lf 8740695599)) (node (lf 17622443342032) (lf 17623898707982) (lf 17622443342032) (lf 17622443342032)) (node (lf 221525) (lf 34423822444) (lf 221525) (lf 221525))) (node (node (lf 31590276779) (lf 11566098436126) (lf 31590276779) (lf 31590276779)) (node (lf 34410426544) (lf 8951424037201978) (lf 34410426544) (lf 34410426544)) (node (lf 65920747) (lf 13491047004196) (lf 65920747) (lf 65920747)) (lf 21917374488))) (node (node (node (lf 19668491) (lf 14594747181102) (lf 19668491) (lf 19668491)) (node (lf 32664020627) (lf 7048854174194728) (lf 32664020627) (lf 32664020627)) (node (lf 54894281) (lf 15972895346736) (lf 54894281) (lf 54894281)) (node (lf 65922747) (lf 8317828309491754) (lf 65922747) (lf 65922747))) (node (node (lf 7612489329617032) (lf 51179596) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16257413657) (lf 14594320924716) (lf 16257413657) (lf 16257413657)) (node (lf 56994457) (lf 13487288907784) (lf 56994457) (lf 56994457)) (node (lf 204081) (lf 16793101958200) (lf 204081) (lf 204081))) (node (node (lf 86569) (lf 12527365811224) (lf 86569) (lf 86569)) (node (lf 5730834862954798110) (lf 7260786921075766) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 120483) (lf 12664263700500) (lf 120483) (lf 120483)) (lf 207203)) (node (node (lf 10562741395806762) (lf 17475986544670) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 60658375) (lf 7895481355115584) (lf 60658375) (lf 60658375)) (node (lf 66969295) (lf 8389845516341284) (lf 66969295) (lf 66969295)) (lf 12803741611038))) (node (node (node (lf 107151) (lf 14594749278262) (lf 107151) (lf 107151)) (node (lf 21173666604068) (lf 13216708067368) (lf 21173666604068) (lf 21173666604068)) (node (lf 11968745254193172) (lf 67223100) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 34290392767) (lf 17616928272432) (lf 34290392767) (lf 34290392767))) (node (node (lf 16530967) (lf 17484854656096) (lf 16530967) (lf 16530967)) (node (lf 8202774043) (lf 27680349228) (lf 8202774043) (lf 8202774043)) (node (lf 113355) (lf 8388192490790920) (lf 113355) (lf 113355)) (node (lf 197951) (lf 34411153468) (lf 197951) (lf 197951))) (node (node (lf 14103628297) (lf 7261195211407384) (lf 14103628297) (lf 14103628297)) (node (lf 34275686063) (lf 8950598866604086) (lf 34275686063) (lf 34275686063)) (node (lf 62245573) (lf 6204153822991396) (lf 62245573) (lf 62245573)) (lf 221561)) (node (node (lf 14914706987) (lf 6768202486936606) (lf 14914706987) (lf 14914706987)) (node (lf 5911824443228325896) (lf 14183087250504) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 67492561) (lf 16791218184230) (lf 67492561) (lf 67492561)) (lf 22591330344)))) (node (node (node (node (lf 10228231) (lf 25812566060) (lf 10228231) (lf 10228231)) (node (lf 8385998717799566) (lf 8950595645378590) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14651005515) (lf 8952252160589908) (lf 14651005515) (lf 14651005515)) (node (lf 32946899156) (lf 6274935689863210) (lf 32946899156) (lf 32946899156))) (node (node (lf 28494080658) (lf 13769707917376) (lf 28494080658) (lf 28494080658)) (node (lf 24878337687) (lf 12805191785516) (lf 24878337687) (lf 24878337687)) (node (lf 111315) (lf 6907425195051016) (lf 111315) (lf 111315)) (node (lf 211225) (lf 17620149510192) (lf 211225) (lf 211225))) (node (node (lf 85667) (lf 6766964731039768) (lf 85667) (lf 85667)) (node (lf 16021037) (lf 7471892081439790) (lf 16021037) (lf 16021037)) (node (lf 49759) (lf 12663458394126) (lf 49759) (lf 49759)) (node (lf 218445) (lf 17623911290942) (lf 218445) (lf 218445))) (node (node (lf 31321318057) (lf 7895888303269912) (lf 31321318057) (lf 31321318057)) (node (lf 17070641) (lf 7261749530628154) (lf 17070641) (lf 17070641)) (node (lf 61197001) (lf 6486178557617188) (lf 61197001) (lf 61197001)) (lf 21917358104))) (node (node (node (lf 9293627408781828) (lf 12530341407790) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 50684591) (lf 12529507522600) (lf 50684591) (lf 50684591)) (node (lf 8389164252632206) (lf 34415134756) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 25854794584120) (lf 15965762910250) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 3361483273) (lf 14595415386184) (lf 3361483273) (lf 3361483273)) (node (lf 16257413687) (lf 24459111468) (lf 16257413687) (lf 16257413687)) (node (lf 25473621) (lf 17615038731272) (lf 25473621) (lf 25473621)) (node (lf 208165) (lf 34406430770) (lf 208165) (lf 208165))) (node (node (lf 5299825683971458054) (lf 17475181238296) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723119) (lf 7473266470984750) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 6485214337452052) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 218455)) (node (node (lf 31455794850) (lf 11566109970462) (lf 31455794850) (lf 31455794850)) (node (lf 104131) (lf 13769685110848) (lf 104131) (lf 104131)) (node (lf 61707947) (lf 16377276037156) (lf 61707947) (lf 61707947)) (lf 15419375140888))) (node (node (node (lf 9505146761122822) (lf 26218131502) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 16655124874386) (lf 12529513294888) (lf 16655124874386) (lf 16655124874386)) (node (lf 59089609) (lf 24717850680) (lf 59089609) (lf 59089609)) (node (lf 51034773564) (lf 16799272327210) (lf 51034773564) (lf 51034773564))) (node (node (lf 15482395) (lf 14596229081166) (lf 15482395) (lf 15482395)) (node (lf 24878338713) (lf 26863505452) (lf 24878338713) (lf 24878338713)) (node (lf 15422343712920) (lf 16373517940744) (lf 15422343712920) (lf 15422343712920)) (node (lf 214325) (lf 17620151607352) (lf 214325) (lf 214325))) (node (node (lf 14103629349) (lf 12527377345560) (lf 14103629349) (lf 14103629349)) (node (lf 25954186911) (lf 8949636793922614) (lf 25954186911) (lf 25954186911)) (node (lf 117349) (lf 34398566420) (lf 117349) (lf 117349)) (lf 209257)) (node (node (lf 8468586027) (lf 7048852832017438) (lf 8468586027) (lf 8468586027)) (node (lf 8106588688450694) (lf 14594330372160) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8953285932850350) (lf 17623904475172) (lf 8953285932850350) (lf 8953285932850350)) (lf 13765814292510))) (node (node (node (lf 107145) (lf 17479217511478) (lf 107145) (lf 107145)) (node (lf 93751) (lf 7261747114709032) (lf 93751) (lf 93751)) (node (lf 8600134121530564) (lf 34421712492) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 9024755801373886) (lf 15966568216624) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 15277104901262) (lf 5921852599843864) (lf 15277104901262) (lf 15277104901262)) (node (lf 5660817894048293914) (lf 17483234322476) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128723) (lf 17623897135112) (lf 128723) (lf 128723)) (node (lf 209815) (lf 32803692604) (lf 209815) (lf 209815))) (node (node (lf 14107824649) (lf 8950045084254232) (lf 14107824649) (lf 14107824649)) (node (lf 34275683999) (lf 17479207786550) (lf 34275683999) (lf 34275683999)) (node (lf 60132005) (lf 7330053738222628) (lf 60132005) (lf 60132005)) (lf 212349)) (node (node (lf 14914706959) (lf 7471889933956126) (lf 14914706959) (lf 14914706959)) (node (lf 31325523593) (lf 8951425916250184) (lf 31325523593) (lf 31325523593)) (node (lf 67490481) (lf 12666679619622) (lf 67490481) (lf 67490481)) (lf 12804414010408))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d4b132a98c3529ed9b2001999e7c684d26504a777d98d710d7cb160d7445f2ba8b8d0d8cb6a0de40077c6994200199a213799b10d7c0560aa433f0919f5d0a0c11209cc24612c400709c80061d599f5001df1a0019f0500ccaf630d400729e99b27c699420a099d62c499720e4984e612827200c8a7a0a099d62c499720919fae149995e14899ce7c499b213f85de7c6994208b83623bc8d6e001845e679833e7e540077c6994208b80060d78d923bd8df229d4b132bb9f150a0ca7a66c9fae149995e14899ce13f82727c6994208b80360a099720e48b1235b8ef20d8cd8236383612c4c45e2fa99e50a0c2467eb852665785226739f1229e99b200c84fe17782727c6994208b8b6a29d837a37d80ea1028ed664899ee361828129ed9ea7eb8032148852a09c99b27c699420ea99ce61380ea7a699221ca81f24e44a7703a99221ca81f21ab48fb0918c2e12e479b3a38e1d117df1a6508aca08b82527e1845d1c9ca8a2a98b8d117c2be65743f72ba8c3500cc0326799f4e67c40330919fa67c699422b282721c999b21d299ce117824613f85266578b060af803235b8ef20fd40337c6994208b803209443f77c6994208b8d8236382760d883b60fd472711782467c6994208b9faa13f852214999ce65780321c999e62b28b060af825235b8ef236082760ed83e20fdc3f67d899711c9dfaa14b852a09c8246612984e0cf99f23099f262b7811230f85da28e89ae2c4890100cc2467c6994200c992a0449f2667c445f0919f1a650845e65c839266c445f66c9f1a65083aa7ce99e90a0cb0a01082810d8c3e217983620d78a7a00282810e0c7b200942736639f1a65082720ac995e0ab852609182e26798b160a9805e0188012612984e12e8a8a30a897617489ba2d242736638272149845e17787260e099727d49fa27c699420e183b6091822e79e879a64a99ee00c8432094992235b80aa3bc8d8e0d74383663827211787260ed9f1a650841267399b20e783811c9c5de14982467c699427e887260a682aa0c68b1e67999ee2b2879a65c860666c99ce0e783da0e0479b0919f1a650822e0e183c62d683623658ed635d825200c9e7a64a4727149824600484b9117c2721499fa90e0c79a1c98d727d9845d09cd98e091995e09c83b67bc83d20f299ee6738b76181838109cd98e09c8ef235b99b21e6df1a650822e0e799f2309879a67a8ad20949f0600d99d62bd88fa30f479b0918c267e69f1a650822e612984e2ba8a760949f062b58aca79e99d6679852e1dd88fa7b7879929dcaea7c6994200d80326759f8e64a4273657998e7eb8d827c6994208b84fe7e7852209c8a7667380027ec825235c8ef636999b21c9845d7ecdf1a7ec99417ebc2467eb9fa212e5fb30e799b17ebdf1a0449f057eac2467e9c4b67e8cc2667c5f9f7c6994208b84fe149995e0ac82757e6c52a04584b97e5cae217285da14a852e0668b137b789762c48b497d3cade7d35f9326a89757d4cabe7d45f8f23e8c457e2c0620a95f8708f9f1a65099b27c184d266799f21498c2679e41d707580257e0caf20995f7f2b982657decf1a3b65f772de8a117dccc7211a4d4f7d68b8d348cd223535f6f2bc82591e7c7761e75f6b01582a17d9cef63695f637a999ed096c23a0965f5f0449f253b1cef2360426308e8afa0984d673b18d657d6cb622d98a1131ccd823bc8da10a5caba00982962ae802631c9f5705c8559346cd8e3468da21185f5367c9f4f3098c357d2cef63645f130f89f1265c5f4707286217c4c3b60fd9f117d0cafa099c23a0995543550847a1209485550d54212394797cfc7762bf87957cecb6a0df5f3708e8ae60965f1b08e9f197ccc0121ec813e26e881d7cbc9aa7caca3a2414e1b3b58e197c9cc2612f44071018371095c23a095425f08e8afe0975f233b58d757c7cb7e0df5f1b67c8afa0995f172da8b8d7c4d9ee7c3cb760de5f0b28c89a62994d533c68d517c1d94266c84ea64a5f0316a857e16b92397bfc24607181ca12f5efb00f8b0609e5ef73098ade30c4e073b88ee63815ef3657998e0ee997122fca4e26c88be2995eef0329ee17baca4e23389a625d5ee70b282b26515ee307081fd7adca527ad5edf20087fa25d5edb2de8379208ccb232b8ab9083c20e009481720889462055ed71dd88fa2bd879d7b4c23a2bf82652dccb722db8a1106bc9ba06b5ecf07180257b2c9ba06c5ec73a59ec33c08e5d7afcf023a55ebb20a884d7adc7aa2205eb332a8cf97abccaa30b84bd7aad95266082d26645ea72dd8381187cd5a3a98f2906dc3720de81ca2de8b7e28441a306d894e068461b1878a0e1865ea32c08b5a2e6420f05881ce0835e9f10c82a97a6c1d20805e97159865e7a4c49e1465e8f127863213c5e8b268858a3205e7f06981aa02585c9270c9c250897c608592f9270de7e51b82124d24913232891227088e97a1c1c20805e837a0859215b96d17a0d2fa15992bd79fc21e086922979ec11212e5e7708b8251) (ReplayFast.packedGroup 6 0x2969e997aadbea0bf9ea97cbc26e1474eff320854f1538efd380df0638059f312c8c81153cf023b7454b152897215354a33268642330549f3428761526c13a05789ae06a549727c89f6188548f23288e9522ca5a67c5487033810537cc6e637c548327d89e67e953570269ec948ccf023fcce5e04988e912ad4824d584aa48c821652694a208494863fbca4e344a00d12ac4aa80844b37b08edd12ac4b205794824d58fee3fc821a52185ba7cb893e26b89ba525948a52781a20209ece03f8026523879204684aa1e1889a30e9e4d527d49e7cb89ae5258a1a26e948a52093562648a4a7ef8e5e3c08e96298889a5235fef02080257f9c4961db5f2f5209356086948612c85ba0578fee3fc81aa7fe81b1528d4824d58a4a5278a1628d8a3a5269496523899208588ca48c94a226e948a1e1889a2389ec629854a3520935628d949a086948612c821648c85ba057949e264948e2858a4a06a81b27ef809a397948a3c0889a3a58a61520c4b25278a5a0709ffe05b82025219fee19686fe52094a22918c4e3278cda3c58f1a3b69f2e48c89a216b8c817cbdf2e5268a3629684b205b8fee3fc89b67e58a657e8c5963205f9729681c207f9eee03d9f4e0695f2f29684b205b81c20809ffe52181fe3fb8ff208792327bb9f4e039802606888da1488119550cc4e67b54932339f2d51fc51a377c5fe3738dd33c08ddd12cc4b25268a3629395424d59492527947e3148dd248c89a222f948a7a28eda3b78f1a3c08f163979d6e5288d0e29a89a6523949628b9f6323287862385d6f3259f5d374c4b25268a36293947e5509356053949252789b629a8d0e5288c961a99f5e3c88ee6374a00a12c949a5248a4e28d89b629a8d0e52895424d5947e3259f5e3c58f1a396949e0789f62047949651ec8ca2618a2a23a4dcb3c68dc912cd5424d5821648c9f9651f8fee3fc947a07881ca0719482009948e056808206989ae26e84b2525948a1e48642127878675b5f97527899251f8c527f98e5e15c8f023b78c8151edfa252895424d5821648c947e053949227c89f67e58f1a372a016196869e51e847e80dcd0a1d96017524949e51f8c5215c9e92146948212686c21885f975278a3a52588ca5238a22264947e3148fee3fc8eda3968c827f988e215887867e589ba5225fa35509356085923251f8c967d78f163c68e5a7f98efa292949e2648a223a48a627e88f223b98dd21a9814e078a00b0729e925205fe72889fbd7e8ca22527899228e949652388ca238884632e554352495425289fd2058816a3fb8ff20095d5b1279d59550dfa25268ff23fb94927eb92321c7949e51f8c527a28eda3c68f16802865a1a88d1255087657ebca360708a5a05589b67a19ee229a874e7eb81e17e8cc9629181c2527947e3149fa248c9fe6336a0163c55fe72969fe57e8ca2252789923258a46296947e31481567a1865a3368f163c68e5a3a48a620709fa2525a03328e9f617e8ca227e85f7b3209f7a372602f7e28ed980ac7a639ccf1a39c893931acc6231a8ab97cac8ce7ca4e0f3848e0d809c11e078549352194924d582120869232808d49a807c9b6804ca4e28d88c629954938049492526601b3c98e4f3b48e4d524ca36296949e51f8c5222f948a26688c63878a66525894e26d88ca7b89232036814a5248a421e9893a39ca0173c68eda7a26013296947e527948615f8c523fb8ff228f899208792320559eee7b880da524a01226b89ba525948a28688962988ea23a98eea32060137d385ca06a5e9331485727a4600f2318a6d802ca465278c523258cd9801ca5a1bc9e99800c6b61d65fff0709fa97fec0827d35ff722e88817fcca5a7fc496325889727fcc6be7a64d5f3848d5d7fbc6e27a65feb03d81b17f9c65a1a8820603594797f8c51a7f7cee63744d473b98d457f6cbae21d5fd729586da33d8a0e0805fd329586da7a15fcf3298ca22ae5fcb2958caa1bc8d017f1c0da21e4907233890523fc8ce23f5fc33a98ea17efc11e04e9496232897e23a5fbb326863a3305fb71279d697ecc56e1465faf06c80467d35fa325f88ca23a88e20479fa17eaca5a1b29fa705b82017e8c88a29681c207889ee5238786224948a52480da1ea88797bbc16a7bb5f9f28d81e1375ce123755f9b193984d675d9d63975f9706a815205680257e3ce927e2cf1a3c55f872918c5a19d8cd97d9c1d22969e9a188816205b84b97d8c13a0785f5f2918c5a1a98cd97d4cc5a19d99ed7d3c12e0095f131ea881d7c1cf023bf4e633988cc23b98f057bcc49e13c5edf3979ebf3c08e2567dcee639859f31b8816e7a659ef2918c966138cda679cefe675cf023c7599f7af8efd356cea6356595f3a88ea63ba592b0578c6e154584f3258cc1612c1567a64e1f2939f09094c0360944df726a8a3a2404d831069f0d2c9c0763608ef23494b232c98b2225d4df332a8d9731b8cf5364c23e2c99f89363cb6a2b68b8d352cea63524d871118d772dd837f090837d35bca9a)) (q (ReplayFast.packedGroup 6 0x3ba8b81808cc963138cd57bec6162845edf7d7a02e7a255bb2a68c314e4dede2384c6b81a88e12dccc6a33c48732dc887220d5263162a02123ac7a621840075699392001888a38795ae28988ea498849238795ae56d898a28da00e22f8d065689efa56e416705c81657bedefa3138c963969ec267d9f8a3b78f062e0ccd631e8cba2e48b2a2e08c0d7beca2a7be88e14e4c00622288ea49895b212495a6226889256895aa02793920415ec73258cb9559dec623853930369565001c0062319391212c786239884a826ce3a39960973729e91806c86a8068cdd4e4d26256c82164e4800640f904281fdeee81f609304381fd81fc0ee3a89ee181bcc4e816cc96336604f2539ee17f6ca3a2408906311caf61e54007498800616895b5001d26200195b631180064988e1e7f65ff712c88e17bec7865694c4738795ae2628a2a5239ec23b78a3629b8c823138d0656e4c3b3118a8a30e5ee728d8a65001d26240f904256c80067b993920709eee81f89967c340077be926256c903e410811e08580064e45fdb04995ad29dde7629d846d7bed5b27be95ae7b99392410903e7d5deee070a0797cbc4760415efb56c92622659efa7c3ca1a2989ec65235efb06092617b9c21649840070709eee76f80260018a7f058811917cc5f23a0400f0038a7d7a7cc9e3365e8f2b887953c6c2861564f030a39f553bdc82a217404f05c804e25d416705980253bcc84a2178e4238b4ee726ba06d3b8ca22813420f296820d06dc24206d4ed726ea0593b4cc5a7cb4ecf1599e8d3afc8aa7f64eaf2949ff5094cad60944ea70909f0d3a3c2c67b94e130b59ef91e2c23e7a7427b08c827909dc23209d436708d83650dac2360da47731dc878923bc8ca23b48632908861238c8ca2384a6328f8a61336ca4633641f729281f5337ca463374cd72918cd5339ca46339486f290886d21aca4221a485f290885d219ca422194deb3848de9371ce1237149e33a989e139fcea639f4d2b3b58d29385cef63854d733bd8d7138eced238e4d9f3b48d9d39dcee639d4e8b3b98ee136fcee636f4e7b3c08e7938ccf0238c4dbb3c08db93a0cf1a3a04ddb3c68dd937fcdfe3b34e8737f8ebd395cdfe3954e2337f8e2135ace8e35a4d3b3a38d3934bce8e34b4def3bc8ded34dcef234d4a7f3ab8a7d278ce8a2784e833a089e139ece86278493b39e893939dce7624e4e7f39f893909fcb0608c827d823c6060dc608b070a0470558201338ca463385e8b3149e897dac9ba8114df72338df50d7c23e0d75f2708f9f69360c2423605eef2969eed7b8ca5a7b85f1b0919f257b6c2427b65eb32959eb17abc2467ab5ea70909ea5046c8da04642a708f82a50aac23e0aa4373090837129bca4e29b4a672938a650a8c23e0a8429f08f829d0a6c23e0a6490b2338909240c8ce24048371df88351e4c7761e447971dd879521eca5221e4a732938a711efc77a1ef437709083750dec2420de487f294887d21dca5221d48832948881221ca522214d032958d0133cca5633c4cfb2958cf9650df1a65044bf09184bd130c24613044bb09184b912dc24612d5e7b0919e79082ca5a08241ff29681fd080ca5a0804cf72958cf533fca5633f5f3b0909f397c7c2427c760870099f4e48cc15206948eb48c88e9803ca368034a6b28d8a4e26c8a6948cd26212a923256d5f0b28d88bd48cc9a216c8a3629388be23195a27c28b2e56b88ca28a8c8e48c8edd820c65a7a1ca5a7a15dbf2969eee03980260589ee1668c7aa22b881d633c01204f55670859391520c0d607486ea081ca5a08148eb17688e93fce02e3204e5f2958e5d23ac4aa49895b656c903e41099a26338d1629588ea56b82164e481c27bba0793a8c16200948eb2958a2216c899628f88ca08588ea4e48ff22988ea23a98eea3208c5255986fe52058cf56d84aa16c98ce634903e41082164e481c27bb88c276f8ff223aa07f81e95ad66aca223258c4e8134ff327b9fc6569889256a48eb08593920708a2226588ea56e8ff23c08ede3208c525598e5f05b86fe7a148eb2888c4e3208ede0788f020478e5e23a59a312a926256d85b256c95a22cb806e08593922969eee02999aa6698bfa668889a569607b28e81e281dc136009607329487aa25d606f06a81b204c9fed81ac78220460671ff897538fcf0e3a98e3d818ce6a3c35ebf1e99eba1fb9ebe38c605f09b9c25350ce5e24d8f02350818d816c8c202681a625b881d813c99281360571538cc1814caea306604f3bf8cc1381ce061d1604b383874538acee638a6047055809a069604322395d93c5cf1a2918f16336603f3278a461a38c5a336600f293a00d7f1ca5a1ea88ae7f1603b161a0233148c89365ca5a1bf8d95239c8ca2394d1f2938a69003c00e3a38d1d805c09a230810537cca5637c600b3128c5225d815e5595ffb069815e1725fdb1ea9fd97efc81225b81a539acea639a4e433c68e410d8c2420d85f2f1a89f2d612c6f229598497e9ca5a6125e9b) (ReplayFast.packedGroup 6 0x4ff616f325947685c611b7b4834d34fc3860e8839e7204c870e483967404913070a16d1f5c99287c47cf23287ce3968e6e7b08e723488ede06387d632148ef03781051f3c8ca24488ee1f3818e34f8d2239c8eee84647cf1f387e2880ce723b68c8587fdfde3c8a03d87edf8e29861f7053814a48a61f326189a24cf61ef289948d87aca1a5235ef318f9ef1878d3422659839875d3aa872c21649e423708d8386094619b0e4839e7165fe36f09fe27894f173c58a61854cb2a0d35843286a0cd51de19a170811e16d85620779842854a1da3fb9475854c5c2610874e1d2a19a16d856285461af261a187289a0cd854c1ca04f811207786ba30e810a7fc88da047a152861862a64281b5861cc3a1ae865a324860e86ba1b28758a2e51d8d1e29b897a03ba1ba86195fd86bca2a261a0ce7899d527328c4e314838a5605843170813e0429ff204481de86681ca04785b615886223248c3a610a1528728a2a3fba1ad872e1d628ba1ca5c495fe4d186562e19e8a1538cc9872e1e286d8fee87261e37b786a68789271875d6f24c79ede6076153854944228ba1dd854ca2a87548e71e188e5610e1da610a152519922a4ea898a195a0aa879e062613615330ea1e68768216854898a82a8e5a67d9f8a3c19d6e330865655f61e74af927a1a9a1e31959dd1877d22251a93de4e886567a2854e61361db28a8a2e60661d78738c4e31493e9873c986833547719686be873a1d251d934a5c5984651b898a875547725f94764d492be48aa1d782c9d6d51dc97e08594764f98c96316a0aa6758cd9874d34260e821651961cf86ba1b2872899287061cb4cf983e5c29462871cc967b761c3870821686f9345870d46a86fcc9686ecff233661b74ad82164f761b33138c525c461af261a1ae8338c4e314a1a208593e986bc986867a0cd86adfc229861a7320995f6578a61868cc4e31492c1867cc4e3149719866c5c21b0a13e865c11204f619332aa13e33d8c2b30a9e79863cc2679e618b1889eda18661871959d0a7229a4e86183c25a46187195898628a948e39b99f63718f0613e83a233258436109352582982a28a898a82a86562e199f63c18cc985fc6562e19e15851c8b229b5fe31349d895aec5620a0a1467f8898a5ae81c285f614730ea1455aedfe228aa0aa39699f67e28f06528977a5ae9d6e50161832df837585fc5620a08c3a8519fe22628a2a82a8e5a67d9f8a3c194a25de96ba3168cda75b865a85b9405375cdd63cb617b261a17728aa0cd85ccc4e04785c2158a1664b59e8a7b78eda4ff9f8a336865a85bc20285ac16204f6167855a03e7e28db5858e1624d197125db9e8a8558dc63bb61632618a2a833948e31499f65afa15f3c194a1370ce6a370615b1a39e91855c6427bc61533fb9839853e02e80f570f5da970e4d061474b78642851614b3bf94a17f8d76a5c3d70e610a03e1a3814a1278c5a7f88f21851d2be1279d797d2df4a369614302885be0579ec984fc1ca569613b1e7880d84dcbb233f4f173c58e9184ccd0a49f484b260884984bcc9e1a58cd984ac4ce17f61271df8a11848c6c2847cbb27ac611b1f28c85845cbae21d61132518875831cbae33f609b1e19dd956bcc4e32055a732a8621568c6ce7f38cf535fce2235f496726d95a522fcaee1e5400700195a204e800625995a228c89b624089062bd88be83155ab1ef8975569ca3634755a356b896628d95a6260a11256855a7001896626d8a3629995a622c95a9569c00625989b628d8a6622295ae569a09a1e188be568609b2899eba82688e1844c8be25944b312c8c797f6cc9a3a04e770539d6e3168e763c8503f17f8deb37a8f11357cd5e3bb4c233088c35259d03e2598006410c13a26b9fd940fc006026896600189ae04e903e410a0e783981a5843c572320610b32a8d01841c96a20761031ea887583fc09a06860fb2eb8cf183dc82a3a060f31e98ef580ec0d2009478b015878956ccb2e80e496725995a256c95ae286897e569956722687865598a6183bdec223860eb02581a1838deee7d360df316a059836cafe1e7600b0559ee1259c00656c809a25955b725c81b13a7ce4e3a749672598b4600189ba56b95b6222a0e1668c15606c55b756995ae00189ba20787aa56d95aa224a0dd259c4aa56b8a1a25f95a6259a0da7b08ede56d800626e897e837859e2248c8e56a8b2a66849672308a1a25f95b600189ba06881a6158895a259896e802881232087827fd60e7056a085838e0de56d5f970559f95837ca1a25f80062989f0e3a6811e3a281a6068895a259896e158a00a32060db047948d835c6fe08060d31688c8156eca8256e60cf67c948d832c18632060c71e58901830cc2e79e60bf8188cb982eca460528c5a39f8f2a33560b72ec8d0182ccf1e7b0948d2d4c972080400f2d4800d82bc8522758cb982aca2a049948d829c6f2828ccaa33d609f26581267c3606b24d8c8138ec9d6335493b7ae8e3a24e4b833138c9639d8e7e3c88f06))) (q (q (ReplayFast.packedGroup 6 0x3fb87d64cba13230e87ca791a16e3128c528688cfe4a88cf62db8ca212d837e85c9d8985bca1a15885c2852a1b6497613384c87ca85b61b71959e2584ccc3a1f291ce4cb8a1a00385c23fb87d624485b615887565ae9496126a1b68568c823b78dba7b09f06238a13249a865674284ee0e8a22184cc8463338cba1958c9684c61b72988e9a3a28c82856cd0a86847cb473932e286800e1708fee1f585b615887ca1af86c28568126085948e5dba1c24fa615b1f286c2196800e4cb85c23fb87d647385b6158a1a2610a15a86f92c1856c5623208eda37286c21af874e196a1b648b814e30e851a1359e251f2c74e19691ce4cb8a1a00385c23fb87d624485b6158a15a1f2a1a2883a1be4b8620f868a1491f2c5b62448fee473800e17087d64cb874e856865a1b687ca7de92a1877caa630f5f7b30e8c571909e251f2ca1a1588c5231587ca6104c57314a14a48347cb3148a1a2328a3e158814e3159f7a14684d6136a1de39c8c5e28685628838eea7f087ca6e183327836163027a1611f2c7822ca87ca4b2809e205888a298620f3148c81877cc528775f7b3149f79315cc527de8c55877ceda32061c37b08ede7a2615b0498c3a6b2576f31398414cbc5c23fb800e47385b64cb87d6158976e1b086da883576f158a1b2870865a288a14a856976d870e1b286dc65a158a1bd856c6be8705d8780f8dd6856532f4738a220038c3a1708fee1f5891216d8562761a1b63148c823b68eea7e29fc2298888a88396ba27ba1de488931e75b889222693464cba2124c261df2228a220859442224889a5149432877a2131eaa115883e1b63148a221f5a20e085a211761ca220709e8648a8206078816a761a21288b86426ae818203999c188bd1264488025884d2b64b5a1d3314a1495c3d22a4a6deee009400f00385b617091d647685624a6a1d27bb8ea25c361d347591da88f529b00385c23fba1d148ac1ce0588201003c5c2244800e4a6a21230ea22e48a85c24c985b64af848a49e86562e19d0a7859f826e084da0e19d7a72286061d99dd234286a64d4622f3e18f8e88f621330e9aba19592794a6c9120038c3a47385b60499aba195929a7fc86be88c96ba05a9d8752584ba091976b2ac80254a6c2164ea400f24485c216d8c3a00381268849aba1959599003c5624af92de00386424a6874e789529b07092de4af849e0819d861a180d64a651cf3fb891217091ce4d2983a0498c3a6ae865658051cf3fb85c216d87d65da91ce474a22e88f970a31485625d9a16a6054ea33a89fd188bcfee16d976a5c285c2244946288ba23a5d9622f5c28c521f585625ae8a16605a22a57d4d7f35f87715dac5b62448fee88b8c3a0499aba5da865655e623f7fca23288dc16a009576b314a22e04985c23fb87d624485625daa0ce28596b95daca2a5da4a7f0738a7d88bc5c23fb87d624485b64ae8c5288b92da88fa236489623f4b6a23a4ae5ccf0e19ccd88ec1be1908c9a7f5623707085620788a168525d877a19d86058827188bc5c23fb87d624496ba285a22d88cc1627fc622f170932216d92ba314856249da22b195a2272e1a223320854e3335ef319595f5370d48e3709ef1887cb36886c076885cd2e3ae496332a896233d61f73908892219c82a219615705a8ea180ac0d60815fd7127868a3778c557a4c98626693093e2cd0e3e259f31b480d60824f8b2d48d1e3e0c94a2539fd52d4c9f627c86da2d48de71b68cf5356ca4280a4ccb1e18c5f67c88e1315c14e7a4412b071812320d8a1102bc1c6078400f232a1f63e28f824b7922a12781be1a28a4a28a8c9a19085fe3788de63768dbe7f78d5a2788efa85584ee144851a07d8cca04a81223158c5e02b80422b4800d884c6426ae616f122876585aca2e852616728da15f07081e15aec1ca07854774f2920a19081266ae49133fba16a244947617085b61f5a16685b96ba4f2920a28aa15e82a56bb16d85c251d891285aa16685b87d6047a2125ad92ba28a8c9a190a0aa67d8f065ae8cc9884ca1a52399f63c18a1a52882164a8616f86d9709859c5c224487d685a8c3a16d94760a0811e1588c52884a2168598a2285282164b561675d9a16685b6217158a2057a4c68a7a4621331487d6881a20f51893fe882ca22852615f67da15d881cc5285e617317d9cc9329c3720df84263298d0113cd48e37084f1859d76612797095dae17a85297655aed57a2e196f5244c91217085b65da96ba4af93e60858fee5c5576b51d85c2047856285c976a4b78a2a262948e39b8dc685a9406085a1663fbca363fb6173127a17187ccb86331617330e85b651d828285bc64275e616b24485c25aee16a7f4491351d85c216d89125ae61632d188c220556bb8588c965ae61678559771858d77a32696b9244d47604785c216d85628588c4e85ea16e24489a285992b5244c562047a162313a17a3258c828598eda7e28cda196869a24493dd85bc5620478c4e85e8c9651d85c216d96b24b5a16e0709ede) (ReplayFast.packedGroup 6 0x3c39fc24608fee47451831dd9bca2648a62222a322460889a468636728a8c9a398a36325f898626091ea7c291918d7c97e8d6ca2a398ce62523635704787766f2906240e8c9a1908a2a3308f0e39a948e261907182bca2e82b55a707286c256963536f2a34f2ac8a8e3105bcb28e9bc98d2cf1e8d1df0661363431a6a06d28cc9a628c88fd8cfc7768cecab22a389a628ca3318cdc7762ac8a8e26ba33330d88fd8cbccb62845d7789e9ab21329a8523dc8f625d592f230a3213a3d92e75d8e8e6b882de658481b1dd877a26e88198cacbe603f992e714460b1828a11733dcce6d05d6329588d21de8c6e75863278c9889222691798c9d19a22591716f2c9ae6f263231dd877a02689ba204631f22e9d9d8c6c88e826629f26ea29d767c77e1dea11575dd92e6649b2a0ae9be90cac32a7cd5d6305789756d8c2163e35b4b6d29d626d884d27675d6313284c66df5b4b6d29d621379d758c1c6ba1d9614f452878645560bf46d91961e191e17c3c97e2985a9f28aa0be5234cbf32f89ca33358972649f0d624cb766a75263268a14e498586f1a9869a558586362d8759616d86261b98960e7985961bc38a61b586362a98620e4989162dc3621ae9f3961ee30661e839e0ea98b561ed8620e9987962ecaee1e7588362098ee0e798b98c5d7ce2e597b1062c18a48f590364098ee0ea9881384c246090862908cc23238463132a583798c3c21249251ff08791fd8c2c2420df8aaa009586f0e1986d8c1d8de62a83a261b63032a182598bfc21a4ae62fb08792018bdc21208692758bcc5321c562ef14c8b160a743372b9833609662df0c7a2dd8bacd2e35e4daf2c782a5119cdae11962e72c582a58b4e2d250962e31a696a18b7cb162d5c04a0a943672d5836562bcb1e0a7588b01582995cdc6aa5cd4b8b2d38b89621c04a0a658732c582a1614d88661c98520b8988961cc2ca0ac9871621d86262b82be62145f34d694b2085923517bc5ee17c62db1a0867619a93c98b5c6a61a393ed8b0c03e8b062d31a297358b3cb1e0a8446336984618b2cb022cd54b701083fa8b054a752994b61a69359534d4d24d8868253962c706280718b0cb0a09e62bf02a9b3d790cd2a36a58c709e98a32cd8e8636258672c79f250fbc3ee63198a20b89865145c4e21399b810fbc3ee62b82ea61843ef0b682f661c43bf0ef9d1671583ee75343db6d99dc20b89ce90efc3be79083c672543bf0ef83da7314513145893614462bb105837979dc02a79d5f4b018805621e5b3f2d683c61189f4a0d94c730108c716a7c4260de4c732c183ce1188c7209e4e2301d8e2234c5a7f69f9a9e13a9b3d69fc4d61349a7d8adc6d280a62b32e58cdd8abc7a622588618aac21608692f18a9c9b606a62a311f87598a7c09a3b581a62cf896e1e788118a6c98e2258a61043c10e0096297263a2932888a61839c16e1b28209245cf263ca8e4e7f0885e2458a61241c13a28e89ae24089062bd8796026a0e5201cae22018795734c56a15b924d718c59e15c85a248e5c3f70f934a15b971570fc57216892b9102c40a0de5bdb2cb84a96f2c13a2405953090823e0919bda7189bca0f29c3d64bd9520b882ca0be992d654dcd20bb82be6545cd37349935714dc5271f9b760e19cfd714dc520e2839e6c05c536ca8392714628f12587658a2c2be0b29b196c7dc4a6c7839273c62878a1a28a6e283a66da628b0e783a277362876c79d120ea9cf18a0c2be0b29b1d78fd02e1279035746c00e1745c9b1279599371ce6e37184f96c2db0a6ee838e6cd5b8f7269d1a0e1838e6e39f8278f627f6578c89734c2d66b45bdb73483be0f89bd9734dcd20ee9bf589edd666d384e66a9478b2c7878989dca322698d1d7a7cc4e7a762732878a6189bca922ad8c3589aca8e2ac8c35899c89a29846b32ca86b1898ca3a23f625f2eb88ba305625b28e96b9895c8b638762533c7a24f7c18cb9892cc260fd624727c89f618962432308b4620762373258c8280b8cd588bcb6620d621326a881d1f4c7d239c620f0de8b762da8c116a3d9660609a8d830c6268308619870dece81e61b748aa2360826173033802585bc8aa2eb8c153a8deee3a861331b0876576fc0da762ddbe0415477027881d4cbc09e04151cf1af876537bcc9e3c54ca30d38b6f0219ecd244c10623087911f2c1d208146b3253896e20644f71ee80d221e400f32885c23fb800e1f5932e4738b6e1f2891230e81266b085de1588216286948e7b08ede39b8dc65db871e0ab96ba6ae949612684f67a286b237b8da26b287566a6839e11b4ca3003932e2db812647385c23fb87d6286948e7b08ede1f2891216d8c3a7a287d628681265238e6e34885620859ec2328818e01a8ede51d9e86253896e8278c8e2228b2a1f9881e6ae86425a94ca3050814a7a194752dbd1ce4cb800e1708fee1f585b6158a1322db8a1a3288c523208ede7c19d8a34292e2613a15b195925d762ca1a8744ca34a8a15a8524b6f16d85c2473800e)) (q (ReplayFast.packedGroup 6 0x2eb9e666b288920499451248c5a2248949237da25a1e393ca2648a1e85294a23088c4a3138f0e4fa9fc283ea27222493d9248c5a274693de0498c3a6ac475f1d782164b588ce26a949237da25a1dd878e2648a1e28f8c36568a4a64ce8c4e325a44a4b4882a2248a623c58e9207c81ea3908e8224888614ceca1e92b933a86acf0e224a1a9929cc662ada0714b5e4b623084962648a1e30ea4ba929a44a92f92d5912e44a52864bf3258c4e28fa47e49781be92f64a72878a3e4b89346929a4ad92fc69a2108f1e81b64bb1b38d0a31b8cfe1da8b9e2eb85b60df82566f09e667549cca224838649b5b8f1a49b8d92dc496908a4a28008c3a15882562648a1e28fa4b63138c9686fa36a32081ea1958ede210927192dd25249fa4b309386566e0475f1d7949237da25a1e3821692ad2a22648a1e5288c363088efa3c38c1e7e29fc289c88924aca0fa8d092c183ecd0a83e475f2648a1e28f875e08592b692a92a11d7dd1a125875e08592c2868a47e49664af52892e1568cc662ad8a9a34295a192ad4a2929c1be32688ca3be8f0e3a09fc239aa27220e88e1928cd0a37c649f7b1938d926e4861918deb0d68de9921cc9a921649749f92e24a7a4932e18646326835a37a8cbd923ca5634286c232a9eb22848b9e2eb883533ec9f234286c233ea2462ec8ea5922cd0a1b0876137acdea18060cb832948d527c6ce5276487191a1f1920cb3e30488322e3647f2648a1e7b18efa3c19f8a3a2a06e320865a15887597b1cb867b163b32e1a3b1828c6c2828475f34286c21d7647b8389f6991ddeee81d63878e19e8591cc0da7b8646f1b680da081646b03a8759919e1427fe64633258f15917ce9a3a28c69916c94a82863c36f28a3a26ba3c28cd8af630d8ab62414c6b314a10d210df067b08a2e26188e22108c69333cb86333645723389aa81cc16681c64533c7a44f7c194a1912cefa1a69f8a81b4cbb28b94a1210c84232e6447047a3c9910cc2230d84a6188643f7cf89098f2c09a26ea3ca821643b222a3e990dc57286b643326ba3c190bc6c68a8642b1eca3e9909c08a207642316d848a800641f1538c7d906c73a1d09d020409df58e0c67219996bd8b6e2da8e09409905c64e3304e031d18e0232f5f1326c88a67c464131538cb9903cbb21be8445760c8b22ed8a66251888175cc13e0785a336929a1a0e49a31719dc667249d8217a9dcd719dd7272085e27195d7317d85e675c640b1de88d225d412b23681295dac2465da84bd48cc9ae04c92317fdc9867fd640760f821a51a63ef86f983d87bc0ce0a4a3ed79fc94a25c8c6e79f5cbf7ee97456c2db0a87b83a20e19cbd87bdd460e59c55371cdc687b64032a18a962d25d2705481196c8dcf66c883aa74963ff05680657fec9ba0269ffa83f63fb2f89f820d548ef12188ba23b63f754095323138cc98fcc24608f855573bdcee1ce87427435cef73b873e7695cdf737873a1cc874273c5cdf8fc9cde1cf9d8d8fcc7361ca9cd98fbc7b2019518302691822066383199a3818fac81e204a3e72b8879d8f8c6ee2eca1098f7c9ba06981aa02885c9861c98632053933c78dd217f4c6b2328a2639e47eb4e487e901fc9868618c820478ede0699ec225b8c6901ec07a000807d31fcc7e2468c8d67bcc4e28b864e67b63db7e2a3798f5d6e288e97417fddff63235fdb06f9fd98f4c15e02585be06c46b326188e232387821ac5a9f2619a9d3c6c6fa31b815e16f8f198f3cfa63ea80258f2c15a02381a5332c99a33263c726d8a3603f8a658f0c13a7ca63bf19a863a8ea63bb1ba9e99877ca8687763b7313868267b4ff32618c4e1a0a3aa81b873a3fc63b328b89922988e967c18e3282b63af2269216222889248780de2ed9eb5318cc6e31884b98eacc4e28999ed8e9e02685e4ccb28b8cc98e8c9a2049a1858e7c37e110639b28b87867eea39781888e18e4c16e1bd9e854cbc8c24cb638f22d8a66251894e21ea38b28281fd239ca26239638705a810a0096383197866a4fa611b2d1809e846a16131cc2ca31c6237313a2355dbc9925db5fd706f9fd58b5c6768b549631bc8961321c38632161e31f5a1e1835ca368515f0f2869f0d7e1cc967e1440b2dd84097a4c9a27a460ab05ba0d53afc98a82a42532958ebd08bc22e094440709084058dfc1567fc637b327866a8ddcc4e336637322087ba0095f932339f918dbc8961e9885d21cc872284636b3138efe6134ef320a8ef18d9c1d207f63630559fee06c63571dd8ab22a38a3a8cc617f20aa2ad80ac1c280a500b070a2b5333dcae74d838a77d43db2a38a9e00682660f6809683a848a0d18cce80082aa1ae87590f6ca8e0998aaa2e387766f28ab231091820f6907246b901e0938b866ee43db2a38ab231084962a38aaa2e383da12aa17e40243db2a3826616783d9460ca9e2a3992e2d24ccf8d5811e1dd9bca1959182449a36228a948e67d8f063338b86445518304787766f2a366476918228b91a1460c7766f294a2) (ReplayFast.packedGroup 6 0x39181f624c886d82cca524b681ca1ada42249292760958b86195824e6de9b822baa441294ca2e912475f013875e88a804e294875d348cb861958cbd294ca2e05189a2125a0b21aea2a21588d225c68a5255e4d231aea2a2158a28e1258a2e268811e9088d22313a17a85a8a5257d616b8daa2361958b92419906a87080ce39bc2921114d2328b89a2047953285a983e30e948e39b9ec23488ede0638c7e01a806e2ca82fa0bb98066cd88c2097881585ad53247b91f287080ce0a4960609584462e186560938bc66de60b3268a0b25c69626168a16d82cc9a2800a422158a0b285aa16f1aa8de985ae36a195955582cd69a54c96060958656093844e6c649e75dd976682ca06d1d7ca2e1d78d0a125a28e80d86d65ad8642279475f047875d828d6b6912971960dd8361a686aa59058375dd86925a64deb313a1bd1d7c75e190a16d279c65a1b396b655e962606f8c9a37a94a11d7ca2e05189a229285a28da977627981be8528c9a52889263be8f0e3a08d4a20a818e60d806a23b404f1d7804e828922685aa25e88a9471897ca2e7a28ede7c19ec64e9616b500858a2688c5285a60a3013875e82892d588acd0a1b0a28d889c8ba21f61c728e949290f610f2ba8c31828e0a2843a1c64d3610f13f8d0a84361c713f9c3e31486a686fa25a1f5610f125a25a746876d828c58a07284fe8438d0a82889569238a3a746a1ab30e9dc5843e1c61628c528e8a25a60f48332eb88317d2dc8e716839e6c352d788ea16e4b5945788e92d94b5c58a2688c5228ba23a8899595013c75e01392d64f8545328e8a114b5d22616892d6500a4a251c8c4e8e8a25a51852d716889a228b8642528a14a8da8efa3c38c4a24b94723908e6a1b38d0a3af8cfe5188b922eb945251594362238ef5013c75e01392d64ae5ef312587594b5ca2e29292d64d386ce3428c6e9288cfe33da1364b68bae324929606f94a24cc86923be882a63d8e814b5ca2e91292da28b8496800a25a49d85621f58a53195a369013c75e013a10d27acbb6037887d279c1be5a686924b5403323389aa5248df69298031016d7462cb94dd013c49628b89a280d8a5201385a286a85a2125a03628b89a2292977660191f247b81be32694a28528efa3c38f062498e8239a8e8a209882a3af8c7e60d983e2ca8b2e22ea1c254c9f4a02185b60d4404f125a0361ad96ba908a002896876627989ea525825615889be09184a2149852e14aa40a25d8026016804e0418bfa3a3a3f65484a5328b89a27bc85a2294a1ab912a36a85bc6565654a531688a2e2688a4a5dd91f247b81be32694a285281663be8f0e31289263a08e6a20a8ebe60d983e29487aa7e45ef328b89a2908a00289682561588c3a84c8c4e8daa3a27bc6133581a4b254c545326a949237d878e8d59451843ca2e2688a4a168849655e86562e1a36a8888cbe5c68c4a2498efa3c18d0a3a2a0a231f96b62ca81be3268e8220aa25e5c153fb3c3892627852d73268a2e581a49a5a652d30a380252dcc9263204b3f209882a09497051d7c75e3148b3e2dc85722648a1e88a92012dccb721628c522648a1e8e8a14a7a28eea7f0a27222693f289694312dcc8c2125858a31489922878b728e8a22a4e84b7389692d52cfc75e0858b3e31489922878b7289c889a499857288a4b7331489923a68e8a8434b3f23084963148992287a45e89c889231a8eda7e29d6e88e85722cfa22a49f4b3f34293fa84c92d120cc25285b8a0620c8b3e2dc5eb31b09eb182bc8927ae52d72648a1e7a28eda3b78eea7e29f067f0a27222492d64fea0ae80fa49d82bd40a92193ad4fecd0a2eb8252920a16d4b5d3fa921939d4a3df8a75b475f2648a1e1d7928e4b59216226933a29892223a58a3a7c196ba480a48648352d74a3875e2648a1e81492d6125a03682b889a2988e967c194a2927940982bd3f250f8642168a36980dc6ce80d52d71ad84965aea422896a0021d994964b585262228bfa03fa09e0958e8e4dd60532648a1e4f485a2226933a29893de3a58e9a2338a3a7c18e8a5288c824f28c4e072a48e4fa528f1d7821686aa47e28e899228784965ae928e2268a623a58e327c1a0ae5288b86497528f2648a1e3da92ca528a44a3c393167f08d0a4a3a272514888a2b7a05191fc9922878c3a91f889a4ce8a623a58e327c1a0ae2e1927191fc4964a39316313a47e499528f1b38d0a31ba4a2791a1364b286924a361ab2648a1e4aa889a2988e967c1933a4ad8a3a5ae94a24a8533b264892328795651d7c75e248920a487922e1258c4e91f9201487c99228786ce3428c6e9288cfe4838bae528a1aa48749231d789224ce88ce28e89aa5248df61dd878e51496ba2648a1e30da4a61689a9a313a36a852a0fb195938d6a6ca1e502945e568e1aa52854535688c354cec8c24b5c4962648a1e30e92d6168933a51aa36a19593a14cec5a28e881263af89363139ab26a68e6e7b085b63488ede4e0818e0be8c7d4b5cc3a1b38d0a31b8cfe)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c3460d78355279d74229497fd20cc9e69288c3a20c804e28b93da047990615885ba4948b3e90d8c528735907771a48a52785722cf49e79288c3a20c804e64299064f6811e6b2856217085ba06681928679ac6680a17a196874a54889e675482c61aea48e70e5acb789876e771848e09584de6f053db013a4a230e88326b29fda1709aca78982564f65ac71d99e461209ac57f6de261389dc520ce4a2013a34616e85c21588d0a8678832047a17a24cd52224c95f56b1e4425c6869e5a648338d1874e01388327f6824216e8d0a867a4a230e85c21588d0a28b825684c8c966b18b8641a95f6332a3ca5725ac76b1a1be2fba29e4b84833928804e8d185ba342a43e279811e20c64ab29281be326884190dd76688e97098d1cd0a8d19ef219687521ae86b6867a4a228b804e92a811e90da06e3c78f227b08e8a7f7a16e5a2970a05385723b4851e37a8c7e54892e209a8b2a028835190de19e60fa4365c664ab9288c3a0138a2e83aa0fe09592e284c8dea718859e2e184a98d1cd0a9288c3a28b9ef219689e692a97665dd898681b8dea3c784e28d164ab06f8c9a52886423be9da2376a129279ca2e279898660f8a525d949e72798c9a9128642398983d929c7861e49e59319c55a1528c6612f64a38f0804d8cdca3a8cd8905927c1c6130649b2a18a8a32d649704484bd515ca3a24294925158795923c29a0a7805e2c85d477859d460e79bb9920c9a2051818d91fc7b27e4645b0e79bbd910c6aa1a9962590fe43e1a6868a5c6643f5dd86a65ad63af34386c29168d1d868c62618a86b679e619311c875985bc98652361230728caa18960fb0768a11323ce8a32360b3537893256552d3253894a155a3f24b44b132a18b11718cc9671860a34d187864c560533148c4e53360373268c965395fdb89196b96b1c2566b19e1613a9bb9357c9a20518c8235781f5718e25281b5a9b2508a11515caea2bb8909013c1e63fb804d20fca4a7f6483320c883d4b8c98626697f520ce3c230e883215885c209592e23429aca78993db13a9bc14b8cc3a88e92e284c4833125876e83a8d0a0958c3a88e857220c92e35d986a64b5c98637a483f8f08c3a2cf85ba057949e90ba0ea06a983625e825684c8a5220f8de92cfca2e29296b6828970a06f8c9a52888ca2618efa3c38e8239a8b3e23887865b9483f16794dd20cd60654c824e1679b65013c04e1d7883220f4ce320a88922e589163384eff1ec881d20cc8323bf92d613f925248b857266a865648052d73bf92e2047858a31492d54b8c4fe4949e8a3b793ae487df063484eff2648a1e3bf920e481cc5215ca1493eacb6a0dd4eff1628c522648a1e8529e8a3b79f06348938d20cc11e20c920a3bfa4a24b8922d3bfd20e487922e313899228794a23be8f0e7e29fc284ba2728eb920520cc8323bf8c4e168a3a23ea52e31258c4e80085624b5e17a3eacc4e26499aa88d8c821958b923ba9fc289c888a22688924e881ca4e5939e3e78f9a7ad80d281e4eff047849688a93ea800a422158938224c93ad20cc8323258c4e2648a1e168a14a83e8ee120cc99228788323bf93ca168a1493bfc4962878992168a14a80d940920cc99228784963bf93ea3e98faa4f2a05234294a220c8f0e4f69fc24ac4eff12589362648a1e047a0363fa8fe650285a21908c9a5289a9a8d78f0e22e946a352a1c206380d201a810520fd22620f9e8a3b79f0634893a520fd3e220f811e1ada4227bc937a15889324e9483f489940228b93e2047849626885a285294a219089363138f0e3c194723528dbe3a28d0a1b3818e13e8c7e1da82ee16d93791d7c04e1d78efe20f52b3224a2713bfcefe13f925208589924ac92c31a992b715c8de94accc5215c8c823b79f06348927d4a8cd0a20c4eff15c821631489922878efe82c483f20f875d494cd0a1b0a19120fc83e515a22a4d39d6e3c79f063489275278c7d6523933d20fc83e4b548f3342a12120fe22a7a28eda3b79f8a7c19d6e34896051d7c04e1d79252085883e88a92c2325a1a22648a1e04789e27bc865a81b8dea3c58f1e718888a22688927b092aa4ac948e8588b4602787aa4ad88f220749e315899aa195925920fd2a232681be2648a1e2928a5252886424b08f0e3429fc26389e2689c89e27b5a4aa2ba883e20e9de1494c04e1d782164b8925285ba159897c0d204161bf9048c8185bcc4e158899237a8c8266aa2361aa8eea1958b927f0a272222889a2249256499926e0379eb585ac59e24c5253928811e856856216d925249f89331958932348615b1ad9ef16e3dea66e352e3085a16a15885b64b889922878a52856a3694b8d2e234298f71b3a28d4b8ca1e04792524b8864263d616b085a16a2879ef2196a06e3c79f0682c616b52792e206fa42e7bc865a92560b35288d2249758f749fa4ae24cc24e3c18dbe13e475f292875e4aea0b24d38d0a92886ce31b92da84d8cfe33d81be4a58b922eb8c9228b86924cc98f620a80b639e8d56) (ReplayFast.packedGroup 6 0x90d976654c8dc65488f062cb8c8d70ec04e28b812270e811e04e97ba680a16d70ed15e456a3ca28b978a26690425ee87862389a0367d8f0621b583f1ea88ae8fa4ed77fe8b463b5553316fa0e93fcca2e194a1f1371ca2e7ee422b0138d1604881e63fc822a165983e02688c28f089ba30e9dc6680a0627f59e462618a2601f8c4e867a4668f48532193811e54c9c3a0ae8dc560fd8061a099ed08acff20138d160488176456915e5f2978a28b8c4e26e809a23089065ee8c3a01f9a02167822a4b4c07a34a8d613fcc04e34581221f0899a3fc859660f92d28678cca410a3ed60fc59626687c24108c3a77185be81a9fda60f606b1f08a261e1a3f62cb9ff5818d24a1cd84867545fdb28b864e8da5fd767ba4053fcc7c20138d1604890425ee8c3a92941230138ff204858f331b86fa63c5f2b32a9f1b1899ec72df88353fcdf0a3fc53473a2a0693fcde3a6cf93fa4d393462e192723fc927d4d1ca2e4d1868271853477a48a2e49fa0a24d186527ade39632f5e3b6cf9f0a4b9899a28b934e4bf93fa4bc878623899f63c19d837b18005382cd9e3825c3f1bba11d229c9b21ea88a620443831de83816cfc2127c2934e00186566cf5b4b3418df16cfd3fa16889a25f0a0623485acb22987aa26ca1396b0cc6e1be8d016abcc6e1bea135695c0de76058f3341a135634cd0685157c328ba36a5f09f625e458bf0498e6151dc3866e153fb2318e1d4d3cd068035333314857e32052db28ba4854b4c68219c97194a5d4b211484a9492c68219e969914dc5360094d4b0a2834d048c12235292ba01392f619c8c5270f81ba28b864e67b934e49d8d222e18dda3c1a22238092963a2897a266845a8f88c7e4c3924a25a8b2a2309475399ca3a30e4ddb2e184523804d4b0489c3e0848d49357c67a19c9625352c9a201396ce3148c823b78ca37c1886f3488005048c1ba013886e4bd81ca28b864e8ed934e29586e631b8df232aa10a8f88b9e2eb8bc64a5867a0488c3a78e8b8649d4c1f21188e121bc2120139aca21b81b9278c48685c844521bc9a2072804e21b8dea5f28a561b98c6e32aa10a8f88b9e2eb965a5eb80b60488c3a5ee9a5663c812621c81de6b0486f013865a2788c6e842a3e22e48b9e2eb965a5eb882a02d8c1e5eea3a23af892e3968e4221b4c1f32a8a5607281232338a3a04849e328b89a25f2a36a1958005240c8ae7ad4537059828e02180d21ee8065071ce4e39941bb0138ca206e89023269fd65b382124ae41bb0139aca3288a2e14d85da30781c624094a23c38f063c48d4a36f8e8a3838c7e27881ba04784fa0b882ee1d1a4824bd49e36b28ca2098cc3a76841c701398d231b8ca228b865a07182623308c9282d4263013826205189a26b28ca214d8c1e3c38f063528e6a36f8e8a3af8c7e33a81ba047818e0bb84f914dc04e28b8d5e04789025288f0e39a853685b89e208497b9357c04e6b298d228b81ba1f58d5e196890206f94a28528efa24d8926354883e07d882620a80b23768f032eba225376d33208497ad357c1ba30e804e3289dd201398d232981c533ad7ba1999765329c28611d8c6e2eca40e3298439328c64e190972d2bec24a854453706e811e01398d26b28a2e14d8afa19685321be890212481be1908c9a528a11a3be8f0e3c18f123548dda3528dbe3a28e0e18084fa31f824a2ca834e01aa4824bd930e4a5874626683c2852893607d4afb04d8c6e2be81c62408642774a26a4b4a26e8704afb1248c6e2ec82869038d0210e80ce7ab8242157802620bc94e8d545370ab81ba047804e6349aca28b849214d865a24081be32694a23be8f063768dbe190860217f84fa76998be736849a092838633a883e6d2882e6cf49035cb883308492d914dc13631b8f0220c42634bd86664b641c7071867a1999641071d3fa5cb41bb01382621768a3a6348a561e381e2071865a14d85321be84920dc81ba87194566c2a2f600141bb0139aca06e8a3a89a8c4624089462be8c360998ab67b38086019834e02c80d22ca8d5e31fa2f64878edd2beca922be8ade32858d37f6864e84c41c728e81e20719f2a242894a25387761e58a8a2a49efe7b3828e15741c728e81e289a81c54fec69259641c70719f1a28e8c46240894a25392d2157823e7b34d5f28b9aca29292f65cb97ae3578c9a528882a4fe52d3004828e05c9f1a15742630139aca6ab804e6b298d21e392d228e81e20719f1a098976935bca8235b4c1f8c394f11e3c9aa37d94921e3a3562c48c363088ab6307a071634ca5634598d181ce0727b3a32f059a47d81cc9aa28e88ce284a07220d61337f68a2e8ed82124d35fdb5cb8a525f252d301392d26b2c59616892f54b4ca3a07881c64b49aaf8719a7f6ac9da213a9b654b4e26a7c692d15dada7e6d59d561369aad40fd03e52852d331192d2240483331b976a154854a253823e8d5a1c1013c04e20c9ac73448965642cb220a959072a78ab231da4094f6cab22aa877e8cb52531df9f4d)) (q (ReplayFast.packedGroup 6 0x264889a328ca623288e95278c59e3bb426b00c8ed608a803226492ce27888ca8f080061958a22292826a5df8cbe5b192f331485720538c6a5c18c5e340ceda1f18e7132fca2254c94ee1678b2e66a8c7e5e98eea32a9e7e1b99fc2340a29a2eb979509ac0061958a222648d22559a3b22e18f0e3c1889239a8e8a5e08c6a5b0953232fa2225f08c4a2eb8269278e3c20018a225e68d223b589e23c352cf00c822a8f092ce5b28ed64bc972688e96c55b2ca2254ca4664bc97265df94ee528931b2cb859e90752f32328a2226495665c88afb528a4aa3be8f0e3a5883e39a8a6220e8af94b3ca22264972a5e6a23a52896ca3c3a466278dfc2899978506ecc525c1403300c804e4c8803201381ba26892ce16889e26058a2a049a0ce31392ef88a9825278c03201381ba07292ce46a91a6896813681e85a246a91a6268a22a6098c967b78dea88d96f619686aa2e4967a0a489e14b3c22a00c8d53013979d1d7e06e675947900cc1ba0858032079a22a125875e4ca926a3138c961958ee2158857280092ad00cc21608a80324ba811e35492f26809479354c11e3d88f5e288899204d80063488f0e3c19fc23a28a6231a88924a992ee14da16a48f40333d88a2226480064ba8d223c38f067f08e6a3a28a6222688924b992ee31a92a600c8c3a4bc8afa1e0a162176923e33ac59e113c24e0959b6506edb8e11381ba4c8444f3549b8e06e844d1e3dfc28a6444f28889924b394a29128cea3c3932a7f08e6a1b38c6e4c69302125878e30e931e238878249a8d0a858a136754924211392911e3cc6e2958f723db982e1e3531b8a6931a342a0c56e3c21635481ba16889a25d6a23a5bd92fe62fd82631b86ce5d68496342a13633f95da6e396794bfc69a37a4d5306e822a35492e9481ca2a62f4d5308a81ba085979d06ec1ba294c1e61d7492b196875906ec1ba2648a2e08a892a81892c648192a524ac1ba2648a2e08aa0624b181be29494a24bf8efa3c38c6e3549fc2298889a22492e64bb87aa0948bae2098a063408eae20f865a02c892a07d606308581b97f5cc4e3259fd57fec3829095fdb5bda2066055fd731797067ccc84686f55b326695b17cae3020de5daf19e960d745c11e85e41c71e181c670e58d36348bae22c89ee27c887625a8cf170ec88e83c4f0304794793bbcb2e31f422b70e9d163c0821a08a8eee261a3c2605422b086822a74add163c0982570edd1670e4eef1658eed745e01e08a93fa1658f027c29e92084932a3bbc68237a422b74a822a0868f023bb96f688e97593bbdd1674a822a1938596084821a3c0871e5bd93226058c5219ca17a861811e3bb9e7e383a3e25768746114967974ac22a165871e341a27630e9dc625985cd33accea4ab5cbf31787c68804ceb88e92cd08ac5960868f024d39cbe7458c3a08a864e165871e5d69816326898628aa4163988f060478e8a919953231f97da2cb951108acc6e1b98df28428bde31ba3e21b9967a33a867a08a9511745dcbe4d38f0208691a68cd5cbf4d39c3b084821a3c093216b0ca2a7ee59e30cb825560be32e81d576727589c6905570b2889707264a1a524cc93237c55232ec9ac14d1c8c23064f1b24793453c0c21a0484e032318d0629c4ddb2eb890d371c6a68b84cbf16794e9071c1c62be4123048a01e0134c8f1e18af92dcd6c216194e92cfcd062594afb2618a2623849377ca8a1124ccd162f6890f31b826b1b9a10908ac456745405b1168745013c22a70e81220798596016811e04e804e26e809a60f890e09a8986289948e86b8e5a7b08c4a24d8c523548ede8f88c7e2ca893237c86e684288c22f79f32038810524cd70635796261938e6202d89de07d426b048805a047813a013859624c864e048809a165a1425c28c5219c814e3238cbe3808efa3c1844a3728dbe3a2851e13e8c7e09a8af9243c5962438986289948e86b99f63148f062cfa1421658a26261948e67d8f06371a0b12cfcdc65ad490f292976660b8a2e32681be371882a3be8f063a08e8a2438b71013c122016813a30e811e16592e20138b3e289948e86b99f63128f068f88dda33a952234895c933ac6e616f9dae124873673a4b3f048805a04e811e1658932048805a04e864e28b92e21658b3e5c28c528888c8f2e195f52cfcf1a323404f048805a04e87924b88c3a04785960138b3e289948e7b099f63b78f0631f9cbe1e19e5a76c819267887e67938c0274a873e77a4b3f4b885965d98cea28b8dc685281be3be89362498d5220f81f6209882a02c8f0260b405b048804e3b5804e0489e7e16590424b8805a8f88c8e3769532548966e2cf95c9548ca261e188e27fd99f62cb8f0634884a9376c59635795223148cca59b8dda572552355e9626376c6523764c8f5a295f62cfc64e19e8dd9016d2e21658c8e28995225d18cca1e18c527fd8b3e54c8059548ca26232859629281be199a39a72f8c9a852a4aa3be8e8224d8d56209882a07d97ea02c8f01323d2e216597f6) (ReplayFast.packedGroup 6 0xe39d094bcca2261352ef28688e14b3c9aa2034cff31b86ce33f52b722ea1151edc7b63ab528f1ea81b948cce9e8a6447711d9485180c6023c744b312c948d322cb2e1678c89187c61e07d4ce32878ce1451ce9e2984eef25295b53b5c6aa5964603374860137fc1ca3844dbf168859e48f4d53093923d340c57e16b92b933ac28e019467319c9dad336c3520d18b420994cd7251887932fcdfe3624afb0489511292e1622d1849262e8c19279c6828e049270b1a2c1216e07652448430279f2d20fc4924cb46b3022817287b4537091824218641bb0378bb63ab403306e822a00c853680792e914dc032297812113bc0560a9426b48c802507adec23af41bb085803208a81ba4d3826a3259ede13b41bb08a821600c88c63878536268814629281ba6d2826a3258c4e1aca06e33581ea8348b9228a88ca3b68ede39c8e8221087a2209885a21d97951acca2a26886b106ec22a08580322318e1e14d8a2a268817606e8c9a4d3826a313869a33686b33c78f227b08e8a8324537048979913bc1225b1426b6cf97a506ede3a5c9407f1a49661013c2164ba403306e807e0138032469826a8cd84ee83f9356047815e7f685725bd44ef469a33646a856216ea4467f6426b06e807e01380325f6826a410981628a97da26684ee856a48a7bc96f6609865a4ad44ef5d6a23a91298be5bd426b06e807e013803216e85c25bd951288e95b25d68eda7e29d6e4bb41bb08a8d5201fc26a00c807e8f081ba26e809a13b8536249809a15885ba20f8c52313a22a5bf453702689ba14d888a2248cbe047812e51e983e8fa99f60e08f06348905513bc03206e809a26e807e8f0826a28886b213b935625b815e8fa96f22228c5215c97051ace3c228889921ac8a623a58e9a7c18e8a34889e631a93560579575279c56216e970688aa1b11acc09a26e888a2248cbe04ba3ea60f91ba0e041bb00c807e8f08c3a09a81ba1ac89e68568afa15c8dbe768865656f4afb264a22a7bc96fe196a06e37a8f1e1679ec252f8eee51e49e7288899215885ba1708afa5b694be27989e365789e12bec5c236f94fa56f865609382566e049e722288ca288899229296da52f89e22cb8eda7fda22a1259f8a1f196fe81b81ee2e046b3288899255989e685686b2298a3b23a68e8a31a95691acc9e6288899255986b215ca22a7bc96ee1969c622e19569279ca22264956615885ba1aca3b25c18c5255a46b32888992559a22a1ac96ee31a8ede7c18d2257446b328889923138c967cc8c5d06ec03201fa3c209a879230e8a222648a4a06e97d613ba15a5bc8c5215c814e31a97066328d0276c44ef26485ba5bc8c6a3b69f8a75ba22a60741bb00c807e8f0826a288899213ba15a06e8a623a58e9a7c18e8a3488c6a55d44ef288899215885ba17081ba29897063a68c523a296e227894c106ec99222696e231aa22a3b6928e5ff407f09a803206e89ba026a3c213b807e1ac892783f9356047896e90e98951acc9ba288899215885ba20f8c525aa8c9a19094a23988f0e3c1811e39a8e8a1ac81a520fc9ba288899285e8c5e5c1811e1e0888a7ef407f13b809a26e8a222be8536222807e4d5896e8fa4537625811e32f407f170918216e856202689ba222889201f8c52313849643296ae4a896bd13bc53616e84ee3b5453702689ba28889924d5896e057a3ea2228a623a58e9a7c18e8a5288c6a5ac44ef288899215885ba13ba23a528a44a8528efa5c4892620f882620a82525c044ef170918216e856202689ba44896b2314970622484968059762034a08506ec26a288899200c89e62378c3a33a81ba13b853636f96aa32686424b38e623bbc11e83a4dbf2328a222648a4a4bc45372328a22264815e14d8c9a19094a29128e623be8f0e3c1811e20f9fc23a2a0ea06a8826298a29a2788946222951a845950d14dca22264853629898963a6811e3a2a0ea27894d914dd1120f688965d4849636f859e536a0ea04b853536fc9927718d0a5d7892a37a44ef5ce8eee3268642528a44a3988f065f8811e36f86ce83a992a56f94fa126824e16784ed06eca2215885ba1708eee4b396aa45181b94b3e23a528931a52f51472328a222648a4a5aa94da314814e2cb9cbd3bbd73a88e96d933aca2226495662be8eee5618d223c38e6a51e811e83a8cea5354eef16e8eee5a94afb2328a222648af93bbe23a31a8ede7c18d2256149e709a8a2200c89e63bb90425d5a23a91296f2527981d3bbc5ba8f08ed75bca23a5d549e709a8a2226480323b590422798a623a59f065288d2256449e7226a3d652789e53b5ca22264856216ea3c28f5889a29897063a58c527c194a25ac4cbf230a29d328cf223a28c7921bc896603426b00c822a09a811e04e812e328989651e888a7b099f63b78f0621b89ba026a3228fa896e1ec93561588c7e2ca88161e78a92821486f2648c6a21b9146452977e5b18896278979614d94ed328ca22264979a32f978626e809a60f97aa2248ca132fca22))) (q (q (ReplayFast.packedGroup 6 0x275d0421e449cb1e989c9156c5ba31b8559272cb9680649c72648896271a2ae3908e4e3a48f2629889ca8dd49c72648c4e27589c63c55ecb28e9c9f04ea15d38fc15691c4e3b8a68b963a48e427e28e3a8db4cc738f8cc5184c6127be5a6b19f8ce1698e27686a5a5f165866a37a54e72639565245ca1e22489154e0c1c21afa065339c6962e58c9e33953634d886921a593814d8d3621aa94e5152c24608f8549696c1d232a86f218959236489a61649da6a69787e2649592364887e2696597372787e265c5e7b1f89b91550ca2a55048d72359e7a30b8a11734c0a27b2547f168a1cd4a8c4964a853cb3149d154ecc1026af4f1b1a29cd117fc9ce17f4de3326864e165849e31485fe273a4168528efa247a09517fcc5217f947e3c68de119cc67282493ca19893b1824c65e19b93b519cc66619c561358c93ba1a29611555cc4e86141c755581c6556554f37c954e7a98cf134fc0ea07f4c878248d3e3219c45824db1a6de838e6bd40f305581b28d880f282460b73138ca28d060b31af86ca13060a30449e7a1ad84bd7abc6ce31b992a7ab8cf581cc31a8b9606b055a365819ca368e181e1818c5ba8005ff71af87610c4c31261c5fdb3448a694e4c49e4e4a03d63ed8fa9239c29245cb9620a89168ac4d973658a0e82a5f2f01882a175ecc5260b503f326903d734cc9a127864240f5abf26d9ee56a9c6e2822554b05b9e85023c15a0239ec9547de1a6e1839672354e305b82014dfc89289c954a3a4501b0de86ba0df4e771058b167c94d9b21187de1dc4d9326d8a71227c85622749af253853e13a484f202a06513acd920a9805e25d44d713584ea21384d26a944d76a19b821359b4d213daba13ac4ea1369d791e8c5428b741f700b9f2e01d40bf02f8d3a3664047011924e1e894f6084937e407901a81f81f654b804649387a253d9f0a54182124df88b65479516223882a1e98a363878a66549894e2899ee202c884e21847a307d8fee54b41f7011924e08794f6085937e7ff85d25329cd27bb901e406a1c230e9da219584a9011e01e54b80464df821a53d81f6532815e16e935654189ae549897e288956654541f7807952e011937e08694f61e8953688aa01e54b94e207d951e26b95263559f0e2249515355ca2227de44e3a541f7807952e26b952628881f606ac1aa3c394a107de01e54b80464df81f61ea9506226951507dc88a1e89536288a44e35581f602c8bae22047a326b952625f88ca2888c9631686a639d8f161e8888a26b9516226950602689ba8fa4047807952e27d94f6406901e0118ea254d4047406901e01194ca8df94e2288a4527f6404705599f28df804527ddabe27d951d011c0468395fdb8dfa03e5385b5303688ba78e4c6738b8851213ce46154ce3221341cf05581b28d880f607381fd011c6ca05ba04616e81ce0118c662529f261548a9a12f5abf407901a087924e26b815691e95267b89506286897e02c95161e1a17e83b8e4527dc0da22d952e0879abd22dc8b627d5abf802924d26bd01e4068905069c15e04e89ae07081fe03981a56aac13a8965a8b6af9aaa6a284d66d45aab13a84d26aa5abf6e19abe1369d7d7efd9c61f89ded7d9c6428d74587314858660b5f3344b90f647aa23a3f65f2f8ba822d7b7c99289f5ebf22ba25d79fc0ca923a3fd4a5c3560d2804a0aa44574a58456116955506adfc27c3410f0559fd1011c1b206a8046043484f1e1884d78ec15607f81060739fed07dc1be053868a07d5e170748caa7f298921895daf2de837d746dd1a6d39d7a1379d65746dd1a6e084ca7685d1b13184d26d95cbf29681c24cb5c8b18f849e0939b416e3cd0e89d549b16e94996d6c0420f382796d2c04a0c180a5680db166d682ca6b559ab166859e49e595f0708205632c6ba1b785cd5f6c71e1659e81553cb7a0dd554b2908a1e83d49f7036a38e27b89f621e954725b81fd4adc5ba4d54e0332a8cf135bcade35b8b49071d54a2318e1e55497da5578d063808a6e29a894625289ee27c95464ad8cf25538b9207157db38795525f698bf3fb80055f6c98608aa3be4e1953e52297da54e58432df837960bc99288257635d88216495576360b976254e984288e953d610d82e5d8953a31481ca80c9552610811e5c0c5725c05843072a0325548a22264902a409954a559a3ca551582f08680055d8c5ba5d8815e4d5576316e949a55497625558a1a261954655995495f6d3325f0e02e7e157635568a5e40a902655281227eb93855d4dd1a17349e7279a2d95cac97e87a52ef25f92ed4b8c9924b848e726088e52e0ca462e05713040a3291f3c99e1f35703261984139dca4639d56cb2239ebd5afc5367d956b3188862a10787155abc6ee84256ab008813d235c8da23584b93b4c5823b456a3264a1e956dc5a215c92a5543e4023034b1b2c68c75536ccaa54854d7253855d52fc6925a8495732a81ca295862606d8ea6255a109524c6aa81b548728894a14cbc8d2849531b7859c8a) (ReplayFast.packedGroup 6 0x143925509ac6da1b486be04c826a592856e280426b04c865a8378f2a7f08c5a32589962888f1622286d21af8dd6422908609a9dbe58d92b258e44373b7970a211a24d09ac48a09a413303c86ca1b4928226586be583961a54e813266792d904cd08241f92b210d961d03cc6d21af80f259186da59286ca5838c9617f40f304c81561b286d21b6865a03c962e58a90827b8a47291e9fae02c961e58589c658940f304c80f21b486da1968c865a78c5a3278d86286897e25885823c54d871b490be7eb9695321c1321b486da15c8c864319fae2809699321cc9e17fc5fe258c5c209a45ff31480f2261865a16085fe2868f1504cc0f21af86ca1b486da430907e42190ba261a03e80b8c6903cc6d21b6865a03c81321589eca2584a0375e969d258d6925a3899237a413303c81561af86ca1b486da196858204c898e7b296225a4963e3168c9e2888f1504cd356425909a3b9966903cc1561b4896204c8a021d3935603c4a0389d8a6a59a413325881561b286d229690b242d966e5a29f6a26e809a4d588ce04c85c20e09e7e00949631b489627b29689258c7c203c874e25940f329686da1b486ca05589b664188b606c808203c8aa22ad90aa1ef8c767ba40f305589b606ca2a603980f117fc1561b49ee20f685ea42ca0e283a826917ac9b67fa9abd160c1564d586d238f85ea160966e5a0888e59e458312581561b4935638f858617f888a1b29e3a4d5858617f8ee603981a204785822588896585970259a4963587970259f45ff425889642845eb2228d1236445874268896429458359c88965a1451f64e82c66b6426b1af86d2032851e09a824608e8ff67229085147c6d20328a8e3fe825a1b486be42280222aca0b2722426b13f86d27bb81c21af80ca09a81568388372095802674984b62a28aa62e38d3e144c656321426b7bb81c21af86d21b6865a032a07a144826a5924513316a05a3c79ec214392863af963d143cc5a8168f1e7c192da375929109ad6924a78a2a262812615b8dc1032c0ca143826a19686da1b486be5579256375953d10de15691c426b143826a13f843640a970d13ae18a0de8aa612e443729680d6520a2b667c847e10d8a02253897213a8a962c7a39d10dc0d6520847e3618435143c26a03284aa13f83b609b850e810856a14485d27004513144850e09a86a2342907a5c3451312a850e13f826a0eda04209b9c2a1a186a2144959e12591cd144c96240e970d143c4aa032865a1b686be144856a1434513497959e0528ed27f78f22837450f1b6865a12a826e032850e49f814a83c960a14789a23728eda834450f19684aa09ba03e3c89fde127851109ac0ca12a8f3e052858241b8c5209a902609b850e19686da1af851e41da1fe40d450f09a902612a824208f8246073903617a9bf509ac24208f80d61b4847e10d41cf091948207486be86240cb125815667ca37e12a81ce15a826e1618c521439fda64b9f6a805809a04780ca85e826a91e9d7a419426b40d826a564450f12aa37e05599f2073856a09b8586314849613f8a5a17f903a40d95866d495b2266958e3b68eea29087a63728dce1438dea5678d0a1b68f8263e450f40d84fe196a0ca143a0425678e7e342988d373d03613f8512196a0ca48aa04256782723429bf917fc26e3268686127864217f85129138dcd161e37e5669c9a1a185123778dce7f789ce7c18f2280fa0e5073c1c654f858655640f307380f278e60ff1a38dd73168dd680f4ce31a88ce183dcf263939c3983ccc5a31496090adc2b67385fb337f8025375cdd67ec58d334198d17ecc14a1279fb15c0cc525c060ef3169a69839c1568df9fd2528959d833c0d61c2602b055a3b9761e01e4d39f0a4999d8600195d2084939628d88c65738a6616b89a2253a08237a47031c0a029761df0a4998a5e5739d864e5812256f5d8757390464128f8a7ff9382574956a561814a76147eb260878622387a61fa5e973729e95832c6a21a3953d831c21649c5c474d5808e0548025703c21e49e5bd370282e26f743e76f89a3a0f99c455b2c7865b245eb09b86866f485ea7035bf709b9bf5825c42e62b60933cf82163e6606714c98ad379c21e0014ddf5668c9a72686423778511283c20a08189722838de5810c29e6228a9e86d5bf71a19bf5806c4828c15fb722aa1017e7c1265a85efb1979fb5631ca3629b58a3628889681058a3572889256f581349f82164eb57e308492790dae27600340bf02a83f221580be0da440f103a2cd08cc2d62c187e22b398a208c57670af8b0601098c546ccb122e341a708a944e7be81a67e79825069defa069981e08a944e0559ee202c8a2a46d91b291e80da5f898128a687a62258e923a58e427c197662185f9f46d91b27e5c9b67e59abd7bec22a513871e4ca85ae7e7811e7be5f9f069981e08a944e28aa1ce51e8c5267d96fe3c1948a6b0975d069c1a64fe9825069c71e08a944e087932a04e815641081a68f75efb07097a64ca9f9e0879825)) (q (ReplayFast.packedGroup 6 0x16e949d355ce964ac492324886da81149237ea8dcd130c1423fb8e62264892213084360858d563dc4e6313089ff04891a9248c4c20508e6227f85de0798ed226487766f2992e88e90ee43889224374ed36b1802247c8d0a7cc8e7f16e9ead398c1426b187766f284c207985de64b83da4b885ba7cc89628d09f8e17b44c305084361308e626b18fda39f8eab2248fc539fc7766f28fd26b181aa3f64d5735592b1398c4c23cd89a205084363f18a2e3fb95a23f644c3050819a1259ffe0708a5a17788d239293da28e97521304e4b7ff9fd21b68d0a253876a8d59751372c8924684d03224970931fdc7a713839e6bf4c3f3e293d927fc5ba0f644c32ac8a8e30c85de00884c2206c2665aa84d9066c5de0088ab20509ffe1308a5a1dd8a8e6f2a08a05586da0f69906003819a0968c3e135465f26487766f2809a258881a2ca859617b8e9a3a28c7d17be2727c391a1050cdca05089fe10d85ee197992e264821e0868f723cd92b23978e928f68f95197c5ee372814227f8e4a7c28f7e46a82123f68a5a0708e5e19791f117bcdca05089fe17b992e7c290f63408c5246a8a2e3758dde4744dd73759fb9197c5de2348cd28ef93da28e91d117bcdca05089fe10d8e4a17b821e3d445ef197857e314899217780222ac84c229087762a7801a087a1622308f720a985d63ce882a28788924ac9d5e7b79c066308e923aa82ca17ba049392d92e0504de30559355375c54e8614dcb27f8dd647a814264b8dc9375df0a0504dcf0559905050c9fe050934e2318a4e17788d23738a366af93da38781c23758f8e0848fe1375c0323f4a3be3fa4dcf1778a4e2348a364f691ae00c81c23f1414327f84360509192462899200c8fc237391968de8f2a7f092b245c4dcf4648a220878e5e3da90de314857e2589705372c21e3e349f70878f95050c43627d8141329c6fa3294d937239d0e0e39e19361c0d680249f72258a2227d414346a843605089fd09ae2de1114143223882a47a899a1e980323f681427b880b22188e4a3938e8a3c9a37a47c8e5e4cc90f5050d1ea2668a42253814205b90f6314826a8d591d129ac21a3f849ff3728d9245789fe341900245987762a78a8e006896629aa2763d891422d280a68538b2e01b99d927fd166364915e27f8d85364d16610d8d923758d862888dcd375c8924524dcf459916e3138c9e2648f161a386963734d9337284364598d8637591424608f6245091663649156377c9aa8d54d93397914a43588923644dd74009166225a2963a68e8a56c8e5e4354dcf435a3924244dcb10d87768589142372915e45288c61dd8ab22a3888e387a14e30c9e4d372d14a1dda1624508a1e22589f5370c35a0014d937c38e9a3a29e89361c0323ee49f727da29533ede868339ee128cc82a43849ff17785eb2aa8ab232d8a3672f44374718a32472843645385ea3f289fe4478e5e4398cf71978de127fca3247289fe32a8c672938a36072932d17ac5ea3de8436084914d28cc5ea3de84364538c6646f8cf63c18e8a28c91c533dc4364538cf6194905933dcc6646f8a2a6134c87262864e4814c671dda33a27fc5ea3de843627f914d28cc5ae55549ff08791c117ac43617a8fca00c91c517ac9fe47089b629381569028a32439954a7b8853a17a4a3327f91c229389b60558a3213f990528cc9fe2cf91c127fd1c61dd9bca46f897e10d914e08a8fca822865a27f91ca37a873a55049ff10d914e08a8fca1bc8e5e44790e618e8c9a314857e3b844bf29681d24cb443747189fe47084be10d856228c91be319811e5dba17a4728c4a1b08caa3428cf5319c4361588a3247191be27f91c212f81ca078919a2808cfa4724a0328889927f5443727f91c247184be28887762ac8a8e2808a3246f8c329229db24728c96313919a10da18528cc9fe47084be1dd9bca8d58f7a25382167fc8fc9280d1c61dd8a026f285a23de4a0327f91c24718a2226491be466956645e91c61dd83da8588f7a16c901127fc4be47187762ac8a8e28da3ae5ae91ca0478c363138a3246fa17a1d7856219689fb344876112fd11e12f91be2ac8a8e27e90e630d91c61dd8a32470899219094862888f0e3c19fc23a28a6222289fe76885a21678f7a404815e734a32527fd1c61dd877a15885b631f90122ca8b2e4b3917927ee26a4718572314877628c982e47044bf0088ab212f911e4718a8e237a34e27e90e615c849e759800e404825a6d3824e41649fb47189860088ab212f911e28a8c9a19089fa27f811e39849ff237a34e2a38266136e27a75d84ce1369b6527ed11e1908c9a471898616e92063de4963222a3228c9493b27f89fa25d47ef2daa2b91b4d69a198977517fc1821fb41ab28881a904cca4220a8e8231940f31b481323fb96961b686d204c8fee5a680f21b2962619689a2160c58a37a450f290826b22387a62328a261e1893903cc6da1b480f24a786be4a186ca4a0865a143413303c86be1b486da196813209a92864a7850f) (ReplayFast.packedGroup 6 0x858f5907fc4c20508fee44b899200687760858f5a6f28a2203dd1165599125006c4c203d814207f8f5a268858644b801a0708a3612f910a16b853a82aa33e4339126314a02685d453b05081fe006858617a912d12fc01a050858607f912e28d81c229688d230f41ff03d858600684c207f8f7e12f9ffe7fc90f62538c52162a3564749d1600684be1af8ab25ae89f25af44bf07f858600684c203d8f7e268915e16b853a43d8c5212f91d2049a17512fca3a12f8caa4cc97c247c453b522801907fc01a52281fe253a011080c2021cc87427444203739873676a41ff006a00600680f629684c2641897a07f9ff27a68f62435916e196858107fc4c20068a5a64189a625e80f67a6865a07f8f5244085ae37a41ff19681d2314857e07f91e228da3a507fc57e37a40f70068a5a05580f607f820226d89f5080c1fe00680f68df81561618a5a130915e47c948a7e990f6641865a15f897a37a41ff006984a03dc01a161814244b8b3e28d8a9e0558a5a26da40a2ac8c7629981c20558a5a26da40a08081fe14e80f666845870068a5a0508586197a37e203910e26e81c2248480f050865e8df880e1f0815629684c210d87760709ffe6f2a08a7f483da24891261d28a1a398480f3b4865f130814210d880e206910e1979ffe4338c52218900a42248632888e3a2d49139197c4362038142206910e22587a63d684c22648a4244988ca7c38e921978c520528e71206d48a2ac80222a388628d384ba5d48819218c82e7fc480f377880e1af84c210d9ffe1f288623d48a223148f722249706158a469218dffe130843621890ee314858a2888dca5c1486320386be7a1894e13087ca7ff84362868992218948e7b08ede3a59e8a4ac90e1218ca1a02c81862199f0e5c18e9224b8c523908a3221848671dd877a22280e6204480f130814210d8f5a2889ffe4338c5216297062249115197dffe43345870068142161910a3b68142006858644284c226484361dd81560709bca8229ee2449865a02c8a1a197910e8a689c63a6913a3a2a0aa4cc90cd197c65e130458713084362038866161916e3138a228d5894e26a914238ea3ba42449f75229905161d482219a35626a894e2038a3a1dd9bca27d9cbe32484c226484363138a2228085868208f15280ce3a69a9171219c80e2978d162198a022ac8a8e30c8a22285948a5208eea4204a032198ab22a38c32297880e3458a165209091219c866203916e47884c20698a1a12f8c92130899210d92b23a59f0690548672038a0210d84c22648eaa4ac8e927e28866253a08281b4eab2ac8a8e30c8a5e2038d1628594824274a1710d8aaa2a783b62e58bbe79c48672038866280d16e46d843613089924ac8e9a3a293325229101219ca1620384c22648436219914a4ac8e967c19d81219c4c2264843621991a232592b23a59f063fc9061219c4c25228a5a64181560878f523dc857e280480f07487761de86f232a84be285a006081894e25c80b28299fca2e48bda2f3880e1308992219a32645149fb27e9fc9219c4368c9886621a87a645c4c6782989fb25ca005006c43627e8fda31984c2008801a3cda3ce26487766f28eaa3f4a45e7c34f3727e8fda13084363de8fba3e084360508fb227e8fda3198f7a3cd801a32a893237c952224386e675880e23e88bde26e8fc22259e3669983d674e4f833fa8c4e3aa85965c24f7b0508fb23198f4b16ea1593cdc7768d44c6713089fa0508fb2319843517fc5fe3ee4c673f68f3628889923aa8a623a68e8a3d2a26a3de811e6258c663f44f4b28e8f493decfda3cd87762428f4b8278fd1319c1ca1df88d28d58a3a2508a1232a8fea313a0d127ee33e13089fa3ee81423ec8fd228a8c6632a8fea31385968618ede7c19f9927ec1423ec84c28cf8a363f496ba8eb89860478fea1d78c4e196a17615889f93cec2123d64ef728a8eeb1939f513b6c21e3d64e9f3d2992e4264e4b2248a1e246892e2988e9e3bd4e271aea2a106bc09a06b45ff0878f35154d09e1e19099130c14244c84c215485fe47aa02a3f88e264649182086916617083d9389d1ae13085fe47a898e28787766f2956647645ff80784c1154c4c2154a01e47a455310d814244c84c242f855246b801a17f8fe203887766f290be2ac8a9e2a3801a08691660f6800e16e8c3240782a243e826e68845ff8df984a45991fa522a0ee43e455302c80b681a8fe1130c43613091ea3e3814244c82160878fe245986be7ff9e86253a3562ac8a8e30c91da43e8f8e5d496aa049856e6ac44c33e391ae20a9f0a8cf9072464a1da4768b861e9888e2678786154884a38985fd066c1ca28d802275c4143130814210d8eda47a8eea3f8819a7ff90fa326900a46b90be1a18e4a24591f9392c4963924eeb1308eda47a84366d881be32687766f291da232897e4df91ad3b6cfee0504b531dd8ab22a38d0a2d48f828cc4ed305599f1398c01a2a782aa2a385c20678b4a0968e8e40190223fea05238e4dcf))))) (q (ReplayFast.packedGroup 3 0xba9be9109dad66b482f66b842b70ac82be0ad43db2da845d07fcad279d419b9008c09050c4267a940f71af80da1f2401b12f80f6050801a130819a0858a523dc419b050801a27f84c103dc14203d84c210d9aaa0f6800e460819a47491aa405918a28b8b2e1fa419b03d9aaa13081420f6800e46092e216e856225885ee3a68e8a3208c52313a22a44041436b180f68cf819903dc01a130814207f84be1dd8d1244b899228882163d6992e6f280f644344bf006803213041ff05084be07f801a44b910a2598f3912fc14207f910a086801907fc1423fb912e00681fe443992e) (ReplayFast.packedGroup 1 0x2d30b484260b182ca66944270b499820b59ce10b4c2c20b482ce66442b710982b668082c20b49b29109c4266f482da)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,50364460),(3,28504847017),(6,105667),(12,50393631),(17,44101672),(19,6765857840594975),(22,5766898775895333417),(30,18151616032777),(31,2346201392622937601567),(35,27026076295),(43,57747603),(47,2003333352067440134),(50,13285449297452),(60,25954172462),(61,27833759391),(67,34276195993),(70,12252775786643),(72,16265550367),(74,8812203233877139),(76,1127200186143294134810),(80,32126883471),(89,26086294679),(98,3464685942296825865),(102,4620076148374724776),(104,24736245896),(105,17471690283073),(106,13041442875),(107,13837351070868),(109,15285306875051),(110,54365359),(113,23379074092),(115,25953126047),(117,13356719748742),(122,109357593),(125,1299467443392221702),(127,10281332988987913),(128,8316593255798849),(129,25543128206),(130,25543126158),(131,6838846670838918),(138,31752735),(139,20075359784997),(140,3842321375841801),(141,10278584881795109),(148,34279888073),(149,86181),(150,59855013),(151,51728549),(152,28502423608),(153,116901),(154,2199366597185455856777),(156,25012299410),(157,10351222040580135),(158,10351220965264902),(159,10351428197436934),(160,25012299413),(165,1144975072032787951076498),(166,12530342776454),(167,15829952975015),(168,15828877659782),(169,15829951401606),(170,15829952974470),(173,8175442374248489),(180,8175442366321191),(196,16035440316038),(202,61170341),(205,61164169),(207,32932193941),(215,1700385279739406917256),(216,62217387),(217,10492439491008010),(218,17622435721897),(220,48848043),(221,31455796395),(222,61430955),(223,61437099),(224,27030013074),(239,8601367572730927),(246,64346795),(249,3176526907431739439),(251,8178123510204457),(253,64349421),(257,25684435627),(258,62743211),(259,16447755603590),(275,8597653736675881),(277,7893279110627889),(279,64346858),(280,26944623630376),(281,27358954544172),(285,14317183635591),(298,44062760),(300,2183901134750525972),(301,32529542323),(302,32528492178),(309,32795871380),(310,16792295131284),(314,3429327724725744786),(315,15829951401615),(316,1660426736839451668),(317,27971654791),(323,2128801100641636886),(324,16241463478317),(325,32792146453),(327,2996169743511343652),(333,49903267),(338,25549696675),(339,195449),(340,7050298091932206),(342,4600475285037068950),(380,4041358912985783336),(383,6874167943152158),(384,6903811391202546714),(386,2309849960702910756523),(388,4006951489215751851),(390,25550480554),(391,13479879285156878),(412,6556823548625471),(428,27025825415),(436,2346778278894571127359),(448,66936479),(457,124653),(471,8743636204564),(476,11406618723912196),(482,32125832847),(483,29493698797129),(484,55677125),(485,59871429),(486,207685),(487,59877573),(488,17005032066697),(493,32004480654),(495,15833181032070),(498,25550470798),(499,572496398676731497819156),(500,1951427610150745149837846),(501,15421656855129),(507,31854513807),(513,61180553),(517,15970888681608),(520,8847113526539938),(523,55936663),(524,4041780017594922015),(525,61447371),(527,52777614),(528,14320674886286),(530,997784500822728020500),(531,4439755275991592073),(534,8599651066922118),(535,11759150178276422),(538,11759150178274318),(539,3826307141745285193),(540,4512023977606591631),(541,16383207118022),(542,14321487285390),(543,16383207117966),(544,16383207115918),(545,16383071587470),(551,11829587775361039),(553,15489718126728),(557,59088543),(559,62230725),(565,4006950936773473429),(568,23376993233476),(569,23376050819604),(570,11757088458445326),(571,54353544),(572,34276210351),(573,2273370874297187904661),(574,33736451730),(575,16797136956100),(576,31998186126),(577,28639315097),(578,16797136160916),(579,34288006839),(580,14595016170632),(581,2292127780511710255),(585,10351839844781577),(586,25952346175),(588,8987436147373751),(589,1206513303092462976857754),(590,17281662946454),(597,17553044371118),(601,67224217),(619,2273100658110023945879),(624,15418974089336),(626,1173568825487133269518),(629,52529817),(632,2183161437763965481),(633,8949636802314815),(634,27971654831),(638,34288006815),(639,15419367014431),(643,9024748675219086),(658,17620694831785),(664,24202299093072),(665,30256771280),(666,13421535871553),(667,34418833616),(668,34418831568),(669,1803695023932328452),(670,27952979976),(671,23932512403),(702,7892860485521439),(708,125675),(710,17487962431158),(712,8142874722520726),(713,10384342939601924),(719,66962073),(725,15829951401609),(731,13354303829641),(732,1848139587001627213881),(736,983877834007626396503062),(738,12814753958238252),(775,6128736923806900813),(776,65923812),(778,33199580821),(782,125652),(785,64327877),(789,67233851),(791,2183900309579139128),(792,34290362002),(793,34426680991),(794,50497630263),(796,7222133280271),(799,3753199043803634218),(801,16396878361),(802,13237654822883881),(803,23380884757065),(808,26335830921304),(809,17548479127209),(814,99654203),(815,188199),(817,22899988674620),(818,4265429349732920),(819,4258728515098155565),(821,14940098106510),(822,12668050427016),(823,26267917802558),(824,2291987043023351343),(825,13449173369910831),(826,3573301278731210887),(828,17626477227246),(829,16257414711),(830,8950049662385814),(831,17626474054327),(832,4265430960871992),(838,20553712293928),(839,34418833624),(840,99654189),(842,203529),(843,207625),(845,199439),(846,207631),(847,23798297750),(848,6147102886848636936),(849,215833),(850,4185544952321740935),(851,8354394079863962),(852,3464685942293678616),(853,28600344550989),(854,7444104398663094806),(855,4041640791935057439),(857,204577),(858,207649),(859,32944525480),(860,201509),(861,62747819),(863,10315903189158404),(864,62740135),(865,45956761),(867,62247595),(868,9023440718166061),(869,34426678943),(870,5840507096467247620),(871,217901),(875,16448426692230),(878,213813),(879,6766964745994297),(880,13202744958507),(881,3465321331036290591),(883,34276208281),(884,213819),(885,2183900309171238456),(886,34279880375),(888,27026079385),(889,25795254297),(890,8743636991032),(891,1173497366922792041531),(892,34426681015),(893,28641167508),(895,65631907),(896,17626476174523),(897,13268983380734000),(898,164653),(899,222017),(900,33603536538),(901,201541),(902,203589),(903,59091664),(904,11439874102266884),(905,25953136815),(906,215881),(908,213837),(910,2291987044768715311),(911,54345369),(912,211791),(914,8192407150157),(915,217935),(917,208721),(919,66940575),(921,125661),(922,219989),(923,4294124475286101127),(925,16034633436815),(926,7516303143849202714),(927,9024748673381010),(928,7444245549811274778),(929,208745),(930,215929),(931,8174891275718697),(935,13423670746136),(936,17549555483807),(937,62741675),(939,31998184590),(943,89172505),(945,199463),(947,21174338481684),(949,2069500231590309035551),(952,4300824314673208),(953,7507627572015766),(955,33200091784),(956,1016519721563463126084),(957,17067967031),(959,8177645701632135),(960,45673149013),(965,1173570163732780195902),(966,6330125139482),(978,25953136281),(994,34284602015),(1002,31858449579),(1019,115393),(1020,26129795940909),(1026,50683551),(1030,31457640107),(1039,3241230908285978),(1040,55939225),(1132,64346852),(1139,17618139177119),(1151,3031988538779652126),(1153,8395609634841),(1159,109353517),(1164,23034067983945),(1170,4583550490847247903),(1172,13971837233798),(1176,4476744286105113),(1187,54366895),(1189,2143972110662565974692),(1190,26080788114),(1192,8986266843054754),(1196,24202298039885),(1197,13838566896278),(1200,8743636987423),(1204,19869602951177),(1205,8743636204600),(1206,51022951981),(1208,15421669438041),(1211,45659499076),(1212,51036078652),(1215,4476742138621983),(1222,8601228253100077),(1228,25854786699831),(1230,8328098126409),(1233,17623922348720),(1235,130785),(1240,4582213080711978536),(1248,7929841251599519),(1252,2292125372775165466),(1260,59073177),(1266,10255464689719),(1278,115413),(1300,8811377389573274),(1301,32811362964),(1309,9018477314857515),(1310,45665790484),(1311,4265430291329556),(1312,49110687),(1313,99664443),(1314,49114783),(1316,26267917508127),(1317,29712021170),(1318,28639063705),(1320,99661883),(1321,2346093309130715192360),(1325,20218434833935),(1327,1774244517161117179423),(1332,2346201817734237156392),(1333,8670293209736358),(1334,34274635439),(1336,25549422234),(1337,6678159596105),(1347,4295746534116516008),(1351,9023439911286829),(1352,34291150511),(1356,24606225044),(1360,8743636204604),(1361,26751087758),(1362,49901215),(1363,9024755786931371),(1385,34276210354),(1386,1163827537165161588665478),(1387,25855600668728),(1389,6767926818668601),(1390,64343764),(1412,1774244524733012934190),(1448,23380887906836),(1450,28505354389),(1451,17556546614959),(1452,1201790395014625856402575),(1454,57767572),(1458,1660426739395105288),(1472,8328098115092),(1473,4265430964281400),(1474,8330919845944),(1475,26088129695),(1476,4276777685147998761),(1482,45659499028),(1485,2346201810574659575327),(1492,28502748312),(1496,6130408831342623),(1497,1895035234691074575),(1498,12668317542456),(1526,24467505721),(1528,10461483653151),(1540,8947708622062124),(1547,8330919835192),(1549,4583551325958077983),(1551,14871915500168),(1552,53304491),(1554,34274623129),(1556,8178122433841193),(1558,15348110280749),(1560,16312468332715),(1561,16447352950415),(1563,6556817215477791),(1564,16035036089990),(1566,16247773284397),(1568,17622162819117),(1569,12530342776457),(1570,12530342776463),(1572,62740111),(1573,8328098127892),(1576,15420027608620),(1579,16448428265639),(1581,31860293291),(1582,62236869),(1583,59015212),(1585,67224272),(1586,13150567358104),(1587,28494080647),(1588,66962127),(1596,34284596911),(1597,34426684087),(1600,17623919970349),(1602,2051487103507484191878),(1608,2143576213353649967630),(1609,2199348791139014054414),(1610,8985096327357593),(1616,14311925762056),(1620,13080365655087),(1623,49888910),(1628,1921998196476869644842),(1642,20416059433),(1653,196437),(1656,48581257),(1657,196477),(1659,8743634108990),(1661,215893),(1676,4257390680574286350),(1685,30256766639),(1686,34274628767),(1687,8743636992571),(1688,34418815032),(1690,2291987043023356463),(1695,16792291452984),(1698,34406484116),(1699,3176525669672703001),(1702,8811240487490714),(1703,8400044861972),(1705,25146769049),(1706,55932569),(1707,34426678959),(1711,59089049),(1712,51025052219),(1713,59081369),(1714,8178472619974345),(1730,8601228253153325),(1735,3428939870628241453),(1736,4258306301824622637),(1743,7929694120066585),(1746,13766353039497),(1750,10351221367918095),(1752,13420730565151),(1763,34284612289),(1778,55937177),(1782,11561139999276),(1795,10461492052524),(1806,22967089928777),(1807,34426681007),(1809,13838701380761),(1812,8174891812573229),(1816,8743642249278),(1817,8316592448919611),(1831,29583818393),(1839,33612203679),(1843,3212766662235806251),(1847,25549692993),(1851,34408063041),(1862,32797451428),(1865,12252776573075),(1866,8945505430176287),(1873,8601228251551789),(1878,3429221881669775415),(1883,51304492575),(1884,15146779488402),(1886,8328091299895),(1889,59019308),(1890,7331704637832846),(1895,34280152771),(1899,65893547),(1903,7332600410621087),(1925,8988945424400015),(1935,12806293055020),(1936,156425),(1950,1921997983236976035849),(1952,13218607067193),(1953,49888918),(1955,61182149),(1956,14595412521561),(1957,14539263310589462),(1958,25550470806),(1959,26267917515835),(1960,12885122159762475),(1962,1097289300864635915751974),(1964,17626474054331),(1965,3806246210930748),(1966,11687544483519044),(1967,14251955654791),(1968,213845),(1969,54105771),(1970,55918233),(1971,26080786054),(1972,101029),(1973,64326293),(1974,65887403),(1976,41757838),(1977,59093200),(1979,81543),(1980,50691256),(1981,32944531635),(1982,6697271503648311),(1983,63530651),(1984,6415121025106489),(1985,213885),(1986,115401),(1987,47270111824),(1988,15973171958408),(1989,62245035),(1990,8810276530517658),(1991,53310635),(1992,203557),(1993,15828877659791),(1994,23398797477),(1995,15832234676391),(1997,61165733),(1998,62223531),(1999,52529829),(2000,125605),(2001,33604335282),(2002,9019316742674986),(2003,13353361943174),(2005,28639315103),(2006,8354875116201114),(2007,26267917774367),(2008,11969020535544393),(2009,8396817593876),(2010,27019522708),(2011,62214309),(2012,20280848440360),(2013,4241209726855632538),(2014,67217467),(2015,119461),(2016,121509),(2017,51304497719),(2018,211839),(2020,8670639898856598),(2021,15487963053721),(2023,23380887906841),(2024,25854794575937),(2025,25550470809),(2026,25952075418),(2027,7929841245044377),(2028,17205956519046),(2029,31998186697),(2031,9020686553354812),(2032,220001),(2033,27836125855),(2035,8989294401258658),(2036,34276195990),(2040,34423792804),(2041,67207864),(2043,13353361941641),(2044,25953123990),(2045,17618139181215),(2046,4186954599242474631),(2047,50687647),(2048,13288006053552),(2049,34274623126),(2050,41759374),(2051,131297),(2053,27023979150),(2054,34410428079),(2055,115353),(2056,51304526446),(2058,25144671897),(2060,55915673),(2061,17479755691560),(2062,14251012465807),(2063,51304494647),(2065,25543128217),(2067,56966798),(2068,8949360035687976),(2069,50632112188),(2070,51304524862),(2071,9018614755384873),(2072,13288005787801),(2073,8422215225266343),(2074,25140474510),(2075,51304526398),(2076,16036516155014),(2077,14663329327750),(2079,28102444191),(2081,7613177733124230),(2082,49888921),(2083,25682599083),(2084,11222521004588),(2085,16449638322343),(2086,3753896878814827068),(2088,16656067552917),(2091,11687889691515460),(2093,4476744293709343),(2094,1173569881637981285913),(2095,8951425934359621),(2096,6697905711297685),(2097,7469545284458527),(2098,6556267459669548),(2100,25854794575897),(2101,67224271),(2102,55675557),(2103,51304496183),(2104,13353363518101),(2106,24740442772),(2109,26334344288841),(2110,8811378329097365),(2111,17061146137),(2113,8706511870202504),(2115,32946903764),(2116,16384415342282),(2118,27023987366),(2120,34275423914),(2122,2898338761752728318997),(2123,26267916727855),(2127,34275423922),(2130,4265430292133432),(2133,26080788119),(2134,25953136823),(2135,57753236),(2136,52791465),(2137,59063956),(2140,13355109131407),(2142,8330916687892),(2144,27295046827),(2145,25854794574392),(2146,13081846045850),(2147,32931145365),(2148,13288408702633),(2149,28501160085),(2150,9019316715674149),(2151,8952248132759136),(2152,4512127533418362005),(2158,2292129435016526904),(2160,28639315078),(2161,32805046932),(2162,10461492041759),(2164,4263643041263671),(2165,10878109925932),(2167,64345812),(2168,15421656838740),(2169,45801584700),(2173,14538717854997006),(2174,26332602871888),(2175,41775035959),(2177,8326479900180),(2179,17620149558443),(2180,8177439543233672),(2181,185097),(2182,12706511497464836),(2183,970295055908100901892),(2186,66945723),(2187,62233803),(2188,25953123987),(2189,8743642771512),(2190,16255839775),(2191,13357531612319),(2192,14870436729480),(2193,29712021162),(2194,64346803),(2196,51437426780),(2197,59091663),(2198,55932564),(2200,32805857988),(2203,125603),(2204,24202298040397),(2205,67224277),(2208,3428939450392531495),(2209,8316592178887725),(2210,6203733590430247),(2211,67207870),(2212,47270113360),(2213,47270109257),(2218,7472301448931359),(2220,13449173906783279),(2221,25949978266),(2222,31451860623),(2223,3908838473093135),(2224,10351839440555529),(2225,9292596612697092),(2226,12674015933009960),(2227,16447352950406),(2228,2346201817042747686455),(2229,6768202503454263),(2231,31320526473),(2233,16036109831814),(2235,8211108992733351),(2236,4582425771145514654),(2238,5569589186680862),(2239,4041639275942919704),(2242,25009398918),(2243,4041146698897313823),(2244,60644523),(2245,4582918412333514799),(2246,3753896878680609340),(2247,66952899),(2248,27970078361),(2253,55919769),(2255,59091651),(2256,26267917514271),(2258,51438729276),(2261,56732355),(2262,8395609634836),(2263,8396817594388),(2266,4476742683097144),(2268,4294759445663655054),(2269,26267917808190),(2270,26267917517371),(2271,25953123993),(2273,13357122403989),(2274,27287956622),(2276,48062111),(2282,4476741740690492),(2283,17553723327163),(2287,4476741740692027),(2288,109209),(2289,59060873),(2290,13838695608980),(2296,34290103983),(2297,61188293),(2298,7614420870335624),(2300,16929735394966),(2302,9058694885102216),(2303,6977933679333511),(2304,31602348200),(2306,16934844335766),(2308,50632120412),(2309,51034765377),(2310,16232313029177),(2312,25953136297),(2314,7614420870303879),(2315,25952349871),(2316,64072345),(2325,4439050556547886754),(2326,4620000814746067501),(2328,2291987044771078206),(2329,13838432678548),(2331,17551300312730),(2332,54345366),(2333,14663329332885),(2334,13838695612057),(2339,4006810749039628455),(2340,2713465189587482),(2341,32529540757),(2342,34157218490),(2343,16655125669531)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28730,get4 s28730 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28730 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21b931d1e3ce12510878e5d58c6a6059ffe5bc8a02606486f822865a055830e607878e5d58c9e31a9816468919e274a47a91c886e3c54e131e397560c3981e1a68c6a605981a294de9e679948525cc69a06f8c9e38f478f1e38972510948a8df86be5d49ef125cc9723d28c6a605981a264830e60792c25bc497331a8972605478f5e6885e510830e60794821e3967525cc2164c7430f25c9442217979a0c3a22a5d5430f6068972510885e5e68d0a31a981625c9442085931e217979a88e830e5bc4973384931e60689725d58c6a605a08a1bf8a51384ce1231a981660689725d59ffe294ca025bc497325c984a4c749731bc8e127f4897229487c9384cc6a605821e5e64c6b4d38e1251091a2467981e31a979a7eb9ffe4e0931e5bca0fe5d54c6b606981e21a96f27e18f223a29f0a5f5899a31a4e3f1909391384c85e3fb9799274d1a2467898e26597d691e931d21bc86e5f548731bc8caa0708a5a28d9e8627e995e256887121ac86a274967521ae39221a49d31e3886b510885f08a98191e3c78e2e48b963fe980d1e3c85e1e39815217d1a2467885e7e5931d217c8b66039f0a5f587a62748f263938c96267885e2228869274cc967e18cde5bc865a552486b6af8e3e4c785ae606478f32591a24678a22087931e0558e1291ea47233797d6603878e3ca485f217886a27480b282e9ee205b96f138fe2366064e13196866a7e9975510ac42a7c94ba77b1840d2e8cc968949f5d073c1ce88f47b72e987b523fc24608e84d520fd9c66e182ee78342073fe8ba22ed8bae38f80da3e888ba3fd8a9208e82422ada472253896e05b8eda27b8a062828206384870a1258c36078813e23f8b8e1e5851220f80ca40b500717a8592163924d400cbae3fec0da22e887e3ab8a0a5514ff70368026855a38a13d4f9717a9e813e3c24e3ce82ca6cd4c7f31f8f960e48f8d3e5cf966dc4feb170a0e93f4c09a26ea0868cda42936fc2ca0f39f7236f4fcb00f8b068874fbb66183926594fb36a583866a44f3718a8a0a3cd81d53e8c77e3cd4f9731f838a6c94f8f71e838673e4f837d28f8251d9d0d3e0e19a0e29b393dfc77a1df88760064f7b1de877e00688ba3d8c8766248bb66108879317ca263174f5b3d69b5671a83867364f5b3d69c420e79af13d6c3920e29b152c3cc122c38c193d4d8a257a95d622695c13cedace6b4838a6b64b5b2d69bce0e19be12d6c39e0e49bc502fc0422d680bd3cdc77a3b68019377df723774d1b34698364f0869651c4eeb0f39bcd3b6c8ba21e4d1b60d9401180cc0a230a4010d6cc9e0d68696180a12d331d5921a693a12a7c30609547eb20a87e9259e276259813d23ec61a23e8625277c57275649db7639b6a27684e6774833e6ad49db7639b6a1329d691a7d36252946737b08d55169ca2a32585ae313a056861457b19c8a9e15e86861a793ed15ed4be4f3457715e9f0216985764af457b15e923e7c0924d15ec57a52e858a53d457b15e9f0253243670e383c23468365214c9da2778cc62144ed328189f28448a651f5e1e21f5897e26293493a7d25a280927939fc5169259d1939cdc8e0f89c2533fddd675f85f6723476b3a799590c3c6ce0c38cfd15bc56e39c455b16881266ac430f16e855a39f992a1da81120c381a1057c15e4ad4eab0a1855d3a7ce9e706478b1e29c253a7c2ee6b64e731279d55398c41e0dc4ddf0f48ddd394c2ca36f4e1b10a98892c7cb1e10b82a9377cb0a09d4dcb256893e06c4dc70cc9f3536fcb066d64d9b2b282be2c18b3511bc46e0878079249c3d22494d7f2338c3a6274cbf00e8075322cc8a61d839a6154c8b0ea83926264c8324f9a992d4c8462d44c7b2c294b62e6ccbe2e6460f18397a531dc8ce5144c5f2609f6130fcc968d6460f0699829145da7e18385166ae460f69f85161379a85182c7c222f440f18386090c3c30e1034b5328587de3868e52227455300688ba15448d32888c3d154c8d2431801a1de877e21d8b9215490b62d48a2242f8c3f264a1fa8084b5315490b6006877e1de887a0368fa20858e9e226909d154c01a1de877e22c88762e498d24318a8e38790be42b8c4e808898628a8f1e3c89ec23a288e231e8b2a6b285512b3c7e267a40f303ca08926bc97226b4a9f19c9611294c6f27854a435d881c5212ca2a212453b00d8539283c6da283455b057855928ccc6e5534a172b38d99280c57275e49f70229ebd271ca1e53943670e38365258c42e81949230c6a2ed234dd9e006454b8c780190a5c54a0a544b326184b1219cbf28fe4863124a119212c986317481b2668c89203c9a283447eb28988491ccc98631a465f28a94a117bc09e8904477021847517ac59636f45871a08dc5160ca3a1e7453b2b58d7e08b440f012840d130c70a03c871912fd8ba88488bd10cc43261943670f080aa0d9443710d84be6c982ca6e744bf0af82b274c443770b9be60b89add109c0d60dc42d30b484267aa82f60bc9961109c2d26559bde0be9c09) (ReplayFast.packedGroup 6 0x5080a205a9ff6473848e088416b05080a205a979e07297c608ba08a80c984a19697ba8ea97c908bd7c65b392f6162878905ac0a2072816a80c89d105ac16a1e242238df85d1050c0a208b814105ac59224641430508486743816a08886de1cd9dd5088c16a050848673b8142121816a0889c3e072826e1b1857a0538c5a435803280c809647a9822479983a23b848260c9802260850d09bc56270f81ca51c946e3b6a19e77598ca5118fd63f6a03212094623329435088c5ca73b416b433941d050c14208890ce05a849273b85be435416b2be90ce08a960209382566e1414308890ce08a8222050871605a849274390ce5a58452580416b43398e663b822a5a5826e70998ae05a42230509446507822251b8df251c865a67b422350793c205082221249d0e11493a508bc0a28a3a22a1ad83328a386b61259d0e1dba01a63998ee0d6800e28e81b6723870608b435b43d8af90ccc65a51194724f88a2e8d2a0dd09bc04609b857908bd67a0489695088d37a4f098e663b87164f8826e709a09605ae48e2528e01050ddd6050816a37c8f263b597c905acd5e43341434f0941e3c9866e37c93e1028e00e0d681c27bb80a21c0848640280d61bd8cfa3e88162009a30a08e90ed028c35a05080a205ba4727a19ee205a9d0e73b8532115886203b83727808f523e09f82364416b05b8169028c35a050871e02882221739ced088c71e1248575028c35a05081c2079817680c82223589f220f39d0e73b84560ab80a202587926719dee1b589721f88452783822e0cc9b850f3c15605ac1c234f414305a816e7ff8d9691c9ee259697ca5cb97ae2e59e22050847a723416b0f38466125a28e74384c21c1816a1099c8d0f3deee15283ce17b86d24568826230a1c229245ef1b6a28d0f3deee7b88a0e253896e59686d25b385ee20a94f105ada5205a9ee1028c7c20ab817602886d6671416b05a83de0f39e222c79c2525cd67a59b87865a2482b0a6a05d209d6ce596988a81794f11c2dfbe78346d74b482211b4d79e456915e5e2a1c21e490e1119c70a77586d211990a259644675dd971a1a196990d6c35a119457715d85d676946c76098122611457b5bd81225c54467803846511ecdc2596446715e846642f941e51c946e500866a8de8f2e383847a4309d0d11ec44a11e874616a9379119c46615ec03227091ea47989062744467507946e119940251b941e15e93c21989dd61b1922616b9da614c9c261b584924299d0d1b5d41e51b922616b85da76946c75118fd63f6890651886c650d87923fd46c73f68fd6120c8c23f444676ab90924f8435b80386d60d68466437848263898ea1d986c6209982625c96f5209c1be04898465c58c9e80f8a2e3c78e7a209882a27a9831119d46e1b5947251194020d6848274383b61c787661969e9e3c79f060898d664b684650d6ccba3469dd61c68496743876e14c85b60d69c26426952d2becafa0114cbb3469402511947251b9e9e3c79f0632e50f7743909a709896224898863029f6e20f509b0b282b20b19e0e4269b851b5e00e43d90de06f98f68a3865a1b590fa5a59822924960143ec12288e96f543dd0f64899402511946e28b89a263d93e2162a1d143dd0f641089d143dc496152a28e230876e80585c23988fd209590ef3e0906518bd44a18b946536dcdb64ff50e74ba81224be50e33fd97b9437d75a0489771435c032270478b1739da50d6c122609975a59e8c4e06f835a57647070ee83c20f1878915ec57a1c19dd5433d79e04897c5431e1827dd50c300c941e511873667b50bf1c48d1a77550bb2de8cb542dcc9626244fb093859e13e50b31a8a0dd42bc24e6dd50a70f383ba0f49a52723814278850a31a586a25ad509f1a59015426c33667150971d387527364f274928f2651c478b788878a694509333d940133bc01a221c0da3e8420b296877a1df801a90280da2218cee082508b1e49db5381c57e3819331375cc5215f8a2a37550073dfa371384c71e40145771c785752d4c02e2d449af1589d19256c95a26b46cf1b38e11074ccaa0744a1700b8a153b3c15e91946d33b386d1420caca5d9507f2ba91b1262c98a4814c7b049947d0fec8560fe8c79416cb4a0ad502b48c88eb20a88e90a3c1720a38555408e03a240501f00688ba3df48eb22388e9405cb9683da2b1404c87a0064ffb006a1713fdc78677b4f4b19a86825014f2719f86824f04edb19d86824f84ecf19f866a5904e4f036a0690d1c4120d141b3056808206c4db74fc87864fd4b2325d8b227cb46f71bd94e118bc78650e41d31bc81d218b491f004815256a491b15992b9142dd566ff850a763449f1278ece13c8db6247891a7a54bbb2ee96ad2e8cb862e84e3f26e809a60f49eb22e89e9384c5ba64a4ce30379f1e1104c6b3168ce1282ca062828621274cc3a789486f47891de009486b0d88f81217c4e256b478f003a1910c3c78e5e6830e607886a1e3979a21794420c3981e31a98165bc8c5a288821e)) (q (ReplayFast.packedGroup 6 0x236891d2e6c2d63f249cf8c88fd1214c9ce2144b5b2d68f392e2c6327be4b1f12280c92c2c2125114ad706e88ee1ee80a529dc21a29d4ad3086a2f9227c66a22749eb2ed8ce227a4a77087920d292c24609081d24414a2f1bfa089285dfc649b498324f81b51e9c78628987a5208c98220849e728b89e51e9c7a63bc49e71e1898287988e1161c9e6161480b28a8809283c9a228a81263af8d4231e49d3695871125dc04a02948272099325155c32e6d2855525cd22e0489329256d5b67a0493753d80324d94923048830d246cc9e427489f1a686964ee47ef1fb97cd213ca869268129161c5868b496d5161c586213488327e86f2074886362487c9213e2d64f3482b4b7822a48348270849449208ca265b242233258c4e0889fa1202ca2e0c347ff2618c3d1fbd42604897a51e8d0e6484479b28da04e299478b220887e25189ee29947738c5965d1dad4165098b964ee46d77949b960e59ca11b4ca2a261a36914ec53a1b4453f2a086d509bc53e09b47072bc8b8d1bdc21e53a46d72a58b8d166c59a22688925e0411704582711b4ddf266c87e277643cb0ee83ca71c46c71de877e40445ef1118361166d78a22397ad100c01e04f422f100822e6f8423708d9b1a66182ee73f43e70f49f7224943670d983e5164dd267fb440308b84026c6457b71a9d9a0e59b5515ddb7e0e59c85153c3f252b453b14e9dde1f999ad150c89253f453b1f687de66d446f11b9e05147ddf26dc82ee66c450f64e99ba0e59969133c4e66d084ce6a044e713284e66a844571159df5130c5ea384859a4be448f71c9b6a0e59dcd118c4621da447b8c4829d11bdb760e59c7d118c4620af82d664e4467684839668b44636dd99b60ae9c19115dc7a0e59b71109c7c2420440b1f89081100c2ba66143cf8559ee10d9c36668b83ba68743670f08ee90b9c16615542db2d383f909ec3a2781423708d993a0be9b7508dc2e20b799b508bc51e0b782b2656416b1f8816907dcb0a2e6a2c1046c2422089dad028c46a36a8d2a8b140033ac8eb63b18e1609e80021dc4073028807207d80fa04641f77e09d0e0469b8603f80e669481f61f0809e08b8bc278382e20b98f8212a422f3058f7e0229b8674398e663b87fe202822e0b682b27699c261e8a07208f816625d41f704680e669480fe7809b8674388be77b82362f09e0e0b887da0b99c8e3e083c207d42e70d88d820ed908270942373058f7e6e19d0e08b82ae0b682b27699c2608f804a8b780260299ece1498192749422f78880e66948d8e7439c8e3e0a2bd07dc23635c8461046df8204699c66e1802a07d9e0208b9e0e20f87e62b280ea694803a01d8d323a18b362c08bca788422f2fa811907dcbf6046df82046416b00b8ac632fa2168b2411b74399c663998ee6e1802a0b78366780822e78387e62b28fca709823e05a88161dd98ba2bb84be160896e1eb87b20e09ece81d885a7d6811a3098ab905ac22e78399c66e1802a0d99e021f99d0e0b78aca3f29c2622f9dee07d816a69487ee3e0422f6e19d0e6718ada0f3822e0b943cf2b683666e199c67a39dee08b816b2b59e0205a9d0e0b7802a297904a4118f5276f8a7608693950d9c0ee6948be678381f60d6c8c222f41f76e18aca671803a74382de00a9dee7ef8cbe07d8d2634c8f823b18e86394a2ca7098d8278842e70b78b4612a422f7c58f8101cc07203e822d09bc54225d422f01c822e03f8336306422f743807263998ee6e1822e0ab82da0b882b27699e0e709804a8b787a2149853e21380a60649a8908bde1a7439b860e88ad201c80fe12a8c1a74388060d09dee00d82e501cc07208b826e0ccc2ae095426f0ca823a6719e1a09b8102205877683689aa3bfa1c109bc10203a9e02694803a0cc422f01c99c6743822e0ab82fa7cd9e0d08bc26e7df93467869e0e2b08d926719f3e77b9fbe00b8fca08b9c250ccdf3e05a9dee00b8e22285426f7df8c1a7439e1a78380ee6948c720d99c26723822f3608c0907fc03e2c9892501cd9c678680a26e1822e743807200a83a20b781fe35e8d2e1f08ad20cc807901cd9c608b80a26e19d0e0b79e1a0e881fe35e8d2e35c8da609b9d0e0e882de07f8d7a34b8ad200a80a203b9a5200e80720ccc21e29d42e773b8a7509bdd0e780816a11b422f6e199c678698e663b822e0e59c8e09b82ae20f82ba0b99c267698b1610089220dc81b60a78526525426f7869b8608b839672399c60cc826e1f08396723840a788802a03a9a5200e807634c8e562e1889d0ccc26e102888a0cc9dee7a38c050ccc16a786884612494f908bc22e09bc102780422f6e199c663998ee222822e77b826e0ab883e0ae82e67a388021fe9c26769a3ea2c5895a7e48542121a48d09bd9c600a81fe35e8d2e09b8af6789426f67187961f0807600e80ea694422f6e18ad267187de2118a1614e879a20f8ec22e28bd6788416b1f987de7839e8e77b40a380380a1050ccaa24d40a305080a25228169088c54e905416b) (ReplayFast.packedGroup 6 0x39ef11f4c06e4e693864ac928e4e741eb42c81ea3c747c705e80f21f1a37e1f48f9a4e58f9e12047d312c86a603c806e7c3897e28687d212595be573848a3079c611f4c7c61f4905241384811f4c7c601b897e4ac87d2006905612047d32378e3d1f1c0f205e84b201b897e499926a4ac926e4a380f6495920242c8f220528e8a1cc44b340c902e03c956a05e848249684b207a8e9512cd56e01b897e4ac821655c80f64e2417b12c95621f487c605e47d31a686964e2900a54e417b12c956205ea05912cc7d212c8c96316806e25f8a1a1fc8f1622495891fcc6a6832900a4e347d303c806e25f8a1a1fc8a623a49f8a80f958612588c21f447f322280f212584b21f4c06e40e9036561958e76f938e08589ce49747c7313957d12ce03e05ecf1e7c1865d03cc06e25f8a1a03c84b212589c61a29f0e122817a49a448b3138e5a7b09f8a3b7848905ec88a232947a238817a1f18b811a2cc4e3a48e9a7e28e8a122c48a158a18512cc06e25f8a1a1258c9612c93aa41b90720709faa402957e5568c5a1a88f1638e888a76f95ed12cc0f2052e1ca01b40f303c87d212c868a01b897e290814a1aa811e3288fea6f647d303c806e15885ba27195de4b586a655b44b303c8e2612c868b01b89c657744b301b897e052811e2718fea5628ce212a448b24aa06d07bca4255640f307ba00a02ca08a19680f201b816233b8c96271848a4158896272448b0709faa1a2956d07bc06e2719399071c21601b414b313897e28688ca28f972a1d784b262581ee1f48e5901bc48a62f848a052806e2319abe5f8406f193848a0528a3601b81e207093a901bc14a4ea811e1229d8601b8c961fc81c619f8cee22d881a81f9f567b9811625ea359206d04e40590551fcc48a169c0d6231879901bc14a01b9609052c06e1fc85ae169881a5678212072848a052806e28d93ae52281e24f29581206c5a61fc848a052806e28d82126b093ae3c381c239a8f0207845a71fc85ae122814a169872a4b547f3122814a28a8986088806e122a01e49f406f1228d0601b436b3c19ac101bc06e0da84891c0c2724e3436b001a27630e864e789406f1228b3e28d9b8e343a3ae0459d8630e8c56497959a25685a201b9a620da84a9122d6021c0906641aa1567a1865a122927634a96063979fd2801957a0018cf6565448b419906a122a47a802890657695ca02c80da04595ea23a8e467b08c5d1c0c7024e9448b12293a51c0c12257646cf06f8f191a1c6aa1d7448b576812258043832eb8d15063c3827e4414b4fe8117052868657e814a04595f628d81c20789062417a3861969d8612295fe3258c4e266a3763c88e8a7e8414b04595f612295fe418905e0018a3676195fa1f0899a1b393a24e09fae0709ffe5649272078957680f811e052858a4988f222cb8d4612a818e344800e1f890891b3c116206448b04595f612280063e2881a4e8448b1b3959212293a239795fa33d95751b3c11657d88721a1d3a2122c22a57e411704586ce0014117045848a4e884eb1afa2327ff81c252084e9045c48a4e895921fc8e5e1c0957655486861b380067f486da032811600389de57e46cf1b3821e49c47f31b3927237995fe1b3927212293a27ffa0fe55d46cf12293a280280b2418905e91e80da571830e33a902a579468b8388fea032448b57e80321b3848a1fc95761a2a22a56447f3122821637392711b3c032288848a085927288a959206f8642280903e55d849a1b3448b57f81e600c848a1a98cc61aa9576554847e818a0c5122c03257f899212292c255d448b57f821649c8c4e2648a5e057848a33a8f521fc481b24895f9122c5ba12247f391895fd122d5fa418905e711830e57187f212a848a3fa47f3263905e4189c465718b2e266830e068806a8f195f6226a2723a68e8a38a87f224b8819263d05e4189c46571830e122e0e24e881222269062417898e12a848a0258fea04ba03a22e8105263c98e33a89e1369cd920e283a67304d975478d966ef839a6c34d970e483aa730451f20f8236300851d35ec39a6814d730dc9c51359c3721444d636109eda2844d5f1aa9c610b9c23a89b84d9008c02204482e522bc0de3fe44e3408801a22b8f7d137d76a13784e21319a79350ca1a31e4d2b26885a237a43774318375024c0923bf4ca33138ca281b4d1b287970533aca1e286830d0a0d77250081225d642733268ce902bc28202b827133ee26e23f4ceb1908989146e1fe1464ce32cba0b5332cc4e85e497325c935132ec9b28fa4ca74d2922604893212becafa4de480f313880d31ccc4e325a412861482f7fc882e07344bb12e9d1930fd0967694a0f87d8e911b8c6e214d48fb226a29513ec11e13e416391c816208144eb13a88f9218c6f227e886269649eb12189e9260c942260495b1688a0d130c2ae13046c71b19d891e9c88e1e944e75f68959137c4de139416b0be81692b0cac28b2417305c8ce92f0d4da329463303f80e61b183cd127c632127491f))) (q (q (ReplayFast.packedGroup 6 0x30c9e5a2aa82e72118b8e79b420b07b801a3e880da29a41cf07381ef33b8149073c54a1de801a06e8cee154901e2e48f7a12588ba0018aaa2a38b8e07b81ce46b830e46d8fc645c899212288d21aa92ee1f68ca1073ca220018b86073889a33341ef3de8ab22a38c321dda1620969b09073d1924658d5e3f0417b052817a00c85fd05edb623f8414b47a89fe3f64143050873e1d09d99050dd021ce9ce5045c7da674410f0ea9b39032cda63649c5a0e69d4902cc73e73a406f01b93b6592868258c406f01b867a5cd406f502867e4fb400702c80ca001949a6aa810e8cd806e28890361b3902d043c0ca1a280b1001c0b2032817601b800608681cd032c06e04380ca2b48005032c10e03280b201b8142045925e0528c6e3a7414b04380b20328142045814a49b927a02c810e0328142045925e01b89925218f0e7f092b249a414b02c810e032814204584e249e80b204380ca05081164978f4212a806e28094864968f0e9159fc223e9265050ca5628e88ce072a25a56986c204d81423188179045c10e01b82163e7899603284aa02c8a224e394a23c39fc28a4811631b814a4e6a4564ac939d052c06e4e5889a4e6411701b82164e3938a2808519032c0ca604806d043c0ca01b810e0019ffe13a8116560959e2809609045c1167ff81c28ad86da3a8902e78f90262c79951045c1c2032801a91b9079043c0b201b821e05240b301b8a22045897e0438006087821a19381ee0b9820a4808e5e496849e047926a02c925e85781aa27b889228540b301b86f227e87ca2e480b2036926e28392b1127c56601b821a087920225f849e13c925e1268881082c2e6043800601b8a22045820a086897e4e684b2047972a38f9ec2355939d12cc06e0868a220828f9a3e7a3c9082c9ba01b821e08681ee055984a397820a7da8de291e811e1589036127902d0b9c11601b810e001821e08681ee29782e64e59266802984a03684b256142e7045806e043800608789c649a811601b89c60438006087821a07b806e297939a802984a03684b256241ef032806e41e907649f93ae91e95e227195d1043c1ee04380ca41d907a01b811625f95e227195d28f28e3e04795f219c9729043c1ee37381ee045806e25f8a22043a22a0b986ce40d903a56289c6561855a4ac92a2563455b3a68e8a1cc95990b9c8ca01b8a2228f956219781aa32681be3be8f0e3a08e6a4bb883a55b410f04382e688a938d0b9c10e4e2806e28093a907bc116032806e0b9927e582821604993ae5c081ed0b9cc3a04587025d4855a1af824610082e5156c1163d096aa15690711c0c06e2328a2228f9ffe1c0920288a925e52181aa32681be3be8f0e3a08e6a4bb883a49a47037ff806e085a22a1c046bf045806e5d486be496821609c938a21895611afcea214685723429dc5146e1d601b44e301b926a085939912ae09201b41ef7ff9581073c14a07b417b2ee8955057df42871414b0708a3a72781e23d08f3e91d40cb05280c903cc5a23b840cb01b80f208593aa032811605785a24e6a25a04d8c4e3e689965c2a236224889a2e4939e1389395057c06e03c82164ea8c4e4e3814f168982d052c0ca045817a00180f228e81c27ea9eee0788cee81d81ce40da0fe40b40f303c926a05780f2053925e1a6814a01b414f03c814e496817a00180ca045a25a908813612a8f3e01b99aa49e8992313970a88d88922268b9249b84e2499414f01b8a1e03c815e3cf8f4205e8006032811675b8f1e3ca8e327f088fa49989aa870808a1ec849623089f6204926e1e0a0ad052ca5249e40f3032811605e800652680f205e800603281166aa949a052986e0538c5a05e800603281166aa949a04e8fea12aa33678f903615a85191a2deca07bcf9a8cd417b01b821e086815f03281160528f423cf9f56480414b03281166f287760528f9a241414b0329eca04540f340b903224140cb01b80ca001815e05280f2522821e3bd9259052c17a03cc0f205293a9071d5421ce92d505ec15e072a046196a02a52280ca0018c963bda00a036806e54e9572245956d057c06e297815e05e81c680281ee41b907291e80da12ccf5206a41ef05780ca001a37a3c79f066b041c7032800605780f201b897e69793a905ec0ca001815e19a806e18e9542703415f566814b032800601b80f725f8a1a08840f30328006086806d032c14a03c80ca05e9265032c0f205280f6032806e16e95ce071a15a561414b032815e03d806e085814a31380f6032806e28688de071925e1ad81ea52481ee1e384aa66a8c72212970a211926907acc9625f8a1a3c78f227b09f063a296a22178cc1071cc4e25f8c9e06f869a8d08f1e3c88dd27b08e8a5a8a186217a12905ec1c603d414b05280f70329ffe03c9396057920201b84964ea848a7e740cb23784b203d8e927e29d6e837865a1259ef21a2800e03293a903dc17a03c806e2979f0e1f1821607a939603d8f5107ac4b201b87c6085817a25f88de07a87d21af80ca) (ReplayFast.packedGroup 6 0x399aee68280be6cc419b0ab82561258196023819a1d982ae001819e11e841636082ea2228bfa08842eb0418b568b7853e303419f1258196023819a1d98d0a00582ae0ba819e2f889ce35b8496001824e0addb826ee83a66cd419f0068e8e614819e020809a0399fee07582b612b838217b8c0d0e0cea62c68bb62ea891d0bacbfa03f8e8d066c4960ab874e1ae98b63a9819a40642b70068192164419b180a20d065c2ae09582ae06581990a6c8c2273419b12587660018f820668e62805419b0018f820dc98b60df84220664197006801612582ae00181960a5837e2dd84829008c0e222822303f865614741977ce8bc6023874e06584960ab843a082c44214f84ed065c4960ab800605481960818be22fb8faa2f1843635c8b5a0b280e68a082be8a29aee6829b3217980bd081cd6600141971258e8e0dc8be20a54153622988611e81062fb8295023c4960ab82567f9875a001808e1ada42e0dc82963d68be271482b60ba82f61519b1a1319b11023c08e02681522a48aa208f9059023c19607a901a2a5808e2fe82b6104829d023d01a2df8b760418c0e398841e900a37e7ed808e03841972f88bee0ad8e1a0414153006809a02080fe08188da0548ee606581ea4068b7654341972f882b60fb82a60a6990a2a695ba1ae819612d84d9081c01a7fb41ef15a859e5b441eb0a581ee00140530068052009407f227807e50941d317a8e1253d416f006970d005c20a0059162082801605b8f5e0748a5e08e824689b82163ed8206133416f08280160748ab62a4816e30da08a196a43245481ea45a82073978a4a28090d107ac1ea81b416f082801600c8fb504cca222648221005ccfa0478016074801e086840204c813a05b912225f972a0819ec24468d56444416f074801633e821a10081322a48ab604e8c42822865a05d811e0078c9a7d9820636191ba0c384aa24591de05b91d628090e904cc1d20058cfa08684021938a222ab801e2a48382326821e08180062e38f6e3dd8b8622498d62148131100cfae1008c9a047813a7d98fcd005c1d20728dfe27c8c92005821a08781e23cc811e193a35e80c8fcd005c20a07484ca0728a5e2ad823a2a48246005a03231084cf3459fe1005c1d208785361ba86e2005801e3d18f4e0818f7631a8f6d005cdfe32489f213281ca0078016193821e0788f92047813a8d7886d12acf4690c90a9100c21e3cc43830878f55074c242091838212a84021338fd6074816e44a90f233d91e5133c22a479416f31b823e09186fe05b855d132ccaa37f44ab082915a100d34e0e0c20a12a838210084b23ed803245844ab0e0840212a84ca13384de13893b23cc44e334a8fdd137c21210084de6af822a3e144df0408381133c01e85989661338c0238744cf007a16625981c228d84ce75c44cb100838213284b30708d3e25384b1133cc026af44cb3f9820a45a822a47d44b30409ee512ac20a0908246196861a12a916a44d8b8a19990fe5528fe512ac242091865a186820a11f91061a386961a690d2423a3923ed447f0908246196861a19f868219d866a4218fae8e490c9100c20a10043830828382100d15a47b847e0828402456447f1a0867619a8fd643c948a44a440346999ee4794383090823a0a58a362ad8a920e089b62698c4210088fd0f8cc8229943832998bee34742e713784cd0a5c512001420b001824209183e2195823a122820a0b9838233f9b420e58bf2719420b0068242091861a2ad8aae08e801e08f8a92082847e42184aa1d589da0a590ca140850912ac24208f8e7277543e30f88489127ca922ab8b8d0f8c0061d486560f8448b00184732ab824208e8a9207343e3001824208e82466e19d7e7238f8213283861d28c3d082c242091861a001823a08f9d6a7179bf26d083e2082824e42184723ff43830b9800618f8242091861a08e85f6276875677542e7001863e090823a0919c5e6bd84ca71a875633f420b08e824673341ef1d48d95073cb8e144417b1ee80d28ff414b006847e3fa80967d3828a336401b05281ce00687766f2a3568cf894e91c8179052c20a073a33e07b8149082c00607387766f2a35626a820a3da8f72094c8fa4878e95082c1ce8d5894e001820a3a59f06085801a91c8d223f1420b073a35626a894e0068216082a4723f0420b073a356253801a23ea4723f141ef073a3562538a3a2aa8ab220b9fd232d9cbd073c01a073a0d607b81ce2ac8a8e30c801a1df8aaa1de80062e388b23d88f7e2f786524c641ef07b801a07388b23df8bb62ac8a8e30c8aaa4528006344837a2e39e26732839a79b41ef073801a63488b23df8b9207b820a3449166455916e450a0226758c8d082c01a07388b22ac8a8e30c87762aa9e5a0b99e6507bdf0a073c01a1df81ce07b820a459915645289c645082527ed8d162e48489082c20a006838208a88863f14383407820a073801a2e483822eb848b07b8ab22a38c320068776796848a79988d222aa0bd122c7762ac8a8e)) (q (ReplayFast.packedGroup 6 0x3248ed22e48cde02ccf1e7c18ff1010ca3607081ca07888c6387a01e04f81127b9893e1c78a4e010848603886de2e984e602c40e31c79cde13885cd02ccc3a18698ca02c404328d81c207281e22318e1e807813e04498ce7b9893e001871e33484b229380e206d8f3632480421248bf238485da0958579010c71e33481c212c8a3607281e20018a4e2319ee624f81b614484fe387a01e04f811286298ce0388c3a25e894e2529f0a041867201a80a62af8b421559c5226b82ae1968cd21c78f5a8bc8b5a2c184da2cc8eb23b1827e09d80421148321136cc4e86e44b30728a3629388b6520948a00188c680784b27b9893e35884e617386723d68a822a18bbe13641c328d8cd2293855a07088b600188c612c85a67b9898224f81ce0fb884e19c455b80788c67c28e1e156868219a8f4a4838db64ff8c4e16b8849156c12a67b88c67b989463879f0a1e4812a334871e156940650e946618b863a772a31a1c481ba516455b334812a80788c67c28e1e1e4855a28d871e18e82124d093128c687864cd89d2772455b08492dd02cc0b2768405b18d805904ae01e04a45131c5a0c104aca36334871e293866607088c612c88b600185a67b9893e35881ce0fb86722a08a862a28bbe04a855a32d85125228ada1739296197467329382663538511073ca9208e8aae07346674fe830e199921a3258c85199d3fa0c386820718825164c75e1ff8722332433b3ee99350c9c592662432319983226459a36689832e0e49a090c8c32268a991a0e4832668343230c8833a6438392644466768e991e0ce9a3d197c5d63e58f5915ec57a1979af20ea9c6d197c3920e69b5d180c61642e45ff17f985e61d83a661a45ff17f839e0ea98b117fd8da0e898a50e5cc8a35f98da0e5986917dc9ee33545e7179969d15ac56a21d45ef29388b20378a3661081b62548f6117ac8b21e245e774a93c5037c8b22ed80de1e245c31709d3516ec5e617a85ba64d45eb0e883a664e45e7665994a0e799b9170c3aa6c945bb0ea9985168c8b22f898c5167c39e6e545930e7993d162c39e6e4456b2519ee5156c266136df82136455352a9236087821252c879a4d6454b075862914dc6e634544c325294d5074c4c207443eb7539c560fa9bed148dbd60f49cc5147c89a224942d10ec5261488439146c0d61b1404f013979d140d222087946113ed3e2087920913bca7650044eb08a9715065c1960c344e3176894a2538ea9137df5a2bb8b8d12bc4de12b9d120e29c9112bc3a612b44df7739c720e39cf1136cae630344cf2b187e22e644cb114800505fc88e1e18a2623288227ae8e2e38d8d5a67d817e23944c70e383867739f826da44b735f84b60e2838661a44b762983926174073195807112bc39a71244ab0998a864064483077a0f911eddf66dc83a273e44434a38ad510dcd0a7ac88f22e78379100cd820c68c09006c01a8f243ef00692990f3c01a7d5411b00681190e0c01a0f34333006a1550afc01a216428f0069fb109ec01a2db420f006a38507ac01a81d41670068165075c01a07541b3006a1c105ec01a81f415b006a0e1054c01a3b9414f0069fcd052c01a7b3412f006820d03cc01a2ae40270068025023cfee020808e609812e513932a7ff96fe3148a220538c7a03c975d04bcfee6098082085932903cc82e0c3408f02389a23fb80f204b94467ff900a5bd967a16286a237a412f2688006168880e19592c242d92fe3b796f60c3975a36ea42289684fa54440f30018c4e0238c9619580f1023c006023865a7bc856204b830e19586d104bc01a196a28e7bc84960208f6e001a1c27d5801248686aa1a992924ab86b222b829216d930211192420958bce1958b2e42b408f0208fee4c8800681b8f1e7c186564bc408302385c2020408f0069ac6023a3c20208016120812e16e8562001880a052a37e2be804681481520c393765308ba254a41538618ede7c186564bc8d22546414b2028656052953654995062799515052e0364b8a0528528ee2537412f8f08c3a00186563429e25020c01a05e812e005802605e813a05481b224f894230e81da07780827e09f5a2e38a8a39f4083125875a06c8946020815a05e801604b8152052820607a88ae1048065052c0160548266052825505ec0168cd8179054daaa054817b3fa825630e8515054c4960069aaa30e876e800801604b81ca38981de0099fee06c8dca25081b609e8256054829605e9f5a20d88d6746427b006801604b9fee37281de389802606c894206d9aaa30e876e0018866088c6564c6414b0068a8a0258eee83a812e925814a0a38025052c01a83aa0e20529fe67bc8d0a1c6420b0258255067c19e6ea839272d419f0ea839a6c0419b0669b7609e9cfd066c19a0e783aa750419b6ea83a66ca40bf0e29931023c0be16e808d065d462048983902fc19a12582ae0018332023829602f8f821d38bc6082815102fc332066819617784960018f820a5971231f8b5a2f88bc67148e8e0b282be) (ReplayFast.packedGroup 6 0xd183aa0939be268e842602943471959b190c0c0061c783a20e99ada36f9a11081c6560a3400f01985560048392081800e02181b1081c50214a8502155875a004901a2df8b7a07a8005019c50215580660c082060d1835e081830200485560e4800e06c8bfa11d435f081830200485560198392352835606c800d081c302140855601981c20819eda0d783561d39f450d7c50215580667b682060709f46140855601982060c0874e1ad835e2fe81050d1c3461d643031408012155806607083021d3854214b9eda15c80820e485d23088c3a2b7855a03b8bda159844515cc006019801215582b5159c29206c455b13b8105150ca0a7c7452f14b8012019855600185fe61e81c21208b12135452f14080660c0874e0709f460df4303155801201985021d6901a2de8b7e001855607ac5fe61e81c2057c4820734067095852e1408556004839200383027b482667d08a860de815e89881ea04d88ae019452f140852b15584aa1d645030018556004833f0a582237d082210a3dd027819a4a36f9c1d023cd0a02341c314b85023098556001a24a61e85fe7bf8542044833e86381de8288616818a00214a828e0e1852207087ba23d45431408c267bf8e66078452f15580120a545030048501148defe078811275c450f32a9dad140c55600182b714082b60ea83a27424503751800513dcb8651144ef6248c0d133ca7e0fb44c71d08dbd0ecc3b2382874512ec4ee4fb43c714094190eec5220f183ba70d447b7529d0e6ce83aa001443b504940e50689c6507443727080324de91fe24d43cb0f283a20e99b7d102c4223a943cb784839e6ed439b059855d01fc04e504406f01b807e198889e179439308e82420a543877c68a110d4ca3629382960769ec60918a11042c47a17083a60e79ba1014c052042a005014c6f2801805265742e714b82e60e683aa6c142bf09382bd0cec50e15683aa0e499790ccc5ca0bac0d212e42ab639987e0ea98fd092c24a0aa82ea15643230c882320ea99fe69b9c3279a840a79542337869e0e77b9c2608c99c50c8dbb26e69aea65382326ef424b0ea8392092846e0bb99790bac2d613342e715d852d07bc1ee163859615994c907bc1ee53d857252e42bf6ec9aea0b5994d0aadae66ea82d665241cf0b9976906fc64e1909721065cb762d78295064cb86786418f15f92d5060c1be33980b618740d3145811274640131258011011c81662e84be1ec81b1004c0067e080121d998b63e0401306080120118192076811e7e080061d38d1203482420d88b6a7ce833203980fe2f18b8e1118aea0c5897601282ea11082be14987d61888c92063819608586568d69b820939245065c6566e09a4e77f9e1e09388564dc418f32981961958989034c0121d381827e0800603481ce08340473fb800601c801606081da0049f82158874e08380d20d89f3a0348b6a020801614f8b8e10d8be22fb88ee2bb8816041841622b80ce0d38e8e04d810a04487be2be89be188893a0298046312970902fc33a0e780bd060c1822da9f821c98b8e2ba818e0aa80120609f3a2da8b8e2ba945600398b60d8824252587662fb808204188ae12885d10aac0120609f3a2da8b8e2ba9456003853e62d836203996ba8a394962f184461498b55063c1e27bf84d5060c0127e080060058072034874e05b413f0aa818e04f818202fc0be64d42ab0aa83220608fb10c8cfba0e199690aada820609939063c39e0e49a8d04fda760e29a71004c13e155986204f872614f8be2155907e0059ef2004900a1b286327bb82aa0d49f6e10e8515004c13e41f9f82004413f7e0872641f851610e8761034c57a41f80130c885a6001855615e8be271481da07784b661681ce1c9853e2fb8c7e2f18d0a1d39f5a3fb8082004861a868a0c204481c228185b6149852a04f802613d8b5a06380a6195a289029c0462be8542023401300181ce07681de02084b66168cb6284845227a80d20398902401801204d800e02940d3020800604180d206c800e7c98b5a3a3869e17c9b1e13183c9169c5560c8857a1d6872610ee0a27464323145855615e94561d38d0a2f18be21c984d67bf81e28918006714800e020975210e85263e3869e6c783227254543226854115ec296155c7521d59ef10ccc3327a644b36e783aa7974067251894e019448f12c848d119da3211983aa1554457115857a0e683aa6bf457b72b83926e8455b64c839a652455735e9a3114bdcba78483926ed4513083a165138d842103837111bc19e11b44db1c9a10d133c39a6b3447f11f8f81131c3220e79af912cc4b20e683926e244b36be83aa72442073ea820511fdf8203244537b1a22e0a5417f267817d0c8c38a131427f00b84cd09dc88e1fa424730b8601070c52e30a412b0918c2603c40b31948005010e00e1c78cd207084b204aa01e001804211f8dfe32480b23f782123e140b302ca375038c056041404328d81c223181ca0788e1e001a01e04a813e044804217b861a18a865a)))) (q (q (q (ReplayFast.packedGroup 6 0x2380927868bfe04140e30249e1a2ff808e0388035050c2f20b79d9a3719b79023c0fa03f808e0208c0d023c03601280028b3841a095829500dc002707803666e81427788806781808e74080fe30380e66928dbe09787360a5840a773408f0239c1d050dc1e00d99ba05080fa781803666e9d0206580e669241970b28ac62c1803666e8e523628e862cd87da03f9df5050dc1e00d808266e408f00d80fa66e403700d82c60ae82d67409b7a0ca9e0500dc00202380361f081427789f3e7a39e061f99df62319e1a3008bda7408296784879631183e62a18a8a0038736773837e14d8331050c27e1f79e060249df5023c02e00a808d00dc03e000807634c8e8600d9e0609f8d9a023dde20979b7900dde1a2f38bfe78481fe740400312480020239e062d18b421e59de20249df605099ba1f79b7a00d829674083920ab98da63781066249e1207f9c1e0c68416015a2ba61081b20d441430238082781408f12480022ca814203f80963068c0e00181960a58d820238349050cb2a0509a4a12480020a59b7a740839266e834e09e8d822309e1205a9de21e589122a181b20a28379050c492000829603980ee15640932fe9e19000c0061249d020af9e0600099ba03983060cb9a4a707814236f4003024800277840930af84920e4a0da7cf88c226a809206c40030af9e061249d0200080ee7869a4a2f682b5000c4920009d010aac3c20aa42bf1249d020ab8b460cd830a7a399ba7079de200f802e7868bce2fe9e1277d89261f78b250adc16a78442ab11a9e4232f427b00a9df67818c0e1f98aca2e68d82707426b0b0850637742670328f822d78705094c64e77f42337d083da61684b61178b622d98481089c1da0f8415f0018bca03e80ea04080162fa8b8e1218bf20118b6a2d9879621f86567239a52788853a78083f22159665046c1021248496121800601a82660aa8d96640812a0de83026109eda31d8c062a9848287785160cc85da3b3a40101ac0060058a8601a84860de84920958d9603e80ea04084921218a860de80062f28bea2bb80461959c8e6949e2214e883e153406b09a8a8a2a1837a0df806a806825101aca86001837e072837a70f823280380162ba801201a88c222e817a88b98827f882461818c76057864a09e9dd501aca86001837e072837a2b68c162eda22e08c988270f8aea7f8824631d80168038012624810601a84221469e467549e661cd82268038006005815e6f0811a27388422568d51094c2523068c12020828f6248105094c2322a180060df837a00588c203f80ee05e828e0948bd22b783327f884a21b78e6e00942530eda00e3028422360a2860af847a0c88736275936609494f10a3cb420d584020d342330018a860de83b62bc8ae62bf8c1a30280fe360865608c426b11f8005057c43a00c811a5ef412b3a98d95028c74202840037df9f427829f820cf82662a19ed27df9f427e0837a0ed855a77a82662af82560ab9f7e7d09f8203999e22a78002050828d000dc2204a87da211800104ada461319d95000cb060008b35046d1625f189c20a6978e27197a1020c0fa00180fe0cd8296020a20e2c38c120658d7610881ca0ad8ade046812a18840830c78bce00380fa0cd82960e480e6020829a025a40209a4083001833603e82960d18082001833603e85fe0a58b7a61e8b7e1208a962a18392201815e145835e2d28df6877435f02181b27bd4347003833603e831e2f38296039826b0de837e345850e54886ee09a431f2f380060cd80fa61e829617f80fe0398a368079f0a387878a06d83467b183520df8ba6111831e25d43532dea1de12085150d1c342900808d064c656064425308681e6297807e08582524b9431706c81367fe424b092846d0c0c1ca0dc427b1cd9d0d096c3ba0fa42275ee97aa224830d081ca36895852107ac94a841414f77e83aa6e9411714f8b8e0538b9e33c40c379e9941029c0a66739e2a1f89e31029c0a667287e678b40a71f78115023d9e200385ce03e85fe0df81ca0de80fe1b7808e1439521023c00e3459f0a7b98a3603781e20d484c20c58975020c08203e80fe003808d020c0820db8b7603e85fe61e890e06d8a3601940832dd80fa039800e0dc8082111831617640830dc80fa03f800e02086fa023c5d62dd834230340832dd8b7e2de80fa03f82420199f0a7b98a36320827a5434067345800f0038502155801200180661d3901a2a18b7a2df825a07a4067155801214080660e4816e003875a0958006155a28607080fe04280e602085d213f80a620182060239b2e74084d2735408f001871e023839e69281f20f580c200288562f383c9030cd36368824e11a408f070871e6de9a1a6d181f20f585e21ab8dfa34e8d6a089808e224800b030800a031420700185568a182060e883a66db9a122118301081c006155a2866c888460819a0a0c0c1f2023c08e51242070ea9a3a07c824e4db40a700185560428fee1c7819a3428c0e3a98d822ed83b60818302) (ReplayFast.packedGroup 6 0x381fa30e81320499436074943e24c825207fc51e50a41fb04c812650d81fa087921507ecfbe8cd41d33ef80f650c821e8cd921504cc12606881c2069813260181ce196867655296e5073cd2a4c3413307081a204981a604c81c70879315069c00e3459eca822865a0699aa607381d20719f7a5d341cf5fd98065d1863a55041a7822865a7b281a65b997f6063c18e60141a7822865a7b281ce06981d304c97fd069cc5215fa08a19692d65c2889206941cf5bb81c65b841c304981a20709eca28b984a07381d25b896a65b681ef22481a9074c57e3148cf63409739073d7465b98dd65fd41c304981c239796e608792a9070c4fe06b8cf65d1821e4b241af00386f231989fa2f785ce73741274fe81ae07085ae50c804250fa01e7a481d24f481ce28a86e684f864e049849a13c41d328a8c5231e41cf09c93f1070c5ae859811e07081ce88181d1073c1ce074c0425ff41cf859811e164947a5bb99f65228f066b0974d070e1660478e5e07096e2436947a01499f60da96a5070e16604785ae881917e0148cf65d041af8079e924c29216859811e164947a4c59ec23978ede4cc92a9068c00e5e0917606897ea5fb81c25fc81ae50b851239786f25b78cf65cf41c3003978206880425fa41af003978206897ea80782124c141a300381ae5cf9782068942e45d97ee0f3948a5f994825b7966615f866e4b588625fc41af068942e5fb899200391765e083ce5f997d26b0a3be3c197f23a28e5e4cc96dd068c00e0869781062cbe22f98139059dcfa66187de73d415b01e9be20b89ad902fcc7e71487e602f853904bc1ca92740c7031854614c812d04fc89a780413b77b99c61f79e01006c00e00685c6003813e04e801a05693ce06b96cd056c01a04e813e13e801a04f82128bf413f04e813e003934e010818a4fa413f00381ce4f3413b005863204e81667bb8a5a077800608380260e088da035988a03a8256138822e3d68b5a0b380bd04ec00e006816605b800618c84ce0e080d662280ea0b49f3608ba08e3d6813e1ce92a5006c01a802813a005815a03981a104ec00e172401b003801a04e816630e85ca07b844e001401b003a01e07e801a434821a3e9401b80781fa070a33600681d107ec00e4f884ea5b341d307493de4f4933a4f941d3003821a073c0325b441c300393d65b1822a5be41af08592a5062c0325c74167003816653194ba010934e533416700394ba059821a4d7416700394ba172864e05981ee7b28261059c00e52e821e48e403b6619cfe62998aa00083920a59b1a08d802a15688ba23080ee2f69a3a741803a0439b221f8a21a2b0410f0038792311879606c8a3a2a181b60df8d4a0728ba60e18446185818a7464073119845621582e5004c9aa0c5400f01c80120038006043816612a80c9065c86a04341670038765054c0aa043c16604381526e1410f043a459059dd0e0439d49054c3a200040731558072001410f0e9810d050c1ce04bc23274640e30928461031c53215181cd02acf822da80a902ecd8e3e040ab01a8b8d024c0921f7997e0e29999024dd2e0e29ca5023dd3e0e29cb101ee28a73f82b26dd40770f4872e09a40630778a7d017c1fa1038375015c45a001403728a9eb5000c07674080ea00d8002015807674084868b39e120a88a96017808e018831220599ba7789df61f79a4a1ed885659983f20de9c8101dc08e66e805e778806277d87de015802e00d8002112807a69280aa61c8092304841a01d40ab66e803a1129de277d87de00b9e062058c0e0bea2ce32f83b610b841a2ec8d267739c825428d3602a82aa1a080b9024c03a2f3987278483b6215814232f8d2634c8d2e34d8e5636c80c6228821a11a407b112806200d800210c8c0e39d80777cd8295018c05e778808e66e800223188c20249e1a7818c022f687e22b19d0278482fa540a2ca3ae8d2e00386f601e40570179de202399ba00d805669280620249e1a7818c022f682b6740406300d8056023810602399ba0179de277d87de00d80566928062000844a12584860019e1a2ff8bde78188167848eae21594fe59997820bb82fe0ff83b1017c08e66e80020389e06017825e03a81026de9a4a77d802a0bb8aca00e87e601d8d323a18b362c09e122f78119017c0e2781808e66e803608f800274082fa054805e0598c1a303800e10ca2ce36b89621068bb21499dce04b861a71994d1059c05e00d823e23081b21e4405f054808e0388036000806201781662309e1a7cf800e0a5818b1e58a860de89d60a485c5059d9ba6378189054c08e66e80e27819d020be803600098de7668166018805e054818b0629b7a09e8295062df3e83681ea7e44153766808e66e803608f800222288c21e49e1a00381529068189059c16636b82a63038a822308795059c23e097802605980d27b58c4607381ae4d181c207440e302399ba00d800263698de2c59e8e20087fa7868bfe74080e261ca2e609b9d9a0bc819610a80d6003820224d4197)) (q (ReplayFast.packedGroup 6 0x34e800a00c81f26da85320a987b60a2416f7db9a1208f83627ce841252081d66da81f209c81fa110415b7c2805e0268319050dcfa73f87da73d408b03e80aa022897603e80e603f8bc60568b6a0d89f3a2e384462ba86061b781a6746408b12780fa03980fe194808a05481b20098bc605b8112083814105bdf6e1c9a10e135851606984a21499f3a056c43e0d99c520568311016c18a016416b05a821208784f505acb8602c9321036cb8601f40d77429a4e77a9e0a787816a67040bb205853a01440b3486821a092406300180e603b9ed2018405f7bb801605b838203583ee03a80da18c817a06c80060179f820d898ba02c81a202e405f017a0da018df7e20580521958539017c8da29684520a5805e0dc860601842232308051081cb3a03c41a300182962f898ba02c41571ea805104cc2fe068a28503dc9b201440df71d9c7a1f787da65a9c7e0cd8be2055406f22c80f601b813205580de7b98ea6251984221d415703e829504cc5ee22c8e1e22c81321e487aa32e413300188a6014806e03d833a01b80f60a588b211580ea1f987de1e28bd61b5406f28d800601b9f7e22c80f603a80e6156822101bc2567df80f622c81563038bb601b98d208e8ea604188b602580860758a66251887a281854a04c8205003c00e12e431b00384350c5c00e0f1407f003807d0c4c00e15443070038f95013c00e013430300389350bfc00e16142fb00384e50bcc00e1da42ef00387710b8c00e1fb42df00387a10b5c00e16642d3003860d0b3c00e5ac403300380310b2c00e6cf42c7003a2a90b0c00e45842bf00397a50aec00e53b42b700397950acc00e50442ab00397a10a4c00e5e7428b00397b109fc00e5ed427b003965109cc00e505426f00397b909ac00e5ef42630039365094c00e53d424b00392e908cc00e5cc422f003972508ac00e4b1420f00385d9080c00e27041ff003964d07bc00e59541e70039659074c00e4a241cf003965d071c00e50841c3003941d06fc00e50641bb00393ed06bc00e4ee41ab0039425069c00e17541a3003870d063c00e5f3418700397c5058c00e598415722ca00e2f7878901bc06e22c85ea2f78a6d01bdf7e03d88b23038bb66348372001800e297879a01b871212b40f716880f504cc00e18a8626129871503dc8b26318bc62fc80f67c488b222f800604c80b21c18b6615a41330378361049c00e17340f722c80f62f180e61e240f722c80e629c85f629b40bf026805102cc0be02bc816014405b1c28bee14e405302c805a01481264b2405301480f64d3818e016821e02b931233d92a902bc0f639780ad049c05203d934e06b40af01680ae48580f601481aa63481ad016c0ae049815603d8b3e0638a1a23280ae049943a26480b24fc8a3e014863a3269ac28d78efa3c38f063c28f120479fc239a8e8a3678e0e7c392ee4cc80064f4953250a936a211883a16a845a0168e8217e83ad049c0f602b80b201481265d29002070412703d9eca0148b3e06380ae40081a204c97fa07b97dd02bc05202b820d03dc0f60148162063a01e4c58212058818e03d81266024163014821a01480f650f81c629780f6014816206881a660240b301480ae02c81ce02b818e01480b221881fd02bc0f64d3980a03d934e807931602b81270498051055cfbe8cd943103dc0f63348052010820103dc00e3348052010818e03d8d16463974a08793128cd9f7902bc212014c00e5e3805200c940d014c00e44f80520f39785014c00e5e380ae5e48c4e014818e061815635092e5061c00e5df80520588599055c00e822865a014818e2868c4e2648dee29897223a69aa63a287325b040af00380525df80ae400859902bce5e003977e44f83ce5e1978e5b08c52014818e6258d1a04785620618b7283a92e5014c00e80792e65df80525039b3e5e34053003978e0149792003a01e4b9913e144865a34a4053003a01e4b9a16628d913e39780525b085ce5c880ae06f856d03dc18e08680f6074815691c813103dc18e086821e3d992160f380f64c240b302c81e506bc21e06340b302c86f2822820e06b40b3083818e04c8dda4f480b24efa3e225a81b902cc4ca19b899202c8e05083c21a06341e700381ce07981620838203003818e07381e6058803207441e707382020798131083c03250f4203003803206a41cf06381ce07fc21a50e41fb22e8eae21f87ba27b925207841cf602818e087948a4c496ea3618e4e31697de59c9a6a068418f003978a06381fa50d418f00381fe5d181ce07998025e2818e06bc13237681ad073c1fe5d181ce52296e5073c00e601978a19d980606381ce600418f003980207f97465e2820250d9aa67b2a08a5b9984a5fd865a06341ff003820e07f9435083c00e5e2820e5b98cf6600420f0838e5e601420f600800e461978a08094360f392e2697420300381ff5e281fb08a980106ad43a04cc12604c943628881aa4f4857e31481fe5c141ab04c812650d81fa50c82024fc81fe06a4203) (ReplayFast.packedGroup 6 0x1f40af3069f6e05440831b9800d01fc0ae020807d02ec09a00e4093848800d022ca3603d8a65005c90e003c05e024801605d800e4d3801602480ba024801605d805e0108089024c23201781ba005822e0858121005c0160178091005c016028c0d60014017030805e80780168cd93fe02880be4fd933a50140d71958029030e01e0288006195802a02580be03f821a00e813e08b40bb08780a30178281014c0528f980a101dc23a01d40b3077822500dc98600d40231a48181007c01e00840a71f08791014c81e01440a32048051027cb46014409b0278051024c82a08a408f1948029022ca5e0b4897250282ca5de408365c87da1f9996d01fdcaa72887de65d402f205805201f808200b998d020c7da1f9998901fc81601f805101cc816014802a020807202287de664839e651408b1679d21020c816014802a020808a1f9858a00b408b0c98029020c7da1f88a7901fdd3266487de74840772b982067cd40736e7839e74c406b0c582c64cf821209b40630248029016c08e780404b29782de0108971011c9ba01440330cb81a5004c0323008bfe2f78bf2121800612480ea00e8046012805a0908012101405b03a80322f780061218bf22ff8c0212480fa00e804a097805a014890207a80720e580621e789aa207896e25787b22c880e240381b1018c0322fc800612484862f78bfe30080ea00e804a097807203e805a0148902011805e2a08a922bd806203883024dc9f0a2738081018c29e14c8546746405b1f087962a1837a0ce84561f9819d012c0fa20580520168256012405b03e8256205805212c805a0ea80c1016cace792404b01287e61f6993e0ea99dd012c04a0ea9b966eb99462d49a15012d9fa1f79e51011c032124803a03a80062f78bf20178486011804a0958059012c04600c849200e80062fc8bde2ff8c0203e80ea01284867ca872a610887e2058052017806201a81f20ff82b209c888e0539e6101ac48601780322ff8c0212480fa03a803a0128bde610887e018872a2058052648992601a82720ad86aa0b5934e09f406b2e5888e22582be4d38291018c72a205805201881fe09e888e64840631ca81f206b404b00c849200e80ea3008bfe2f78bf20178486001825e012805b11982e607c83fe1ca81ad011c49200180fa00c8c022ff8bf21218046097848e012c2420dc80130de8a8607287961e7858200481e1011c0a602b4033046806a057400f0038a7620c402f74787e274c402b00b802a2f5804900ac02a011802a00b810203a80322ff800277b99c67809a522d49e21012c02a011c02e04080b900cc02a00b8bf62fa80b900ac02a00b8486124825e040803a63998ee04a8d963018ae216081b500ac02e00a8bf62fa84bd00ac8be00b87b21eb87fa1fd84862fc802a12482a100bc02e00c98ba23388be11c804601284be2f88b467cd8151012c02e0d68031011caee160895e1ec814a137403300b805a01488c200c80ba2f8815100bc04600b804a3048c0e2d18039012c04a0a580460a3404b00b80467b4803302ea1627cd402f011805200c9f3e00b813900cc05216e810a00c87e67a38199011c39203b88c222e804617f987a0a581522fe8bda043802d011c8c27cf9f7e230805200b870900fc04a01180b100cc5ba000808a059402f014803a000803223180ba0598bce0e8803e00b9b6e018810500fc2ae000993a0c280620264033014803a0ab800200c8bfa2f381660e8838e037807e00b9dda7799b6e2d38dc60c29d9270483d207d80760fe888e2259dca690841e59e402f0ab87de00b9dfa0428dc60c29d96705803e0f480a101fc3a27df993900cc05200080ba00c80ee2f683a201f9f420354033661803273f402b00a805278399c61f99e0100ac7c202e84920979e0e6e199c67098aca00a8b99026d95a66f99b20b6991d012c04a4c8407b01e81e5020c21a8c3407b074821606b403b006803a03e8c022ff80ba2758016273403b002839200680020a68006807a336014879200e808203f8c0e050838e0378ea62ec806500ec01a00283928cd829a1e4805201e8bfa0958006000803a0e8807f16e819a1f89b6d01ec09a02e401b0028002001807a01f8a4e4d39f0a28d806e7b98e1e014879224f894a02680ba03e89760e48c0e050838e0378ea635d84220728386091839a00683060698509026c00600280022ff80827cd816616e808b04283a21f79b6d01fc05e001800a015800101ec05e001800a00088c6015c16a036404b2c28291011ca5e087807d00cc7e273d400b2f88bee00280e600c88be005804500cc05a02b400b2f88bee2fc80320028106017804a807809a01488be41083022be821a4db9376226a099012c05e0019f6e022830100cc04a7db80326c6404b041805e0c080067db808a05689d60508051002c00a00cc24e001400b1128be27db823601e8bc66df9b766b682f60129b560399a120f780562f19f6e6df8bee6dc9a122158be26dd800a05b9af5002da127a88eca))) (q (q (ReplayFast.packedGroup 5 0x1b8a4e122853e1c984da88b9f8201280f20118a1203a81260349d1a00980da02183063d640470768045012ca362938b627d680b2011c12e1354023006805e00f801a19580162e180021c99f8241f81260ba401b001801a035801f004815203f807d006c00602880961958039005c006006a01e0048016008801e054402309580120a185be0258cd9006c016004805e006800600881526ab80b600f40230068016007c06603d8bc2042401b0058012122805e2318a3663198f22998946012800600781e2030814a0088019007c8c60018a5e00598f201782e20228e1e01b811e007804601382b204381c5013ca46051804e0aa830e31385b21f3404f0b2828a09a8b8609d40470ae82520b28261006c646006401f2318a362998946005801e008c0ce0218171007c0160a188c60228e1e00480a60018a36299894e252848a009801e0448c3a15780ae035863e039834269381427088dbe782401700581fe004848a008a33680781ee079805a01989c60274023005805e074807a00581fe01788c601b8e1e022805a0738122058401701180220018052341805e0ac804e00580520048062020401703e8ea600540830a587260fd8bc609680c60ef406308280d5008c046001805e0ac801212280220af82921aa8c9628882aa0198c4e264821602781963c5824a222a33601fa20e0298061011c046016c006014805a0d88b8604a405b0168b8600086460208091016c05e34180be0048bee2f180167e08c7e226864602e8029014cc6e004848a0658a320328af204540470178012008811a001804602f806623e889a3a48e427e2805a22e805209c949209f405b883805904ac656000411b0088066027c0120888006065a20e03282667db809e305410f06a8b863259a9e06f40bf04381c102dc0667e08191014c8ea70e80b60bc404700881860638a1e01188ba088828a0bb8e4a38e4047008818e01781c61aa82c20618c9608089168cd828a09a89c6055804602f8051008c05e29788c601b8a368078e1e022804a0b8802203081e2001811e04681220bb828a09a8b861e941230b28c4e09c817e06f411b0ac82aa1a1830d008c11a0ac82aa0ad81463138021046c91a09c81220a2410f0a48122061410b001864600e401f007a3f200941031778131003c61200340fb177837103dd4da00340ef0b3800d03ac5de92640e332c800d037ccae00340db185800d030c1ca00340af1b7800d01fc0960cd80ad00bc02a00b838a) (ReplayFast.packedGroup 3 0x2c0127db800a02a401b025803a00740172e1878600d400f001802200c802a006805e005801229388c601b8a366318e1e02281062998d0624f864602980c2078802e0038be201c402f86580ee03880de1c1807613b802d00cc01a004805e005802229388c601b8a366318e1e2998d0624f804600380320128012005801a0088046231805e293806e28d8e1e6318d06299893e7d0800d012c012005801a0088046231805e293806e28d8e1e6318d06299893e003833602280a60be9db277087da76e400f0a58452040812630e800e74640472318a36299893e00498c63418e1e)) (q (ReplayFast.packedGroup 2 0x5e003800229788c601ba01e6318e1e022804234189720b4800619480a6084945e8c69469000c006000800e194808e017801a080400300380060238006004848a017800e194801a00f8056000800a026860a0218016009806a28e813641f8909) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3611:=zb 30 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28730 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [19,31] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1175,(zp true [14,28,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1877,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1877,Z1877⟩,⟨(R u120 Z2886 120),(zp false [18,27,30] [] 0 0 (by decide)),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [26,62] [32] 0 1 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1361,(zp true [19,35,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2203,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2203,Z2203⟩,⟨Z3263,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1490,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),Z1490,Z1490⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3615,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z3615,Z3615⟩⟩,⟨⟨Z1017,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1017,Z1017⟩,⟨Z1618,(zp true [26,38,41] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1198,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1198,Z1198⟩,⟨Z1949,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1949,Z1949⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,23,27] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,(zp true [31,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1395,(R (zp true [21,22,31] [] 0 0 (by decide)) u86 86),Z1395,Z1395⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3433,(zp false [23,51,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp true [22,28,47] [] 0 0 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3680,(R (zp false [30,54,57] [] 0 0 (by decide)) u58 58),Z3680,Z3680⟩⟩,⟨⟨Z1035,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1035,Z1035⟩,⟨(R u16 Z1642 16),(zp true [28,35,41] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u120 Z2667 120),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [22,26] [32] 0 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u120 Z1236 120),(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2047,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2047,Z2047⟩,⟨(R (R Z3075 u58 58) u64 64),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1421,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1421,Z1421⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3498,(zp false [24,30,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z962,(zp true [11,22,26] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1582,(zp true [22,38,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 44 0 (by decide))⟩,⟨⟨(R Z1094 u69 69),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1731,(zp true [31,35,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2734,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z2734,Z2734⟩,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R Z324 u8 8),(zp true [22,62] [16] 1 0 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1306,(zp true [19,26,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u120 (R u72 Z2094 72) 120),(zp false [27,39] [40] 0 0 (by decide)),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [38,47] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1456,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1456,Z1456⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u58 58) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3569,(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),Z3569,Z3569⟩⟩,⟨⟨Z994,(zp true [11,26,62] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1602,(zp true [26,31,35] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,30,57] [] 0 0 (by decide)) u58 58),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 53 4 (by decide))⟩,⟨⟨Z1151,(zp true [14,22,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1837,(zp true [31,41,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [19,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1185,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1185,Z1185⟩,⟨Z1885,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),Z1885,Z1885⟩,⟨(R u120 Z2890 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1381,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1381,Z1381⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u120 Z3310 120),(zp false [23,30,53] [] 0 0 (by decide)),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,14,31] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1509,(zp true [22,26,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 Z2328 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3620,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩,⟨⟨Z1022,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1022,Z1022⟩,⟨Z1622,(zp true [26,41,62] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1203,(zp true [14,38,41] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R Z1967 u6 6),(zp false [17,18] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,41] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1409,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1409,Z1409⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3460,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3460,Z3460⟩⟩,⟨⟨Z906,(zp true [11,19,62] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u62 Z1534 62),(zp true [22,31,38] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3691,(zp false [33,51,53] [] 0 0 (by decide)),Z3691,Z3691⟩⟩,⟨⟨Z1040,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1040,Z1040⟩,⟨Z1660,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1660,Z1660⟩,⟨bk49.2.2.1.1.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [22,31] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R u120 (R u72 Z1246 72) 120),(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2051,(zp false [20,23] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z3105,(zp false [20,30,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z605,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z605,Z605⟩,⟨(R u26 Z1425 26),(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3519,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z979,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z979,Z979⟩,⟨Z1586,(zp true [22,41,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 47 0 (by decide))⟩,⟨⟨Z1100,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1100,Z1100⟩,⟨(R (R Z1779 u66 66) u102 102),(zp true [31,35,62] [] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2787,(zp false [17,33,39] [] 0 0 (by decide)),Z2787,Z2787⟩,(zp true [11,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(zp true [26,31] [16] 1 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u26 Z1312 26),(zp true [19,28,31] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3211,(zp false [23,24,30] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [41,47] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk45.1.2.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3575,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u58 58) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z998,(zp true [11,28,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1606,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1606,Z1606⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨Z1155,(zp true [14,26,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1843,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1843,Z1843⟩,⟨(R u120 Z2872 120),(zp false [18,20,30] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [19,62] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1189,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1189,Z1189⟩,⟨Z1889,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),Z1889,Z1889⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [18,29,57] [] 0 0 (by decide)) u58 58) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u26 Z469 26),(zp true [28,41] [16] 1 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1387,(zp true [19,41,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3339,(zp false [23,33,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(zp true [11,14,41] [] 0 0 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1515 u94 94),(zp true [22,26,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [6,18,57] [] 0 0 (by decide)) u58 58),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3641,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1026,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1026,Z1026⟩,⟨Z1626,(zp true [28,31,35] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1224 u8 8) u56 56),(zp true [14,41,47] [] 0 0 (by decide)),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2018,(zp false [17,23] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨bk107.2.2.2.1.1,(zp false [20,24,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1413,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1413,Z1413⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3471,(zp false [24,27,54] [] 0 0 (by decide)),Z3471,Z3471⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1574,(zp true [22,31,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R Z2456 u64 64),(zp false [6,39,51] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3710,(zp false [39,53,54] [] 0 0 (by decide)),Z3710,Z3710⟩⟩,⟨⟨Z1064,(zp true [14,19,28] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [28,38,41] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [22,38] [16] 1 0 (by decide)),Z187,Z187⟩,⟨Z1292,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1292,Z1292⟩,⟨(R (R Z2074 u8 8) u56 56),(zp false [23,27] [46] 0 1 (by decide)),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1429 26),(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk43.2.2.1.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3545,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z985,(zp true [11,26,28] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1590,(zp true [26,28,31] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 47 4 (by decide))⟩,⟨⟨Z1108,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1108,Z1108⟩,⟨Z1784,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1784,Z1784⟩,⟨(R u120 Z2816 120),(zp false [17,39,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(zp true [14,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u26 Z1319 26),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2176 u58 58),(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3236 u64 64),(zp false [23,27,51] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [41,62] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1467,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),Z1467,Z1467⟩,⟨(R u45 Z2312 45),(R (zp false [3,33,57] [] 0 0 (by decide)) u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3593,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3593,Z3593⟩⟩,⟨⟨Z1002,(zp true [11,28,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1610,(zp true [26,35,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 59 2 (by decide))⟩,⟨⟨Z1159,(zp true [14,26,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1853,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2877 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1193,(zp true [14,35,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z489,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z489,Z489⟩,⟨Z1391,(zp true [19,47,62] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3359,(zp false [23,39,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1520 26),(zp true [22,28,31] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.2.2.1.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3672,(zp false [30,39,51] [] 0 0 (by decide)),Z3672,Z3672⟩⟩,⟨⟨Z1030,(zp true [11,38,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u16 Z1631 16),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2650 u56 56),(zp false [17,23,54] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zp true [11,14] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [21,59] [32] 0 1 (by decide)) u86 86) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1232,(zp true [14,47,62] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2038,(zp false [17,51] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1417 26),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3489,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z957,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z957,Z957⟩,⟨Z1578,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨(R Z2486 u80 80),(zp false [9,17,20] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3716,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(zp true [14,19,38] [] 0 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨Z300,(zp true [22,47] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R Z1301 u90 90),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u120 Z2083 120),(zp false [23,53] [40] 1 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk109.2.2.1.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1433,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1433,Z1433⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3550,(R (zp false [27,33,57] [] 0 0 (by decide)) u58 58),Z3550,Z3550⟩⟩,⟨⟨Z990,(zp true [11,26,38] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1595,(zp true [26,28,41] [] 0 0 (by decide)),Z1595,Z1595⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 51 0 (by decide))⟩,⟨⟨(R Z1121 u6 6),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2822 120),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(zp true [14,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z385 72),(zp true [26,47] [16] 1 0 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R u26 Z1330 26) u58 58),(zp true [19,31,47] [] 0 0 (by decide)),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2196,(R (zp false [30,57] [40] 1 0 (by decide)) u58 58),Z2196,Z2196⟩,⟨Z3258,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z732 16),(zp true [47,62] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1473,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1473,Z1473⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3608,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3608,Z3608⟩⟩,⟨⟨Z1006,(zp true [11,31,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1614,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1614,Z1614⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1164,(zp true [14,28,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1862,(zp true [35,38,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2881 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1176,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1176,Z1176⟩,⟨Z1879,(zp true [35,47,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2887 120),(zp false [18,27,39] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zp true [28,31] [16] 1 0 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1365,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1365,Z1365⟩,⟨Z2204,(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),Z2204,Z2204⟩,⟨(R u120 Z3298 120),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,14,22] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1503,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1503,Z1503⟩,⟨bk109.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3616,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩,⟨⟨Z1018,(zp true [11,35,38] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1619,(zp true [26,38,47] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1199,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1199,Z1199⟩,⟨Z1955,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1397,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3434,(R (zp false [23,53,57] [] 0 0 (by decide)) u58 58),Z3434,Z3434⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,41] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u62 Z1528 62),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3682,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3682,Z3682⟩⟩,⟨⟨Z1036,(zp true [11,41,62] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨(R Z1647 u64 64),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u120 Z2673 120),(zp false [17,24,53] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zp true [11,22] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [22,28] [16] 1 0 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2048,(zp false [18,23] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R Z3076 u58 58),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [35,47] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1422,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1422,Z1422⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3501,(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),Z3501,Z3501⟩⟩,⟨⟨Z967,(zp true [11,22,28] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1583,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨Z1096,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1096,Z1096⟩,⟨Z1742,(zp true [31,35,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u62 Z2754 62),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R Z325 u8 8),(zp true [22,62] [32] 0 1 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1308 26),(zp true [19,26,47] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u120 (R u72 Z2095 72) 120),(zp false [27,51] [46] 0 1 (by decide)),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (zp false [20,54,57] [] 0 0 (by decide)) u58 58),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1460 u90 90),(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3570,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3570,Z3570⟩⟩,⟨⟨Z995,(zp true [11,28,31] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1603,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1603,Z1603⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z1152,(zp true [14,22,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1838,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1838,Z1838⟩,⟨(R u120 Z2868 120),(zp false [18,20,23] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1186,(zp true [14,31,38] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1886,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1886,Z1886⟩,⟨(R u120 Z2891 120),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1382,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1382,Z1382⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,6,23] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [23,30,57] [] 0 0 (by decide)) u58 58),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,14,35] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1510,(zp true [22,26,35] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2329,(zp false [6,17,51] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3633,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u58 58) u94 94),Z3633,Z3633⟩⟩,⟨⟨Z1023,(zp true [11,35,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1623,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1623,Z1623⟩,⟨bk113.2.1.2.1.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1206,(zp true [14,38,47] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2006,(zp false [17,20] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u58 58),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1410,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1410,Z1410⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3462,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u62 (R u26 Z1537 26) 62),(zp true [22,31,41] [] 0 0 (by decide)),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [6,30,57] [] 0 0 (by decide)) u58 58),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3696,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3696,Z3696⟩⟩,⟨⟨Z1041,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1041,Z1041⟩,⟨Z1669,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1669,Z1669⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [11,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(zp true [22,35] [16] 1 0 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2054,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2054,Z2054⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z606,(zp true [35,62] [32] 0 1 (by decide)),Z606,Z606⟩,⟨(R u26 Z1426 26),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3521,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z982,(zp true [11,22,47] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1587,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 47 1 (by decide))⟩,⟨⟨Z1102,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1102,Z1102⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2807,(zp false [17,33,51] [] 0 0 (by decide)),Z2807,Z2807⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(zp true [26,31] [32] 0 1 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u26 Z1313 26),(zp true [19,28,35] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3232 u64 64),(zp false [23,24,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1464 u124 124),(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3579,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z999,(zp true [11,28,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1607,(zp true [26,31,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1156,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1156,Z1156⟩,⟨Z1847,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1847,Z1847⟩,⟨(R u120 Z2873 120),(R (zp false [18,20,57] [] 0 0 (by decide)) u58 58),(R u120 Z2873 120),(R u120 Z2873 120)⟩,(zp true [14,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1190,(zp true [14,31,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1890,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),Z1890,Z1890⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z475 26),(zp true [28,41] [32] 0 1 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3351,(zp false [23,33,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(zp true [11,14,47] [] 0 0 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1516 u94 94),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3653,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u58 58) u64 64) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1027,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1027,Z1027⟩,⟨Z1627,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1627,Z1627⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z139,Z139⟩,⟨(R (R Z1225 u8 8) u56 56),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2020,(zp false [17,27] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1414 26),(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3472,(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1575,(zp true [22,35,38] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2483 u80 80),(R (zp false [6,39,57] [] 0 0 (by decide)) u58 58),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3712,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3712,Z3712⟩⟩,⟨⟨Z1065,(zp true [14,19,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [28,41,47] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zp true [11,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(zp true [22,38] [32] 0 1 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1293,(zp true [19,22,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2080,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u102 102),Z1430,Z1430⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3546,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z986,(zp true [11,26,31] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1591,(zp true [26,28,35] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1110,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1110,Z1110⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2819 120),(zp false [17,39,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [26,38] [32] 0 1 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u26 Z1321 26),(zp true [19,28,62] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2177,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2177,Z2177⟩,⟨Z3237,(zp false [23,27,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z724,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z724,Z724⟩,⟨Z1468,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1468,Z1468⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3595,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3595,Z3595⟩⟩,⟨⟨Z1003,(zp true [11,31,35] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1611,(zp true [26,35,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1160,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z1856,(zp true [35,38,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2878 120),(zp false [18,23,39] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(zp true [14,62] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1195,(zp true [14,35,47] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R (R Z1939 u69 69) u102 102),(zp true [38,47,62] [] 0 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [18,54,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [28,62] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1392,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3382,(zp false [23,39,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1521,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,23,27] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3674,(R (zp false [30,39,57] [] 0 0 (by decide)) u58 58),Z3674,Z3674⟩⟩,⟨⟨Z1031,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1031,Z1031⟩,⟨(R u16 Z1633 16),(zp true [28,31,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2651 u56 56),(R (zp false [17,23,57] [] 0 0 (by decide)) u58 58),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1233 72),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2043,(zp false [17,53] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R Z3047 u124 124),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z565,(zp true [35,38] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1418,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1418,Z1418⟩,⟨(R u107 Z2241 107),(zp false [3,20,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3491,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z958,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z958,Z958⟩,⟨Z1579,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨(R Z1090 u86 86),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z320,(zp true [22,47] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R Z1302 u90 90),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u72 Z2084 72),(zp false [23,53] [46] 0 1 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z3153 u126 126),(zp false [20,51,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1444,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1444,Z1444⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3563,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3563,Z3563⟩⟩,⟨⟨Z991,(zp true [11,26,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1599,(zp true [26,28,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 51 1 (by decide))⟩,⟨⟨Z1148,(zp true [14,22,28] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,38,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2823 120),(zp false [17,53,54] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(zp true [14,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z386 72),(zp true [26,47] [32] 0 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R u26 Z1331 26) u58 58),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2197,(R (zp false [30,63] [40] 0 0 (by decide)) u64 64),Z2197,Z2197⟩,⟨Z3260,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z750,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z750,Z750⟩,⟨Z1477,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1477,Z1477⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3609,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3609,Z3609⟩⟩,⟨⟨Z1007,(zp true [11,31,47] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1615,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1615,Z1615⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1166,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1166,Z1166⟩,⟨Z1864,(zp true [35,41,47] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u120 Z2882 120),(zp false [18,24,30] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(zp true [19,22] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1178,(zp true [14,28,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1883,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1883,Z1883⟩,⟨(R u120 Z2888 120),(zp false [18,27,51] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1371,(zp true [19,35,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2206,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),Z2206,Z2206⟩,⟨(R u120 Z3299 120),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u58 58) u94 94),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,14,26] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1506,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),Z1506,Z1506⟩,⟨bk109.1.2.1.1.2,(zp false [6,17,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3617,(R (R (zp false [29,51,57] [] 0 0 (by decide)) u58 58) u94 94),Z3617,Z3617⟩⟩,⟨⟨Z1019,(zp true [11,35,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1620,(zp true [26,41,47] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 61 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1201,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1201,Z1201⟩,⟨Z1964,(zp false [3,39] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2999,(zp false [20,23,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1407,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),Z1407,Z1407⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3437,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩,⟨⟨Z883,(zp true [11,19,47] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u26 Z1530 26),(zp true [22,28,62] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3683,(zp false [33,39,53] [] 0 0 (by decide)),Z3683,Z3683⟩⟩,⟨⟨Z1037,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨Z1656,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨(R Z2678 u124 124),(zp false [17,24,54] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(zp true [22,28] [32] 0 1 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1244 72),(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2049,(zp false [18,51] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R Z3077 u64 64),(R (R (zp false [20,29,57] [] 0 0 (by decide)) u58 58) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1423,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),Z1423,Z1423⟩,⟨bk43.2.1.2.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3506,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z968,(zp true [11,22,31] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1584,(zp true [22,41,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 44 4 (by decide))⟩,⟨⟨Z1097,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1097,Z1097⟩,⟨Z1754,(zp true [31,35,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2757 u56 56),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R u72 Z331 72),(zp true [26,28] [16] 1 0 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u26 Z1309 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,57] [40] 0 0 (by decide)) u58 58),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u62 (R Z3183 u58 58) 62),(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [38,62] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.2.1.1.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3572,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩,⟨⟨Z996,(zp true [11,28,35] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1604,(zp true [26,31,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 54 4 (by decide))⟩,⟨⟨Z1153,(zp true [14,26,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1840,(zp true [31,47,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2870 120),(zp false [18,20,24] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(zp true [14,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1187,(zp true [14,31,41] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1887,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u102 102) u124 124),Z1887,Z1887⟩,⟨(R u120 Z2892 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z455,(zp true [28,38] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1383,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk43.2.1.1.1.1,(zp false [3,6,27] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3318,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1513 u94 94),(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3635,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3635,Z3635⟩⟩,⟨⟨Z1024,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1024,Z1024⟩,⟨Z1624,(zp true [26,47,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1212,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨Z2008,(zp false [17,20] [46] 0 1 (by decide)),Z2008,Z2008⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1411,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),Z1411,Z1411⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3465,(zp false [24,27,30] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1572,(zp true [22,31,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3707,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3707,Z3707⟩⟩,⟨⟨Z1044,(zp true [14,19,22] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.2.2.1.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z185 72),(zp true [22,35] [32] 0 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1254,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1254,Z1254⟩,⟨Z2060,(zp false [20,53] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z607,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z607,Z607⟩,⟨(R u26 Z1427 26),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3524,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩,⟨⟨Z983,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z983,Z983⟩,⟨Z1588,(zp true [22,47,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u58 58),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 47 2 (by decide))⟩,⟨⟨Z1104,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1104,Z1104⟩,⟨(R Z1781 u66 66),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R Z2810 u56 56),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨(R u72 Z335 72),(zp true [26,35] [16] 1 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u26 Z1315 26),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3234 u64 64),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk45.1.2.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3589,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩,⟨⟨Z1000,(zp true [11,28,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1608,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1608,Z1608⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 59 0 (by decide))⟩,⟨⟨Z1157,(zp true [14,26,38] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1849,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1849,Z1849⟩,⟨(R u120 Z2874 120),(zp false [18,23,24] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1191,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1191,Z1191⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u26 Z479 26),(zp true [28,47] [16] 1 0 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1389,(zp true [19,41,62] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk43.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3353,(R (zp false [23,33,57] [] 0 0 (by decide)) u58 58),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1517 u94 94),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [6,20,27] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3654,(zp false [30,33,39] [] 0 0 (by decide)),Z3654,Z3654⟩⟩,⟨⟨Z1028,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1028,Z1028⟩,⟨(R u16 Z1628 16),(zp true [28,31,41] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2628,(zp false [17,23,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z141,Z141⟩,⟨(R (R Z1226 u8 8) u56 56),(zp true [14,41,62] [] 0 0 (by decide)),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2021,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2021,Z2021⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,62] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1415 26),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3473,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3473,Z3473⟩⟩,⟨⟨Z936,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z936,Z936⟩,⟨Z1576,(zp true [22,35,41] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R Z2484 u80 80),(zp false [6,51,54] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3713,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3713,Z3713⟩⟩,⟨⟨Z1068,(zp true [14,19,35] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R Z1676 u80 80),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [22,41] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1296,(zp true [19,22,31] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R u120 Z2081 120),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk109.2.2.2.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1431,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3547,(zp false [27,30,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨Z988,(zp true [11,26,35] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1592,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 47 5 (by decide))⟩,⟨⟨Z1113,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1113,Z1113⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,38,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2820 120),(zp false [17,51,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [26,41] [16] 1 0 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u26 Z1324 26),(zp true [19,31,35] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2178 u58 58),(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3246,(R (zp false [23,27,57] [] 0 0 (by decide)) u58 58),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z727 16),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1471,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1471,Z1471⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3596,(R (R (zp false [29,33,57] [] 0 0 (by decide)) u58 58) u94 94),Z3596,Z3596⟩⟩,⟨⟨Z1004,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1004,Z1004⟩,⟨Z1612,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1612,Z1612⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 59 4 (by decide))⟩,⟨⟨Z1161,(zp true [14,26,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1858,(zp true [35,38,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2879 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1196,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1196,Z1196⟩,⟨Z1944,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1944,Z1944⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [28,62] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1393,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1393,Z1393⟩,⟨(R u43 Z2225 43),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3388,(R (zp false [23,39,57] [] 0 0 (by decide)) u58 58),Z3388,Z3388⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u62 Z1523 62),(zp true [22,28,38] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3675,(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),Z3675,Z3675⟩⟩,⟨⟨Z1032,(zp true [11,38,62] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R u16 Z1637 16),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u120 Z2661 120),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zp true [11,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u120 Z1234 120),(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2044,(zp false [17,53] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1419,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1419,Z1419⟩,⟨Z2242,(zp false [3,20,53] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3495,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z959,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z959,Z959⟩,⟨Z1580,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 42 3 (by decide))⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1304 u90 90),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u120 (R u72 Z2085 72) 120),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(zp false [20,53,54] [] 0 0 (by decide)),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨Z618,(zp true [38,41] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1445,(R (zp true [21,31,62] [] 0 0 (by decide)) u86 86),Z1445,Z1445⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3564,(R (zp false [27,39,57] [] 0 0 (by decide)) u58 58),Z3564,Z3564⟩⟩,⟨⟨Z992,(zp true [11,26,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1600,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1600,Z1600⟩,⟨(R u113 Z2521 113),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u58 58) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 51 4 (by decide))⟩,⟨⟨Z1149,(zp true [14,22,31] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2833,(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),Z2833,Z2833⟩,(zp true [14,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R u26 Z1333 26) u58 58),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2201,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z2201,Z2201⟩,⟨Z3261,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3261,Z3261⟩⟩,⟨⟨Z764,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z764,Z764⟩,⟨Z1480,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u86 86) u124 124),Z1480,Z1480⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3611,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3611,Z3611⟩⟩,⟨⟨Z1008,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1008,Z1008⟩,⟨Z1616,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1616,Z1616⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 61 0 (by decide))⟩,⟨⟨Z1167,(zp true [14,28,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1866,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨(R u120 Z2883 120),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(zp true [19,22] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [19,38] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(zp true [14,31,35] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1884,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z1884,Z1884⟩,⟨(R u120 Z2889 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1372,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1372,Z1372⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3300,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3300,Z3300⟩⟩,⟨⟨Z776,(zp true [11,14,28] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1507,(zp true [22,26,28] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.2.1.1,(zp false [6,17,27] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3619,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3619,Z3619⟩⟩,⟨⟨Z1021,(zp true [11,35,47] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1621,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1621,Z1621⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1202,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1202,Z1202⟩,⟨(R Z1965 u6 6),(zp false [3,39] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,23,39] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,38] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1408,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1408,Z1408⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3439,(R (zp false [23,54,57] [] 0 0 (by decide)) u58 58),Z3439,Z3439⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [6,29,57] [] 0 0 (by decide)) u58 58) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3684,(R (zp false [33,39,57] [] 0 0 (by decide)) u58 58),Z3684,Z3684⟩⟩,⟨⟨Z1038,(zp true [11,47,62] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1658,(zp true [28,35,62] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [22,31] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R u120 Z1245 120),(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2050,(R (zp false [18,63] [40] 0 0 (by decide)) u64 64),Z2050,Z2050⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z589,(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),Z589,Z589⟩,⟨(R u26 Z1424 26),(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3517,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z970,(zp true [11,22,35] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1585,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1099,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1099,Z1099⟩,⟨Z1771,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R u72 Z332 72),(zp true [26,28] [32] 0 1 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u26 Z1310 26),(zp true [19,26,62] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [27,63] [40] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [41,47] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3574,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩,⟨⟨Z997,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z997,Z997⟩,⟨Z1605,(zp true [26,31,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 54 5 (by decide))⟩,⟨⟨Z1154,(zp true [14,26,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1841,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1841,Z1841⟩,⟨(R u120 Z2871 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(zp true [14,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1188,(zp true [14,31,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1888,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z1888,Z1888⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z459,(zp true [28,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1385,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3325,(zp false [23,33,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,14,38] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1514 u94 94),(zp true [22,26,38] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3639,(R (R (zp false [29,54,57] [] 0 0 (by decide)) u58 58) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z1025,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1025,Z1025⟩,⟨Z1625,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1223 u56 56),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2017,(zp false [17,23] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1412,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1412,Z1412⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3467,(zp false [24,27,39] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1573,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨Z2435,(zp false [6,33,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3708,(zp false [39,51,53] [] 0 0 (by decide)),Z3708,Z3708⟩⟩,⟨⟨Z1063,(zp true [14,19,26] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R Z1673 u94 94),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.2.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [11,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1255 26),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R Z2072 u8 8) u56 56),(R (zp false [20,57] [40] 1 0 (by decide)) u58 58),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z611,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z611,Z611⟩,⟨(R u26 Z1428 26),(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3531,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3531,Z3531⟩⟩,⟨⟨Z984,(zp true [11,22,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1589,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 47 3 (by decide))⟩,⟨⟨Z1106,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1106,Z1106⟩,⟨(R (R Z1782 u66 66) u102 102),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u120 Z2815 120),(zp false [17,39,51] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [26,35] [32] 0 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u26 Z1318 26),(zp true [19,28,47] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2155,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2155,Z2155⟩,⟨(R Z3235 u64 64),(zp false [23,27,30] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [41,62] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1466,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102) u124 124),Z1466,Z1466⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3591,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩,⟨⟨Z1001,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨Z1609,(zp true [26,35,38] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1158,(zp true [14,26,41] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1850,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1850,Z1850⟩,⟨(R u120 Z2875 120),(zp false [18,23,27] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1192,(zp true [14,35,38] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk45.1.1.2.2.2.1,(zp true [38,41,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1390,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3357,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1518,(zp true [22,26,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3671,(zp false [30,33,51] [] 0 0 (by decide)),Z3671,Z3671⟩⟩,⟨⟨Z1029,(zp true [11,38,41] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1630,(zp true [28,31,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2648,(zp false [17,23,53] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [21,59] [16] 1 0 (by decide)) u86 86) u124 124),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2022,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2022,Z2022⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,27,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1416 26),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3488,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z941,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z941,Z941⟩,⟨Z1577,(zp true [22,35,47] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R Z2485 u80 80),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3715,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3715,Z3715⟩⟩,⟨⟨Z1083,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1083,Z1083⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [28,41,62] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(zp true [22,41] [32] 0 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1299,(zp true [19,22,35] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R u72 Z2082 72),(zp false [23,51] [46] 0 1 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z615,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),Z615,Z615⟩,⟨Z1432,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1432,Z1432⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3548,(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),Z3548,Z3548⟩⟩,⟨⟨Z989,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z989,Z989⟩,⟨Z1593,(zp true [26,28,38] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 48 4 (by decide))⟩,⟨⟨(R Z1119 u6 6),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2821 120),(zp false [17,51,54] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(zp true [14,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(zp true [26,41] [32] 0 1 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R u26 Z1329 26) u58 58),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R Z2179 u58 58),(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨Z3255,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z730 16),(zp true [47,62] [16] 1 0 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1472,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z1472,Z1472⟩,⟨bk109.1.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3606,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3606,Z3606⟩⟩,⟨⟨Z1005,(zp true [11,31,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1613,(zp true [26,35,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 59 5 (by decide))⟩,⟨⟨Z1163,(zp true [14,28,31] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1859,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨(R u120 Z2880 120),(R (zp false [18,23,57] [] 0 0 (by decide)) u58 58),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [21,31] [16] 1 0 (by decide)) u86 86),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1197,(zp true [14,35,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1946,(zp true [41,47,62] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [20,23,24] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zp true [31,35] [16] 1 0 (by decide)),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1394,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1394,Z1394⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3432,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,19,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u26 Z1524 26),(zp true [22,28,41] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3677,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1033,(zp true [11,41,47] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨(R u16 Z1639 16),(zp true [28,35,38] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u120 Z2666 120),(zp false [17,24,27] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [22,26] [16] 1 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u72 Z1235 72),(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2046,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2046,Z2046⟩,⟨(R (R Z3074 u58 58) u64 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z567,(zp true [35,41] [16] 1 0 (by decide)),Z567,Z567⟩,⟨Z1420,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),Z1420,Z1420⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3496,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z960,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z960,Z960⟩,⟨Z1581,(zp true [22,38,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(zp false [9,17,27] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 42 4 (by decide))⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1305 u90 90),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u72 Z2093 72),(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [38,41] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1447,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1447,Z1447⟩,⟨(R Z2294 u124 124),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3566,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z993,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z993,Z993⟩,⟨Z1601,(zp true [26,28,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2522,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2522,Z2522⟩,(zb 51 5 (by decide))⟩,⟨⟨Z1150,(zp true [14,22,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1833,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨Z2839,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2839,Z2839⟩,(zp true [14,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [26,62] [16] 1 0 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1360,(zp true [19,35,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2202,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2202,Z2202⟩,⟨Z3262,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,14,19] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1489,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1489,Z1489⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3613,(R (R (zp false [29,39,57] [] 0 0 (by decide)) u58 58) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1009,(zp true [11,31,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1617,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1617,Z1617⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 61 1 (by decide))⟩,⟨⟨Z1168,(zp true [14,28,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1873,(zp true [35,41,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2884 120),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩,(zp true [19,28] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
