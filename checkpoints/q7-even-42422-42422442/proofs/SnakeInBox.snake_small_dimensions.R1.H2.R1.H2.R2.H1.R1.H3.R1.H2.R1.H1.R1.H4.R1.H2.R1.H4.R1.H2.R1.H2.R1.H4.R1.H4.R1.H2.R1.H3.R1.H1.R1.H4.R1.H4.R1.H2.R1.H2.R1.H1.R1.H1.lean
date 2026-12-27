import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s41376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 7822131139562495524888) (lf 12282290311) (lf 12282290311)) (node (lf 8560226109437932765320) (lf 9372062998708729348180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 130852890460196) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3211601) (lf 13490004101) (lf 13490004101)) (node (lf 133602945163411) (lf 9150422816960100646942) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 15973638254) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194637) (lf 17181573200) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 10268876933) (lf 10268876933)) (node (lf 34638710399019) (lf 8855392018564662329398) (lf 34638710399019) (lf 34638710399019)) (node (lf 974871) (lf 8707628891700623392780) (lf 974871) (lf 974871)) (lf 9224480056519836713138)) (node (node (lf 12550627467) (lf 900825489529700416) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922744) (lf 9150512907644345892928) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510321749) (lf 855765297222090772) (lf 6510321749) (lf 6510321749)) (lf 14093884496544365527102))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279761125512) (lf 7600896311467144855576) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 140752454778892) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 101166478721066) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489035) (lf 3490145) (lf 5167489035) (lf 5167489035)) (node (lf 134152365310100) (lf 112160789856286) (lf 134152365310100) (lf 134152365310100)) (node (lf 62128917192777) (lf 17181597756) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 1153029269094957112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 9150449853951027707962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 1153029266142167052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523817079)) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926090784102505085681668) (lf 8265060189303468556360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 855777398426681386) (lf 1826975) (lf 1826975)) (lf 9408965512754617893054))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 4093943821) (lf 9371846792941266337816) (lf 4093943821) (lf 4093943821)) (node (lf 121510062301325) (lf 14966620196) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282196226605860028488) (lf 11945869362) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13892706439) (lf 3441009) (lf 13892706439) (lf 13892706439)) (node (lf 9076626847213796245654) (lf 7527109351664846848054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080978823360118984) (lf 140748226887688) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017742) (lf 1153035866567475262) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573028832560988180) (lf 900827140072210486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 8855364999165921312826) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 93468018163726) (lf 15101272265) (lf 15101272265)) (lf 66528306077753)) (node (node (lf 15100813471) (lf 1080977171206242382) (lf 15100813471) (lf 15100813471)) (node (lf 5302198343) (lf 136352864600136) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005126304) (lf 140749435043890) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1157561459784024256))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10134610055) (lf 10134610055)) (node (lf 130853293572238) (lf 9150666008041444212760) (lf 130853293572238) (lf 130853293572238)) (node (lf 100949364644900102929465358) (lf 14161477688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712016073) (lf 15972810812) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 9371810780636921724982) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307415701) (lf 1153029265873731592) (lf 119311307415701) (lf 119311307415701)) (lf 141303419347177)) (node (node (lf 7969822190145161576596) (lf 878307492936286266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292319) (lf 9372062984415078187066) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1153035863346249742) (lf 1827037) (lf 1827037)) (lf 9187586568371679461560)) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 9371900865823608832078) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 140750643003460) (lf 1990851) (lf 1990851)) (lf 3522833)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 6863008534118911098904) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1062939679261163556) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3539285) (lf 2885804043) (lf 2885804043)) (node (lf 16443187379) (lf 7600923336363444011038) (lf 16443187379) (lf 16443187379)) (node (lf 53331750412361) (lf 2097363) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302051044) (lf 17181769832) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 117108257235077) (lf 1008913529116033048) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 123157516910646) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777863) (lf 9395732492) (lf 1777863) (lf 1777863)) (lf 1675405039932162148)) (node (node (lf 10805747853) (lf 954868685058244672) (lf 10805747853) (lf 10805747853)) (node (lf 140750441873568) (lf 8855392024062220468288) (lf 140750441873568) (lf 140750441873568)) (node (lf 15101305037) (lf 765702107344224292) (lf 15101305037) (lf 15101305037)) (lf 141304358985967))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 9150422813661565763608) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114947084) (lf 14161182740) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 114360618450986) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 3195235) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796967) (lf 9371873817837565493278) (lf 31339772796967) (lf 31339772796967)) (node (lf 101553901350691461298487368) (lf 140753864646772) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192058063) (lf 1098982770468175932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 7600959380553625829434) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 81373390077966) (lf 8120901717) (lf 8120901717)) (lf 17114800375)) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 12349341752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904033))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 1351112876378849292) (lf 112160387203096) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 130305886822541) (lf 140751649669156) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 12348522552) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435940877) (lf 3424627) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558553) (lf 8855274924974350483510) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 9127297032) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1153035866970128452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929301) (lf 1008906383028650038) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575607) (lf 8265096210403906191418) (lf 12953575607) (lf 12953575607)) (node (lf 14564270233) (lf 127552879132686) (lf 14564270233) (lf 14564270233)) (lf 13872496543862660726840)) (node (node (lf 12953329817) (lf 13825761358) (lf 12953329817) (lf 12953329817)) (node (lf 13893181639) (lf 8855365009061525962828) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 1062950677867495480) (lf 1892581) (lf 1892581)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289668611578869858322) (lf 139648178307096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967755) (lf 14161526846) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960491) (lf 127556100358206) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 9150485880549023481910) (lf 136901614297241) (lf 136901614297241)) (node (lf 8117540287063797563540) (lf 1153051256106614792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 927843783054745658) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548574) (lf 8265042170506912530496) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810587) (lf 87970862825492) (lf 1810587) (lf 1810587)) (lf 8523833459)) (node (node (lf 1876133) (lf 1144046259834699888) (lf 1876133) (lf 1876133)) (node (lf 99135754527527676485877768) (lf 9150666037728258162766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 140753058922600) (lf 1876069) (lf 1876069)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 15637880999) (lf 7600878297068635340824) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 139654620758136) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 11140562982) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 12416491669) (lf 9371810767442782191646) (lf 12416491669) (lf 12416491669)) (node (lf 6510223439) (lf 122608700391484) (lf 6510223439) (lf 6510223439)) (node (lf 131957302001868) (lf 17181818990) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1745045) (lf 10939990040) (lf 1745045) (lf 1745045)) (node (lf 138001528610987) (lf 136351656640566) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635)) (lf 16712114419)) (node (node (lf 87971266199692) (lf 1080971125838446656) (lf 87971266199692) (lf 87971266199692)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 1062939682751217700) (lf 1810637) (lf 1810637)) (lf 141304358887615))) (node (node (node (lf 2483200005) (lf 3211577) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022219) (lf 9150449835259330035736) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912724082829) (lf 1728672) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 134151828045866) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301723147) (lf 3211625) (lf 5301723147) (lf 5301723147)) (node (lf 93696104703966975552176150) (lf 123155906297886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573321) (lf 7674485120582419595272) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 140750642249788) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 10603749406) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956087) (lf 9150485882748046737466) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 936836692953399310) (lf 6510288921) (lf 6510288921)) (lf 16577880247)) (node (node (lf 105014032031887) (lf 13423370312) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474209) (lf 13959954512) (lf 141302345474209) (lf 141302345474209)) (lf 141303956250817))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 12819193999) (lf 113259898847256) (lf 12819193999) (lf 12819193999)) (node (lf 8707800064226900869260) (lf 14161362986) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 127555697705016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023080049508360) (lf 3252619) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1405158271937331224) (lf 7379562420672666271798) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1990867) (lf 129751499767816) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138960) (lf 1153051260938453072) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715631349909) (lf 1116999922186387510) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 9371900854828492554298) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 7674647253467540111374) (lf 761883) (lf 761883)) (lf 141303956300009)) (node (node (lf 1008911880453079192) (lf 1008922871206674499) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 8855446073854818779212) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 129753110380604) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550856883) (lf 8264961087021922041886) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 13959323728) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 114362363281476) (lf 15906726059) (lf 15906726059))) (node (node (lf 1243039678253408274) (lf 3506559) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1515673) (lf 9150503894947532996662) (lf 1515673) (lf 1515673)) (node (lf 729171) (lf 10738565132) (lf 729171) (lf 729171)) (lf 1153054011731804368)) (node (node (lf 1302683) (lf 1080966176089964602) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 8265060184905422045248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 91269397528596) (lf 1728715) (lf 1728715)) (lf 17114816747)) (node (node (lf 1324114368157466630) (lf 17046683683) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455614601) (lf 9372062995410194464846) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 765702100633337892) (lf 7047258149) (lf 7047258149)) (lf 3424537)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 15637880969) (lf 100065759117336) (lf 15637880969) (lf 15637880969)) (node (lf 15772246155) (lf 9395920908) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 8707718977986822127654) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3375457) (lf 13624500363) (lf 13624500363)) (node (lf 101167016476820) (lf 9150485867354883948574) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436448841) (lf 129756532932668) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 1153025970157371442) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691192343) (lf 819744752982736926) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 7600923351756606799930) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826967) (lf 17181016076) (lf 1826967) (lf 1826967)) (lf 16712114389)) (node (node (lf 120956615032972) (lf 12885450816) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412161093) (lf 136352327729216) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 140748629737510) (lf 778271) (lf 778271)) (lf 9445881521099734106334))) (node (node (node (lf 10000343173) (lf 3195197) (lf 10000343173) (lf 10000343173)) (node (lf 7315218469) (lf 7600959361861928157208) (lf 7315218469) (lf 7315218469)) (node (lf 121510062301381) (lf 116011631378500) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282196226605860044900) (lf 140748897353770) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 136350046027806) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 855771899257929736) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452495) (lf 140753326932028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301653) (lf 837769590745808950) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823216705567) (lf 8855355991966666555450) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 140748226936846) (lf 15101272277) (lf 15101272277)) (lf 9372063017957968363702)) (node (node (lf 8191210140627843072142) (lf 13691543628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 16375873652) (lf 141302345375905) (lf 141302345375905)) (lf 1157564758855909568))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 16040386703) (lf 116558433779736) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 1062972119015325738) (lf 1695823) (lf 1695823)) (node (lf 15638241481) (lf 13153894460) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 8265006136212335362102) (lf 1515703) (lf 1515703)) (node (lf 102762974726248130400632900) (lf 882780298319200264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1153055660595642472) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119307817394313) (lf 13087719478) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866551) (lf 9150666026733141884986) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007691) (lf 7674728318260832927758) (lf 1007691) (lf 1007691)) (lf 136904835801273)) (node (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 136353133035596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 140750240350270) (lf 1892515) (lf 1892515)) (lf 3375377))) (node (node (node (lf 110511187370119) (lf 3408207) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308986035) (lf 7379535385880762466334) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125297806) (lf 15570985064) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 127557308317776) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876947) (lf 878301993096364056) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184537) (lf 9150512902146787754038) (lf 136902151184537) (lf 136902151184537)) (node (lf 680007) (lf 8707601870102859120652) (lf 680007) (lf 680007)) (lf 16577896691)) (node (node (lf 10671579283) (lf 12483584058) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744825) (lf 9371864829330008408128) (lf 141300197744825) (lf 141300197744825)) (node (lf 1663131) (lf 114359142055956) (lf 1663131) (lf 1663131)) (lf 1144052310303654074)) (node (node (lf 1892519) (lf 6862900447727854010392) (lf 1892519) (lf 1892519)) (node (lf 128106595131529) (lf 9150666041026793046100) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 107763145932836) (lf 7852564517) (lf 7852564517)) (lf 3359007))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 9150296712871999160344) (lf 15503646887) (lf 15503646887)) (node (lf 8560262138234951729288) (lf 139652204838996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 134151425392676) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490135177) (lf 3375445) (lf 13490135177) (lf 13490135177)) (node (lf 8929061901273685835922) (lf 102265185058846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 15973736558) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 129757942218856) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253525) (lf 918841536568459288) (lf 1253525) (lf 1253525)) (node (lf 33539064487979) (lf 9150539923744552026166) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038938879508502) (lf 1153014972490792972) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2007157)) (node (node (lf 10805797013) (lf 900827140743299136) (lf 10805797013) (lf 10805797013)) (node (lf 1153027620231119008) (lf 113262583201856) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321741) (lf 1153029266679037972) (lf 6510321741) (lf 6510321741)) (lf 14093884494345342271550))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 127555698213000) (lf 7822257240352062128152) (lf 127555698213000) (lf 127555698213000)) (node (lf 100344827939109294114947140) (lf 116009215311886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 11408998442) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489029) (lf 3514795) (lf 5167489029) (lf 5167489029)) (node (lf 134152767963284) (lf 7822347315643144585246) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510223433) (lf 17181696060) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090831) (lf 8707800052675719594040) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 927848736225869854) (lf 10671562903) (lf 10671562903)) (node (lf 4362575931) (lf 105565599039546) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 8560226075896518934540) (lf 1777753) (lf 1777753)) (lf 8121147447)) (node (node (lf 10551960982613777399822) (lf 927851487487967304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1062942981286101034) (lf 1843297) (lf 1843297)) (lf 141304358969585))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 7315365925) (lf 7600977376260437671960) (lf 7315365925) (lf 7315365925)) (node (lf 130306155323533) (lf 116009483075620) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 104465550524466) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892837519) (lf 3457393) (lf 13892837519) (lf 13892837519)) (node (lf 9076653869361651826838) (lf 7600896327959819272246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898670284) (lf 90169080578056) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 1153049060707205182) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252196339615170568) (lf 918841538581725238) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575611) (lf 9150512904345811009594) (lf 12953575611) (lf 12953575611)) (node (lf 16711950553) (lf 9529950222) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 106113677910169) (lf 1080977173353726030) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 9372062992111659581512) (lf 6912860231) (lf 6912860231)) (node (lf 843877) (lf 101165807665208) (lf 843877) (lf 843877)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 130854635782286) (lf 131951596797976) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929432590) (lf 14966784056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063176) (lf 16375513148) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 7822320307239519846454) (lf 136902151184567) (lf 136902151184567)) (node (lf 134705007206549) (lf 8781587002582412951560) (lf 134705007206549) (lf 134705007206549)) (lf 132507057856721)) (node (node (lf 7969822186296669536392) (lf 900822190994817082) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325175) (lf 139650460008506) (lf 17114325175) (lf 17114325175)) (node (lf 1810643) (lf 8781695092272004923406) (lf 1810643) (lf 1810643)) (lf 9445854497302006923448)) (node (node (lf 1351717) (lf 16107462768) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 8855446074954330406990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 1062963872007028816) (lf 1990819) (lf 1990819)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 7084369463003828371480) (lf 11208532105) (lf 11208532105)) (node (lf 5302231115) (lf 136355548954736) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 140748494700580) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 12013838485) (lf 7822284265248361283614) (lf 12013838485) (lf 12013838485)) (node (lf 62127843434569) (lf 2097375) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 130857722298476) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14295441557) (lf 1080971123154092056) (lf 14295441557) (lf 14295441557)) (node (lf 105015911276699) (lf 9371954895824997842998) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023641) (lf 104463000387596) (lf 2023641) (lf 2023641)) (lf 1675403390463279188)) (node (node (lf 14832378005) (lf 954870336271843392) (lf 14832378005) (lf 14832378005)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 11007164452) (lf 1843421) (lf 1843421)) (lf 141304358985919))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 102264782405656) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 14966489108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 127554758180906) (lf 15503777959) (lf 15503777959))) (node (node (lf 112159649513604) (lf 3228003) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638441930791) (lf 9150539910550412492830) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 76974940848136) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194343) (lf 140750239547452) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 1116999920575774750) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 7822320309438543102010) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 10738581518) (lf 5973385241) (lf 5973385241)) (lf 16712130791)) (node (node (lf 88521357582479) (lf 13422362659) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840344261) (lf 9150512912042392404040) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 1310780) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904001))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 12819194023) (lf 9371864807339775852568) (lf 12819194023) (lf 12819194023)) (node (lf 130306960629901) (lf 140752454975524) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712016103) (lf 104465953177656) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435940873) (lf 3195253) (lf 5435940873) (lf 5435940873)) (node (lf 66524816023607) (lf 9150422830154240180278) (lf 66524816023607) (lf 66524816023607)) (node (lf 942163) (lf 107761266884616) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 1153049061109858372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954929289) (lf 1008913531129298998) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691372703) (lf 8855392020763685584954) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711884953) (lf 129751902421006) (lf 16711884953) (lf 16711884953)) (lf 13872496542763149099064)) (node (node (lf 15100813465) (lf 13826023502) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 113263388508236) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 140749837697080) (lf 1925349) (lf 1925349)) (lf 3260675))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 11289920815357227327522) (lf 6863008537417445982238) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858300559) (lf 14966833214) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 129755123646526) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581241) (lf 109963377180726) (lf 1581241) (lf 1581241)) (node (lf 9003002018649834406036) (lf 78074720927756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011731837160)) (node (node (lf 2080595987) (lf 954865386523361338) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 1062937482922655764) (lf 1827019) (lf 1827019)) (lf 8523833451)) (node (node (lf 15369281669) (lf 16644333688) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527527676485861384) (lf 131955220676686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 140753327358060) (lf 7315726437) (lf 7315726437)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 7822239225953552613400) (lf 12416491657) (lf 12416491657)) (node (lf 13758980235) (lf 14161084424) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 114360350015526) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 16443187365) (lf 7600959365160463040542) (lf 16443187365) (lf 16443187365)) (node (lf 7583965263) (lf 122609505796156) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 17181868148) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 10201096216) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 9372062982216054931510) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 129751768203276) (lf 1728663) (lf 1728663)) (lf 16443662549)) (node (node (lf 990879889287708812) (lf 1116999922857476160) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1630403) (lf 9371954901322555981888) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 140748495519780) (lf 794719) (lf 794719)) (lf 140204578889967))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 105563317338136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 1826976) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 17181261866) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2080497671) (lf 3228009) (lf 2080497671) (lf 2080497671)) (node (lf 93696104730989123407757334) (lf 9371954882630858309662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 81372987424776) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 1044949469739221052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6715326495144419672198) (lf 13087522846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956063) (lf 109963645616186) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 1044923084010487822) (lf 8120901705) (lf 8120901705)) (lf 17114783975)) (node (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441489) (lf 15570567272) (lf 141302345441489) (lf 141302345441489)) (lf 141303956119745))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 16040583339) (lf 8265096191712208519192) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898132620) (lf 14966669354) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 129754720993336) (lf 16175145189) (lf 16175145189))) (node (node (lf 149538950201356) (lf 3375481) (lf 149538950201356) (lf 149538950201356)) (node (lf 1405189058732695606) (lf 7527136373262611120182) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728659) (lf 130851011411976) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921232) (lf 1153052360450097232) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119307817394325) (lf 12214255651) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200686117023) (lf 8855446063959214129210) (lf 140200686117023) (lf 140200686117023)) (node (lf 680011) (lf 7674674275065304383502) (lf 680011) (lf 680011)) (lf 141303956283625)) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 123158993305676) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 130852622024764) (lf 1925351) (lf 1925351)) (lf 3178761))) (node (node (node (lf 4899151881) (lf 3490125) (lf 4899151881) (lf 4899151881)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 14161674320) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 127556503011396) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2039993) (lf 112162400469046) (lf 2039993) (lf 2039993)) (node (lf 729159) (lf 6272631652368769122316) (lf 729159) (lf 729159)) (lf 1153054011597586640)) (node (node (lf 1269907) (lf 1080971125435793466) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 8855355995265201438784) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056403) (lf 8707610881700160389140) (lf 2056403) (lf 2056403)) (lf 17114816699)) (node (node (lf 10847144912192639614982) (lf 17046986878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013061) (lf 139651802185806) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 8707628904894762926116) (lf 7315693637) (lf 7315693637)) (lf 3473689)))) (node (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 9371765728147973521432) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634004080183119200394) (lf 14161117196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927751) (lf 8707745999584586399782) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152768077988) (lf 109961766567966) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192781) (lf 129757338239036) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 140749836877880) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080563219) (lf 878301993499017246) (lf 2080563219) (lf 2080563219)) (node (lf 1126004372998078618) (lf 7822284280641524072506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023623) (lf 1062926485121630220) (lf 2023623) (lf 2023623)) (lf 16443547861)) (node (node (lf 120957017686156) (lf 13087801408) (lf 120957017686156) (lf 120957017686156)) (node (lf 42336097181701) (lf 9372062987713613070400) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 11409817642) (lf 1843423) (lf 1843423)) (lf 9445881521099733975230))) (node (node (node (lf 11074084997) (lf 3244349) (lf 11074084997) (lf 11074084997)) (node (lf 4093992973) (lf 8265042148516679974936) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323589) (lf 17181696160) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960349040712) (lf 1153025969620500522) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892706443) (lf 3309935) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 139648580960286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353741) (lf 882793497022201864) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 140753863868476) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759285257) (lf 878304194132918326) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672799) (lf 112162668904506) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 90169483231246) (lf 14564368585) (lf 14564368585)) (lf 2039929)) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 9150666034429723279432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 2097312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1157564758855778496))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 16040583311) (lf 9371900836136794882072) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 1071979318270083114) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803273) (lf 13959299132) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 8855301946572114755638) (lf 12416639129) (lf 12416639129)) (node (lf 102762089264516544363790356) (lf 936823494652952584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419363561)) (node (node (lf 119309428072601) (lf 1144021519950659638) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325087) (lf 131953878499386) (lf 12819325087) (lf 12819325087)) (node (lf 614427) (lf 1153029266276384782) (lf 614427) (lf 614427)) (lf 9445854497302812360920)) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 139651667968076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 936856485370658884) (lf 1990891) (lf 1990891)) (lf 3408145))) (node (node (node (lf 13490004103) (lf 3440975) (lf 13490004103) (lf 13490004103)) (node (lf 16308920467) (lf 7822257243650597011486) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125265038) (lf 15571083368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 129756331606096) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 837759151089598488) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 113261912113206) (lf 16711622809) (lf 16711622809)) (node (lf 778263) (lf 1153011673955860492) (lf 778263) (lf 778263)) (lf 16846332147)) (node (node (lf 10671579275) (lf 12482797626) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744801) (lf 7822347334334842257472) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056347) (lf 127553281785876) (lf 2056347) (lf 2056347)) (lf 2089087)) (node (node (lf 12282290311) (lf 7084261376612771282968) (lf 12282290311) (lf 12282290311)) (node (lf 128107668971721) (lf 131955623329876) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 114360215797796) (lf 6778560549) (lf 6778560549)) (lf 3408159))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 86871619387416) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 17181212708) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3391829) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416606373) (lf 9371783745845017919518) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434573) (lf 16376291444) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 130857453863016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295441557) (lf 927831143637172248) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115755) (lf 116560447045686) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 97865930522636) (lf 1777875) (lf 1777875)) (lf 66528306159701)) (node (node (lf 10805797005) (lf 918841539252813888) (lf 10805797005) (lf 10805797005)) (node (lf 140750441922720) (lf 9371873836529263165504) (lf 140750441922720) (lf 140750441922720)) (node (lf 6241820749) (lf 1153035863748902932) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 127555698196616) (lf 8264979098121896673304) (lf 127555698196616) (lf 127555698196616)) (node (lf 100344237589254090412032012) (lf 122606285078542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 104465013653546) (lf 16577847527) (lf 16577847527))) (node (node (lf 630797) (lf 3539297) (lf 630797) (lf 630797)) (node (lf 1499191) (lf 8265069173412979130398) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 140751649931332) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 1153051259327840312) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 10268893319) (lf 10268893319)) (node (lf 173727132655674) (lf 9371810782835944980538) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510288981) (lf 8707800028486463782924) (lf 6510288981) (lf 6510288981)) (lf 8523800631)) (node (node (lf 10551960982613777367054) (lf 1008916274136809507) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 112163608428616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 140748898172970) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358969569))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 7315169293) (lf 8855355973274968883224) (lf 7315169293) (lf 7315169293)) (node (lf 130306960629957) (lf 1062965521542905892) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 129754318340146) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 3482023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653868811560468630) (lf 7822257256844736544822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670280) (lf 1153011673687425032) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 1153052359242137662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988168) (lf 927848737836482614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 113262180548666) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272217) (lf 107761669537806) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164280)) (node (node (lf 123705863954585) (lf 1117005968225271886) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302181895) (lf 139651399532616) (lf 5302181895) (lf 5302181895)) (node (lf 942183) (lf 855785095008075832) (lf 942183) (lf 942183)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 130854635749518) (lf 136349643374616) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644899552838074382) (lf 1728572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1925227) (lf 2097212) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 8265042165009354391606) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 1153035862943596552) (lf 134704470204565) (lf 134704470204565)) (lf 141303419347153)) (node (node (lf 7969822190145161576584) (lf 900827140340645946) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551833759) (lf 7600959383852160712768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810635) (lf 1153052356020912142) (lf 1810635) (lf 1810635)) (lf 9445854496202495295672)) (node (node (lf 1315106069256880132) (lf 16107724912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135164195684672269221896) (lf 123159127523406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 1071971071261786192) (lf 1597603) (lf 1597603)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 15637733541) (lf 7379517368183718068248) (lf 15637733541) (lf 15637733541)) (node (lf 7181279307) (lf 9372063014101892137072) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 1153035864822644772) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3408215) (lf 10403029131) (lf 10403029131)) (node (lf 16443138213) (lf 8265006123018195828766) (lf 16443138213) (lf 16443138213)) (node (lf 5436465225) (lf 122608297689148) (lf 5436465225) (lf 5436465225)) (node (lf 131957302051020) (lf 134156257230956) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1220741) (lf 1116999920173121560) (lf 1220741) (lf 1220741)) (node (lf 138001528610995) (lf 131953610063926) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777815) (lf 107761535320076) (lf 1777815) (lf 1777815)) (lf 1675405039932047444)) (node (node (lf 14832377997) (lf 1008913531800387648) (lf 14832377997) (lf 14832377997)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 828752502127525924) (lf 14832804045) (lf 14832804045)) (lf 141304358953199))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 9371783742546483036184) (lf 15772115115) (lf 15772115115)) (node (lf 114912724082885) (lf 116008409333780) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 129753781469226) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 116558836432926) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 720654014831771656) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 936856480001851452) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 10603487262) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 8265042167208377647162) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 87970460172302) (lf 6510288969) (lf 6510288969)) (lf 16712130743)) (node (node (lf 105014166282391) (lf 13423108168) (lf 105014166282391) (lf 105014166282391)) (node (lf 112713432342661) (lf 113263120072776) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 12751994942) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358772929))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 11476983951) (lf 8855364980474223640600) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898132676) (lf 14161330214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 107764488110136) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435924489) (lf 3277173) (lf 5435924489) (lf 5435924489)) (node (lf 66524279136281) (lf 102266795671606) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745107) (lf 114358336749576) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 1153051260133146692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715631349911) (lf 1080963977066709046) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117047) (lf 9150539925943575281722) (lf 140200686117047) (lf 140200686117047)) (node (lf 761931) (lf 134149948997646) (lf 761931) (lf 761931)) (lf 141303956300021)) (node (node (lf 15101075617) (lf 1144027568137027662) (lf 15101075617) (lf 15101075617)) (node (lf 13490512007) (lf 9371873843126332932172) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 104464342564924) (lf 1990885) (lf 1990885)) (lf 3293443))) (node (node (node (lf 1677795335) (lf 3391821) (lf 1677795335) (lf 1677795335)) (node (lf 11289920813158002606098) (lf 7084369466302363254814) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967751) (lf 14161576004) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 130854635290686) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074117) (lf 3441023) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526425) (lf 9371846809433940754486) (lf 12953526425) (lf 12953526425)) (node (lf 9002984002601856041108) (lf 81373255860236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587536)) (node (node (lf 2080595979) (lf 954870335869190202) (lf 2080595979) (lf 2080595979)) (node (lf 35738356260921) (lf 9371846814931498893376) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056415) (lf 140748226986004) (lf 2056415) (lf 2056415)) (lf 8523833403)) (node (node (lf 1368103) (lf 16644595832) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 9372026966613175435342) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 140753864228980) (lf 7852597349) (lf 7852597349)) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 15637880997) (lf 8855256894083166552088) (lf 15637880997) (lf 15637880997)) (node (lf 15772278987) (lf 14966390792) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 129753513033766) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 16443187349) (lf 7822320294045380313118) (lf 16443187349) (lf 16443187349)) (node (lf 53331750395977) (lf 127557509644348) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 855781789896507442) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 139650191573046) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 130851279847436) (lf 1827015) (lf 1827015)) (lf 136905641205973)) (node (node (lf 120957017735316) (lf 12885426211) (lf 120957017735316) (lf 120957017735316)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 11141382182) (lf 778319) (lf 778319)) (lf 140204578824383))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 4093992997) (lf 9371810764144247308312) (lf 4093992997) (lf 4093992997)) (node (lf 112713566560397) (lf 122607895838776) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 1153019372550635562) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301854223) (lf 3309929) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730988573316399126) (lf 131951999451166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506252353743) (lf 10738532360) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 140751447654460) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 9371846811632964010042) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973286937) (lf 1071944681774759950) (lf 5973286937) (lf 5973286937)) (lf 17114783927)) (node (node (lf 8191210140627843104918) (lf 1008918479804039244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 116561655005256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 15839002732) (lf 123709622460577) (lf 123709622460577)) (lf 141303419248833))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 16040419471) (lf 8855392002071987912728) (lf 16040419471) (lf 16040419471)) (node (lf 8707854107422429315212) (lf 122606955495466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899593) (lf 17181376568) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 149538950201352) (lf 3408249) (lf 149538950201352) (lf 149538950201352)) (node (lf 1405189058262908952) (lf 7600923349557583544374) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1744981) (lf 134149546344456) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1153055658985029712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 12215148598) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 123157785346106) (lf 12819325111) (lf 12819325111)) (node (lf 1007699) (lf 140747018305550) (lf 1007699) (lf 1007699)) (lf 141303956283577)) (node (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 131955086458956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 17181179964) (lf 1990887) (lf 1990887)) (lf 3211529))) (node (node (node (lf 9740205143286557491204) (lf 3539277) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 9371765731446508404766) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125297862) (lf 13959422032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 129755526299716) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039678052057092) (lf 1597475) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622809) (lf 9371864823832450269238) (lf 16711622809) (lf 16711622809)) (node (lf 974937) (lf 90169349013516) (lf 974937) (lf 974937)) (lf 7852679219)) (node (node (lf 1269899) (lf 1116994973108994106) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 9150503900445091135552) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 93468420816916) (lf 1728667) (lf 1728667)) (lf 16846315707)) (node (node (lf 1499303) (lf 17046683715) (lf 1499303) (lf 1499303)) (node (lf 128107132035269) (lf 9150593983432754987092) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 1153014974101405732) (lf 7315693605) (lf 7315693605)) (lf 3490073)))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 127555698213028) (lf 7084387477402337886232) (lf 127555698213028) (lf 127555698213028)) (node (lf 1679437) (lf 14966423564) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 9003074048749571244070) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 134152768077972) (lf 9371846796239801221150) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510223437) (lf 130856044576828) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541573222) (lf 7674701319752812838968) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080563207) (lf 878307491057238046) (lf 2080563207) (lf 2080563207)) (node (lf 1126004372998013082) (lf 8265006138411358617658) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1630359) (lf 140746884087820) (lf 1630359) (lf 1630359)) (lf 1117027414004498644)) (node (node (lf 1302559) (lf 1144019869408149568) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 139650862661696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 801734202898137130) (lf 1827023) (lf 1827023)) (lf 9445881521099197104318))) (node (node (node (lf 13221568645) (lf 3277117) (lf 13221568645) (lf 13221568645)) (node (lf 7315365931) (lf 9150485864056349065240) (lf 7315365931) (lf 7315365931)) (node (lf 114912724033677) (lf 950352990869733412) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757368004680) (lf 1153035865225297962) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671480967) (lf 3342703) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 7084387493895012302902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353737) (lf 1044923083607834632) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911055) (lf 1153029269497610302) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330428896601853558792) (lf 864791194952532022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11732417495893935570974) (lf 7822347331036307374138) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16711885013) (lf 1153011674090078222) (lf 16711885013) (lf 16711885013)) (lf 66528440393785)) (node (node (lf 10805829785) (lf 1144026468625399884) (lf 10805829785) (lf 10805829785)) (node (lf 8412670172895966150788) (lf 131954818023496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 97867272781874) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1157564758318907584))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 104465014505614) (lf 9150593950447406153752) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644900102929465414) (lf 14161428530) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712081641) (lf 15570108476) (lf 16712081641) (lf 16712081641))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 1044909887320457224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192074449)) (node (node (lf 6789122479188201341064) (lf 864793387331960867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 1007643) (lf 8707800029585975410702) (lf 1007643) (lf 1007643)) (lf 9445854497302812360888)) (node (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 9150539936938691559502) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 1044942876427747396) (lf 1925315) (lf 1925315)) (lf 3440913))) (node (node (node (lf 10268778629) (lf 3457359) (lf 10268778629) (lf 10268778629)) (node (lf 102816619585683) (lf 8264979101420431556638) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 15839420524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 130855843250256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220755) (lf 878304192119652376) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 9371873831031705026614) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 93467883945996) (lf 974919) (lf 974919)) (lf 16443662515)) (node (node (lf 12550660251) (lf 13087752250) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 8265069192104676802624) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224371956932425629850) (lf 129752305074196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902529118)) (node (node (lf 15503646887) (lf 7379409281792660979736) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 9372026969911710318676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733)) (lf 3440927))))) (node (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 9371657641756916432920) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 136354475212896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 855774093315112996) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3473749) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 7527136360068471586846) (lf 12416606357) (lf 12416606357)) (node (lf 5436465229) (lf 16376389748) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218402152652) (lf 134155988795496) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 9371900852629469298742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827033) (lf 101164465455116) (lf 1827033) (lf 1827033)) (lf 66528306045013)) (node (node (lf 10403094669) (lf 927848738507571264) (lf 10403094669) (lf 10403094669)) (node (lf 1153027620231119008) (lf 8265096213702441074752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305045) (lf 1153049057888632852) (lf 15101305045) (lf 15101305045)) (lf 141304358985975))) (node (node (node (lf 1409359877) (lf 3326259) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8855274908481676066840) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 14966439950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 107763548586026) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 3162467) (lf 13758472331) (lf 13758472331)) (node (lf 34638441930803) (lf 113260301500446) (lf 34638441930803) (lf 34638441930803)) (node (lf 7584096337) (lf 140753059340392) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 882809985133166652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282175639) (lf 1008913529518686238) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 7527172404258653405242) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 1153051256375050252) (lf 5973385289) (lf 5973385289)) (lf 16712130803)) (node (node (lf 86441664369572064459407374) (lf 1008916274136809539) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 9371864833728054919240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 11946688562) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358969537))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 7315365901) (lf 9150503878454858579992) (lf 7315365901) (lf 7315365901)) (node (lf 121509793800333) (lf 1071979317867429924) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 17181327410) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739465) (lf 3506545) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 8264979114614571089974) (lf 1515577) (lf 1515577)) (node (lf 1080987069898653896) (lf 93467615510536) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 8560226106682844512324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560971784) (lf 954870335600754742) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117051) (lf 9371873833230728282170) (lf 140200686117051) (lf 140200686117051)) (node (lf 16711885001) (lf 114358739402766) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466033208)) (node (node (lf 123708011454623) (lf 1117005970372755534) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 8265069198701746569292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 882806692772347960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 1826876) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449976939) (lf 114361960628286) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8855337975369133785142) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 1153049057083326472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419314385)) (node (node (lf 7969822190145161560200) (lf 927843783054671907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 7822320312737077985344) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 10738630676) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 1351813) (lf 1144046257687216240) (lf 1351813) (lf 1351813)) (node (lf 99135754491495030974873608) (lf 9371954909019137376334) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8929278100447367282850) (lf 140751448309840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 7527091320773662916632) (lf 12416508041) (lf 12416508041)) (node (lf 13893214411) (lf 139654083887216) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1153051257985663012) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 16443138197) (lf 105563719991326) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192783) (lf 116011630624828) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307833233612) (lf 17181802604) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14295408773) (lf 10200834072) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 9372026953419035902006) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 114358605185036) (lf 1728711) (lf 1728711)) (lf 136905641320661)) (node (node (lf 14832279693) (lf 1080969474624847936) (lf 14832279693) (lf 14832279693)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 1810645) (lf 90170691387428) (lf 1810645) (lf 1810645)) (lf 141304358953151))) (node (node (node (lf 4630618117) (lf 3178809) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 7527136356769936703512) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 122605479100436) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 130853293113386) (lf 1908841) (lf 1908841))) (node (node (lf 2080497675) (lf 3178857) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407855638) (lf 9371900839435329765406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 78074452492296) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 1044942872669356092) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 8855337977568157040698) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 882793497424855054) (lf 8120967257) (lf 8120967257)) (lf 17114783987)) (node (node (lf 105014166282383) (lf 13422362691) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111478853765) (lf 9371873840927309676616) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474257) (lf 13154648132) (lf 141302345474257) (lf 141302345474257)) (lf 141303956250849))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 16040419495) (lf 9150512885654113337368) (lf 16040419495) (lf 16040419495)) (node (lf 8117504253868195217548) (lf 14966636582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 114361557975096) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 149534520999944) (lf 3309941) (lf 149534520999944) (lf 149534520999944)) (node (lf 66524816023577) (lf 9371783759039157452854) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728707) (lf 127552476479496) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171728) (lf 1153049061915164752) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88520954912905) (lf 1080971125167358006) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 116560715481146) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 17181032462) (lf 1007709) (lf 1007709)) (lf 136905775554793)) (node (node (lf 123708011454617) (lf 1008922871206674467) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 116561923440716) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 127554087092284) (lf 1876163) (lf 1876163)) (lf 3318163))) (node (node (node (lf 1677795333) (lf 3440973) (lf 1677795333) (lf 1677795333)) (node (lf 11289920815357025861650) (lf 7379517371482252951582) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858267791) (lf 14966882372) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 17181425726) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243006692703223812) (lf 3473791) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711688377) (lf 8855355989767643299894) (lf 16711688377) (lf 16711688377)) (node (lf 9003002017000365523092) (lf 7231790286609372577804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153054011731837136)) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047702584) (lf 7600977398250670227520) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 90169885884436) (lf 1826971) (lf 1826971)) (lf 17114816755)) (node (node (lf 1324087979878400006) (lf 1144050657881211000) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 110514274869385) (lf 136353267253326) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 93469494558756) (lf 7047258181) (lf 7047258181)) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 15637717129) (lf 9150404799263056248856) (lf 15637717129) (lf 15637717129)) (node (lf 13893197963) (lf 140751649439752) (lf 13893197963) (lf 13893197963)) (node (lf 7047274567) (lf 17181229094) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 16443023509) (lf 8855337962174994251806) (lf 16443023509) (lf 16443023509)) (node (lf 62127843418185) (lf 127558314950716) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 140749434224690) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 2080579607) (lf 2080579607)) (node (lf 855786745484361882) (lf 7379562422871689527354) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023647) (lf 134149814779916) (lf 2023647) (lf 2023647)) (lf 16712114405)) (node (node (lf 120957017735308) (lf 12886237248) (lf 120957017735308) (lf 120957017735308)) (node (lf 1613893) (lf 9372026958916594040896) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 91270203015206) (lf 1040479) (lf 1040479)) (lf 140204310388927))) (node (node (node (lf 9463472261) (lf 3178813) (lf 9463472261) (lf 9463472261)) (node (lf 2885984269) (lf 7527172385566955733016) (lf 2885984269) (lf 2885984269)) (node (lf 130305886871693) (lf 122608298491966) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820872) (lf 1062942977796046890) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10671480971) (lf 3342697) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091763) (lf 9372026940224896368670) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 87970057519112) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943823) (lf 140753058463804) (lf 16040943823) (lf 16040943823))) (node (node (lf 13745439023113) (lf 837769590141796387) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 7600977394952135344186) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901657) (lf 1098966279539032078) (lf 8120901657) (lf 8120901657)) (lf 16577781943)) (node (node (lf 8191210140627843104910) (lf 1117004870861127756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 8855446071655795523656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441441) (lf 15973220462) (lf 141302345441441) (lf 141302345441441)) (lf 1157564758855909600))) (node (node (node (lf 4765048839) (lf 3260741) (lf 4765048839) (lf 4765048839)) (node (lf 16040583335) (lf 9150539907251877609496) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898083468) (lf 1062965521945559082) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016101) (lf 12751192124) (lf 16712016101) (lf 16712016101))) (node (node (lf 149538950184968) (lf 3424633) (lf 149538950184968) (lf 149538950184968)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 64327135043605) (lf 17180983304) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1153051262549065832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349897) (lf 12214362166) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911309471) (lf 9371954898024021098554) (lf 105015911309471) (lf 105015911309471)) (node (lf 679963) (lf 1153025967741452302) (lf 679963) (lf 679963)) (lf 141303956185273)) (node (node (lf 352291) (lf 14228414548) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 1071961175657136190) (lf 1892547) (lf 1892547)) (lf 3293449))) (node (node (node (lf 10268778631) (lf 3359055) (lf 10268778631) (lf 10268778631)) (node (lf 12550824083) (lf 7084387480700872769566) (lf 12550824083) (lf 12550824083)) (node (lf 8191291231262545068174) (lf 14966980688) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 17181474884) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678253408260) (lf 878288798956634136) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16711688377) (lf 8855364996966898057270) (lf 16711688377) (lf 16711688377)) (node (lf 729111) (lf 738667308729532428) (lf 729111) (lf 729111)) (lf 111830139851395719213236274)) (node (node (lf 1532059) (lf 12482723875) (lf 1532059) (lf 1532059)) (node (lf 175926223011896) (lf 112163071557696) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056395) (lf 9932603412) (lf 2056395) (lf 2056395)) (lf 16846250171)) (node (node (lf 1368199) (lf 17047249022) (lf 1368199) (lf 1368199)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 11006345252) (lf 7852564549) (lf 7852564549)) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 127554490237064) (lf 7379535382582227583000) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162629) (lf 140751649472524) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 97867943788586) (lf 6912794663) (lf 6912794663))) (node (node (lf 106507) (lf 3473761) (lf 106507) (lf 106507)) (node (lf 1098979476094877844) (lf 7600977379558972555294) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7583965261) (lf 130856849883196) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666995278) (lf 1153025970560024632) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 1126002723126591642) (lf 8855301948771138011194) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 8560172032700990390284) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 10551960965571011592206) (lf 1144021520621748288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 7600977402648716738632) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089183) (lf 93469226270762) (lf 2089183) (lf 2089183)) (lf 9445881518900173848766))) (node (node (node (lf 10000375941) (lf 3162431) (lf 10000375941) (lf 10000375941)) (node (lf 7315218445) (lf 109961363914776) (lf 7315218445) (lf 7315218445)) (node (lf 130306960662733) (lf 14161313828) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282196226605860044872) (lf 1153051258388316202) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925142) (lf 7379535399074901999670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229322191048) (lf 1062937482117349384) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718415) (lf 8781587032269226901566) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573011789929414664) (lf 878307492667850806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732696719620923932726) (lf 8265069188806141919290) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564368537) (lf 7674593210272011567118) (lf 14564368537) (lf 14564368537)) (lf 66528440295481)) (node (node (lf 12953329823) (lf 1008919579315667022) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 855781796473192498) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 9482770504547611443392))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (node (lf 130854635782310) (lf 123155503644696) (lf 130854635782310) (lf 130854635782310)) (node (lf 100948774286038799349235726) (lf 14966734898) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145161) (lf 15838576700) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 140746615652360) (lf 134704738771141) (lf 134704738771141)) (lf 141303419363537)) (node (node (lf 7969714099905612644488) (lf 864793387533336634) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551866527) (lf 136351925076026) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608356753915930) (lf 8781587005880947834894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445854497302812229816)) (node (node (lf 1400995) (lf 1117024659922944112) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 116562057658446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1062957274937262148) (lf 1925283) (lf 1925283)) (lf 3457297))) (node (node (node (lf 110511187370117) (lf 3539279) (lf 110511187370117) (lf 110511187370117)) (node (lf 133603213631667) (lf 8855274911780210950174) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 15839518828) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 134154378182736) (lf 1941613) (lf 1941613))) (node (node (lf 14295408787) (lf 878307490654584856) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399027) (lf 8265096208204882935862) (lf 34638710399027) (lf 34638710399027)) (node (lf 581655) (lf 765688906493804556) (lf 581655) (lf 581655)) (lf 16846315699)) (node (node (lf 12550627475) (lf 1144021520219095098) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272032) (lf 8855365002464456196160) (lf 106115624272032) (lf 106115624272032)) (node (lf 1810525) (lf 17181081620) (lf 1810525) (lf 1810525)) (lf 14093884496544902398014)) (node (node (lf 15503515783) (lf 7600770210677578252312) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 136353669906516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 129753378816036) (lf 16443580645) (lf 16443580645)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p41376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x418e1a0837ea01f05c4807506186aa3f1282fc4d10af909fe1aa831b063a09fc7f5505d80e6333282dcedb0041416609783611dc9415e27e83e8a0ab040c0b050538b1212ec2dd505189fe04fa811c073027d2286422884d11d2228c3fc88a1204606827f3cfe7022e22940d0880390a2200a827c2710e5a0d5415f482b91b220aa826c141209722743f8c8d90fe1412639587270bcd411e2c590329fa723a47e9504581fe00827decfbd0341410e422884d11d2228c3fc88a1034215442d44fb99f72239a820c5a120813bbe2d0812306b63bba820c35b1de93ece2d0835b1f6540fe3568474a07b167c1a981b50af61e6a81dc59f06a63b92808d0110ff140e63b8876f0bcd4006268876f0e012006400900106e540de2cf877306be1e8281ac4cd0b1a13aa819c4cd09d5139e1d484e6a06317f4344502f899a139a816c8a3114140ae77f8140a053045c7f050278b3e0d9c357879e9f93193c7e450258d261b42811c4f70b51408631782c70ec5407e35a86bb0bcd407638887170bcd406e3578798910b160426481170a621664442501984e20c5a80bc2710635405635086a70bcd404e2a58160a01b165c806501191d222627e9c5971fa5403e2d0834b025e06d2806c5a9113223a47e9c7f911ce3f4a805c54b1f8d40260e5858b0329401e1aa831a9faf14ac2648fd6a00b3b9c1b8900391424006451884c9fff151c32d87629fbf166c2a18fde9ffb22647fdc8e911cd3fe6396812f04e20b7415f4ff78b2e1c94198877e9feb22647734ff3820606527f8c3850eaa0dfa7f7c10503293fb62cb872506761dfa7f5c22d0bcd3fa61ab812f1de93f7e0e68fde9fcf14c42d44fe58efe239c474884506e103e608080f900413f8e1e484049fc31664195816f0341221626e888511ca1fec3f7889b033e04fc06585a69fbf162c3d985be9fbb0fac442886391ca218a7edc4c90a4a13747ecc6411dcd3f5e26e81411fab221447287ee9fa70684280877e9fa30d743cd4fcf8ee61ca42cf87a7068e1e6a7e6c12302c13f2e31087989f931ca42cf86430bce1dc435087989f8f049c0b04fc584e20afa7e1c0b501a93f0626687151e4e179a7dfc8a310013ef61b88fbb8ff23ee647488449f6f049c39a82be9f6b0cbc1658dc49f67048c77a46918b361a427d8c53b0b1e13a27d7c58d075213a2315c2cf0a6e0512314c62b0c5214827d6c7730e6a1e6a7d5c8dd0feb228c3fa4fa98bfa1a2a0f2c1df1f51074e0e981e49f53023c1194fa7812e15f27d2c66d1f393cee284850b1e7520f645c883c9f471cb47d0c5470cc21d8242cc89710b13e7e40788049f3b10dc225857c9f370f2c2024f99886a15f23f5c08f0fd53e5e223857c9f2b0f340104f93871a135c1d247658a7614823aec75d0a161d92459c8d111653e463358688830306040bf80208f871f0c0024f8f82fe0c6a135c1d5055209aa3e3c7c700093e3630486889f1719e42be48cb9196238c4584f899ef21a3a7c3c66d0d1d0ef61c8844907793e161c685f709ae0e9a7c1c445086615f240fc8e1103d1fde0a287d18fa21fda7c0c57708a5233e38580f50f9f1f3c4674f7f80ca14827bec3910779233642b88b91199203e470880e90271b5c67247c98f92204a7bdc6871ef319b4337857c840f179c01082070bce008439b8f7782620b0a7bac83b06491f1640f87c50fc603d27b9c0db04d13dc60bb831a9edf207c470882e9edb0e44024860f07713dae1c68033074d3da62ed86889ecf0e44024860f07751fae33882328f9f1f3c3f54f658ce21a227b1c8111043238c41044578a1a0b0a228c4570aca11427b0cf2303313d7e29d8f5d8b1e13aa7adc67b013208ca455c7c91156171a348c5870a7216f2346c68d0b961a427acc1d700a607c27abc7d91eab23a43fc4f538c02198a7a8c5030ffa23644474b9f9ea22e7c5d1848717512e7e24f8493173d3d462528499091a2f227a7c04f0c3207c27a6c2230436180c3314f4b82ea3d2604c857c9e8f1bf42ff871c9e8b07347a1c2eb07113d063908f3f8e923cf61ba88d711b2212279dc59b0b6e16d43cc857708e93ce646288669e6f005c003860b07753cd62cd84cd0a721482799c59b0a861ebc2df4f318b3612b420784769e5f05c40d94f0f8b3a3c3a728ce510d96394a796cf270d813cae18f8f298eee1dd42f344079df206ec0bdc17b00411006203850908013c9e33a86730af93c962a481629e4705cc0ba80209e4315240b24641913618fe47288848b8719042e1863e9e3f05ec04d4f1d8816109278dc41708f93c660ed81dd04413c5e2cf85210f0e15f278ac2f10216058a27dc50109f61dfa789c59d0792103c25584769e23166c2588f0f879211ea786c3c90b3612c423b4f0b8ee61e72784c59b096e16242dd4f07881e1132782c59f0e6a1dcc3d08f0384aa0c72780c1451dff1fe447487ec9dfb0ba42a581649df716640b7876d034622063bf81679002228c478415d82ce14340ae431990aa238c4404317863215ec18b4ef9825205e40dd4ef78bfe198a77ac17d03693bce04184029de314dc16687469ddf06f47724eed865e3b8a775c51f0a16020c0818ee985e2058a773c5930a4a16042d44ee582e206d2771c11f03413b862c1849d08493b7e2c984a70a6216b276ec5830b2612742d2c5310b493b6e04680910af9) (q (ReplayFast.packedGroup 6 0x1d2a88bc89d0b5944560cf91139eaa444644c85aca21f219444a863507c613f43a4510d8816117287cc28b041a0b02871c1f5219709c415d482f8f8620ba821c327207f07d415d4fdb885e15f27e4c69708b93f0630083b49ee707a40f38f7c9e2b104c0104f058e5a1d8277dc3c907f923a601c803d09d1239602f852091c70ec481748e18b0e16ea46cc12b00411c3e3878fc091af165487c48d18a96438a464c593208522862c988a0880f168420348c582de432a45ec7a31f9122e62c08fda916f0d5478248ad86723bea454c4b3207d229e3368688914707647b948978a7e3c520d1c599034507be0ea81ee8b5b164c2d6426d83b209b2137c1d904dd09a60ec826883e307540f8422983ae08a21d1c38d07450e961c683a487430e341d043a7871a0e9a22fc59508bd137626484dc89b3132426c45ab8b2616aa3bfc5970efd069e2cc81a6833f16640cf41a58b3206923c0c5970f011df62cb877c8f0b165c3c244658b2a1192231c59508c511762ca845c88c31654230455f9146157a42fc8a310bd1f9e46887e6911f238c44747c791c61f1a42ac8e310a920e647188388fcb238c3f2480791c6201a438c8c510e11f7e46287de8def236437b450391b2140a44ac8d911ad2236472888c90db2394436481d91ca207241ac8e91069210e42188bc9127210c45b485b9086216a3e5c8970f951f5e44b87d6906722e441947e991721fa22e3c8e10b8d0f1e47083c68f8723843e1483f91c220fa37bc8c90ded171e45385c6912322b42e3488f9152171a2afc8950abd2236449855e8a07223c281485f9122140a42ec88d0a050f1e42e83c68f97217c1e340058f960012885c721214f1db40b790a683e707540f95109823e06862cc81a0a20f14c42d3c5930b4d139e29d858d09cd44160b881bd024606d23c1c5970f053bc63918ef09ddb16647764fcb8b3e3f2a867c54b219d423e0e5908ea07706fc81d500b85d2402a7d8c4cd1f613e160198f849f470b9c7d14f2f8b423cba785c59f1e153c6e2ce8f1a876b0e441da43bb87220eea380c4d10e01039e26980e68b83166c2e045bf8b3616fa2dec59b0b7916ee2cd85ba89df133427744e9899a13a2276c4cd09d9106e1ca841a876f0e441db43b987220ee223bc59d08ed0f561c983d48467077c11944798b3a11e223ac59d08e911ee2ce847a88fb167423e47a18b3e1e823ccc59f0f311e762cf879c850707841414efd824e3bf20dcc5a103713b962d08ee4836716840d941b58b4206d20dbc5a1036d1e6e2cf879a8f3f167c3cf50e98a8243a2851c3572145403e0df900ea0031cbc80047eb83be1faa7adc1df1eb53c262a08f089df3168477c5103804203e4090815ea2030eb422750ff82e243f60978361037716840dd44eb8a7a163c266811109d543ee1cc83e4a1f3067c2ad845e89d71c6427545a58a62164c0a2904b0b4943de29890f31dcd43d62078452a1e71fdc4524fcb8e663f2a878c59d07921482877c06b072e0ffa876c4d7190943ae31783fca1d3166c2c484b70b7921ce4518872a0a7166c829486387823c741f2886310d9439e39487a31fa1413e17a8127209d43960938162a1c71ca417a875f0ec61c447e44fd18b3e1dcc7e84867918a13f443383e88b53164c2d450e1828a3eac3a450df8b1212b422650dd85b6424a86dc599022e068286cc4a10da13ee67dc8374a1af03a481947f989ee1fe2432c8d910c94356825813c91cf23a42cb88e70efd406e2cf901a9047234441150d38eda165c19b87250efd403680690d189ee13d444050cf8e5a0ba43b150cd85ea1d72865c52f0eda0ce480650c98e461d2226dc4c909b5422e2cc908a8ff316641ba8845109223a446c87f911ae06842808748a18f0e6476548c18da6235c46c88c0a18b076c14d50c38e521d7a412c8250f9b001444b87cca1630d648584fe78b323f9a860c11702813b8e2cc833b1dc53eb62cf8faca17f132407484dca07f0f2481f50bd9e721fca85dc4a51cf1214606b87e190a21f8285cc13d0fe21f7243bc8e910ed051e31086c0827b051c27b813ca16f1fc442444e7899a139a7d7c4cd1f5d42d6452884f06ed230e46288c2a167143428f875ea16309c47db50af908a0dd2856c06b080942ae2598f0e9f7b16647de4fb785b63eda7ddc32b022e0dc47dd8fe0a1531afc78850998ee64262853c3391103165c44042bd8a6e0af27f2c5971fc9429612782baa08b0434010411382264112851c5a1025e05f40dd50a18a3a146c15f509f881e15f284ec57908a9426e04e80d0a13305dc80b50978d5e1f0284ac0a903310af60a08fab0e8d0aee15d851f0579415e82b8742910322040d05093820a049c29f8160a123159c2b4831a9fd316847f44fad86b23eb2847c54520a942360bb8194a0ab049c16d9054a1170684844cfbb06e9421e7dc8372a10b09c416d829ca1073c8c0c94f5f899a3d7a840c35106fd41fe264839909b141f601b80aa905323a44144fef8b1e3fba83dc3511bb141e67fd88d2a0ef0f04445c8e91116140a83ac72f0e66179a801d00306e93d762668f5ca0e715747f65071899a041429f84eaa0df1c0c3a3506d8b3612f42a085ba909f2144427506b91de21f6462887ca0d301cc0a2506785da057277ac5a106be3bd2832c5330c6a1d2282cc59b0382416213fcf2904fd) (ReplayFast.packedGroup 6 0x82976c1e704494bae061847c86970d2c16b90a304e20aec1268316a0f30d0483c52e98ce23e3283cc72d05c641e413887610576083414d52e7896a1ac437852e58e6a4b1a971d1a708c54b86357879ca5bf15942dd52dd8e06225477852db9dce4b668c58898a5af12bc23c52d5807a3df2969c3950af94b461158020a59f0a643ba92cd8c1a1c72965c2eb04454b2616f8380a58f1abc3cf52c58f564b0e1a392c18d5e3c2a95fc397089d4af63d8926185c6498295dc8a50fc2035295cc7b11ffd4ade1778380a56b0bbc959c34307014ac62c085a6a55f1ab423a52ada0223b9a955c3510f394aa63db8380a54f0d4435f879ea54b188481c52a38a3e06ea950c0730c6a3eaa94fc22b0402008294ec2e303ea0aec1c0828d0ea6087294dc29d054609cc0f39273004149f616b927ca53340e43cc52979dce0cd40b788991eaa442283cc50d0a160d047e24ee39de241e4469855d1eaa3b8a94ac82d10563efc949c8ed20e54a460b783390eda4032947c7210e8d4a360fa821ca51701ec0408020a51307a410e52878c9a19642f3528583ee086a941cf7305454a06302866b0bcd49fe1938380a4fb0d041c0527b849e0b0a93cc6bf04c949de0049272a4eb1dcc18d52738b22029c7b051f7816a47dc23052718cc21d8a937c0d1033e02740b48198a4db156c214526b845a0c72934c0b501a1499e05a819ea4cb16442be5263913a1fc444c8829023205040a280e900d60a74111826703da0ac28f0c16f23c13e962088591089e11340c28fa4a4c30d241c0485b90b6203292fce7709ae35fa35cc65d0eb91ace35c86b30bcd497630383b8a4b7020c1dc5137823e44da8b0c0b522c1496643f88030345217e42f88dca407480c0cf525787a2030479852558cbe12f420250c38f4a430a929c41308a9494640188dea49f40b42d4524d85e20572925c8950e8d49263b987a0a48f146c202524583ea0882921c3c908e9490603b812502bd446644a8865223148fe81685aaa47b01dc092920ca477142c28f815ea473010c1db52378a3e058291ac0a9004148ce2bc8452a463010c30583baa45f02d40d1510d87824432916c54b0cba0bec3b1522b8b02149424a8399229948a61dd860708a5489e0dd9225816e02f40105223815a4886257840f22a1487e2c88f23032948761e091b09e0f12bc783521b86b21e8290cc7a30e521d8a90bc1f700d148563948798a427142428e8162a423195c2f3520f815a409423e520d8a960bec0b1520b8c1e3df2904c2991e8e0a8a903c51f02c9481643e889ea40713fc22f5201890644328f8c10323e147fe127822b0436079c01051fd866a05bc8845103824a440a8fdc69723f3118c23084ff23ef156c0cf51f58792130a8f9c66b0d1547c617a815ca3df017410e51ed8a3611f28f5c365036947a6266857d09d2064c02184352319479e43e88ef0f053f761cc85851fba136a8f2d04d0b4d478e349877ca3c30ce486d51df80860ee28eec59702321c9442f88f10ef9476e20786b108e9476622e906b0ef9475e2c7811105b240cc274871b07723db44748224a3ab045c05a813f23a71fc48bb51d1811602aa8e7c58b032d473628f81b4a39712cc8b451c9897a162c2a085bca38f05c40978361036947161e080b5238a45da891d12309b9471643283e8a38721941f2505187d60fa426b9050905f02bc059882e852b0a540ca51c1825e1cd41b282bea2e714d438184ef072e0fac8b983e4a37f13fc0a251bd8e5a1d8a8ddc03d010946e605087c2a36f02b40dd513782de44da8dac059010946ce08b91b1816a235a8d7c367235b1dcc3cd51ab8f361e641938693034a46a623091a790fa1ffa85fc703217d469629d81111f5d468e2808746a34302b4068519f8a361d8a8cec2d92235466e3178402a33300f401b8450a32f0d8488d51958e6209d438051938ab21df2875c39721d546462ae877ea31f08ac18e518d9db602aa8c5cf551ff641ce8398ee291c314e44705189882a1a8c23a5187811e0c5a8c2c7210ef9460e18a857ca0f33fb483c8ef090bb13242028401077e0e5c42e863f09b13eae8b18fab219146060be81baa2ff00e4042517d806e113a8bdc5d50e3945e620786bf08f145060959140a2cb029c8b251778ffa21ec46b4f159e2a15f28bad1631f563bc28aac33b22aa3fb28b9c4ff0e8205128b8c03701560044042516f8cfe1b3a8b6c76d22d71c843bf50d78e06435a864c2cd219145a61e48476a2cf029c01051658826113a8b1c119059a05128b0c3c108bd457e31c888f911e22c28aec03d076d415e31a9056a2b718143b051598c0a1a228abc4110af9236609888d8a2ab23c47df81a4a2a7150c3d785baa2a31ac423c46418c8213628a7cffd0b51453626d863f1136169a2afc55f11e1452e088871ca107162c8415149825200828a3c5310b5945162868f2e9bbf0e646ef514380d604fa8a0c27301cd44fe30583b8a27b103c23a513b8a8644e62c585bca26f1db419a8880a26b156c22f51338b4e190426e51318252039a897c4ef225b3db4151512b8f9a2242894c74907b2222a893c6010771449632f8400a2473f5409f512183ea099288dc1f505853dde0fd8f76a233446c3a1510f912a443c88c83970e0613ba88fc1f50445447633b8232a22f05143f89116a23713f41f151198c6a))) (q (ReplayFast.packedGroup 6 0x167c2d09431162a0cd455d543186720cdc539542f8b3e166c2d08961133e263448e9409131550b69fe940ea8571b6c9ff54298bae081401054278b36167c3dd8c8aa84b017402c8260a847167c2d08961133e0ce448e5411816a3092a01c59f0b425044a1194071523500c5485423a822167c2d08a6d15c22af619c8abc98771eec61d50e1822e4382a10c28506354f9e28b851927cd507e2b7856d202d506e04a941aa26f1c9489b541d8ac2141c145828d2065506e2ce85a1049a4f4410d5419843a4fcc132541798ce0db46314c3586da30d2a0ac1f9043950462d0941128270ccc198832d14d550462cf85a128222b3c1958a74a823167c2d08329065e2a12a07c56f0ac20664a06c59b0b42502e08181d0a8131604948540786760cdc53b5405809e4fc2a01c335164950063b087ba83e7013c0f953ff8b3e166c3de53fd8b3a16849f053fb8c2a18ea9fcc30906d14fde02993f0a7eb120c97c53f38c4216742cf866b0daa1b029f8c61d03e14fbe04580c4a7db0b6494653eb80a64fa630c81f0a7cf0b5c16153e5852206629f1c56f0ac206629f0c08b27a14f7e44c92b0a7b715bc2b693daa7bb01ac93452b18a4a4ac29edc271063d4f6624885aca7af40440d253d58c764f4e4498818a7a3016406253cf8a8a16fa15ac11f06764a5415a53cd8a961d8a9e5c29b09ca0a629e4c6090d1d4f1e0e48190a78b02d4248911303453c7e06190a28d531aa41e784748763163420784af0d0a0ec422640b981723c7a1fcc3f90c0200f41dd5269890e49a23adc5fd0c0a1d6a06fc0df012600829e1c52d0b594f0627984ff0b4e40440d051198a6618d488c51e7891e1a5c8f3877d09ea13f42d3920508b9479e47788f110fa40b422e84f30b4d3f2634b8fc90e4a479a9dfcd091bee091472f53bd8cae1d82135c6f504d54eee01e860107f20ee2345c6710c121a2a9d8c10509d138de2978e370b594e3e461889e9c6f4e3c44f4e0987ae198a6f9ce651c0a090468c4df19cba37f411a8e2a9a37397468882411bf934066808df51a06090471c4d019a0208ec11a8cfa9a034ec47054cff854633de0708282846f08dc6808cff047233da680c23f1be108de68d8e09046e38da67cccf9047609046f94cf99a0208d467c4e3b860638ea899c52522654ee61758380a76f035c9dac7e111494bde29292f6a76712b42dd53b19a3a08dc71c4df1848a37c29d7c3051b494cde03b8020a62f1dec98b9336a75b12742538a44a07706fc81d53ab8a5e16a29d4c461274f15342d353a58a16409a9d1c79d0f3e1ccc81c53098cbe4c229d0c34f1dc94e7e2c185a6a73b160c24d85a6a73702fc05c8020a73302b408a81b2a55b01ac95653978a62128c03985ad2096458a447c88f0c754e560ee81db043d4e4e02284eea723163c8175311823e1c8c297833b26224b6696c85a8a1af05dc0cc4faf912a1fc486b42bd8a76139c7d7870301d20af20ecc1d503b20ac29c7c8c30d9d4e36993889aa717163c84653898c8e1aac37853878ffe21f43fe8599270d42f629b863500e6051485e83eaa70f02d41e085030aa6117a9c2c6bf1e154e0e29b8140a70305dc0cb50d78a6e435c778537f8ab2117286bd0d702810af639182bca6fb159c2b4831ca6f7197c202537983f218b29bbcef926ee06ec203857907a211da9bbc51d025a11dc9bac41700414dce29d8fae904b209413753718a7610129b7c5d30cc54db63d5835307094dae01f804309d140ee0b881969f1717f410f419b84663d6c7c5417ba6aa06e40db812d02f506460c8856903352246956903a80a3154c205840d1116224402887caa6d314c42d4480d912620329b3c1710b2206529b2c65f0de14d8e3b692f8a6c3369c6d583031b354d7e2bb844ca6bb05f40db52ad8a1a14742015109a55a44229adc255037547962c0852523c94d660f682b2a26305e48985357868a06da9aac1291dc94d4e0b88194a3cb12748f253518816118292ac54124a94d3e2bb879ca29304b48a44fc9892e102c1e08fc8a69b0d0c1c251cd8f5a47342df850b0a1a40f28e6c5690ace0d4c8e683530f3541de2ca9076a61f16249874fc180d60ffa761cfc11d854b8e97181a6a6971a4c9a4c3510f3d40ae08f902b221147561e091d4a68f08cc12a93458ee21e829a1c7230e422c529a0d3412686388c1208cfca68708d411b8d08a68337dc67a823b1bdd4cfe11a82391cbd4cf67318d17047638c2998c52f26614cee08b902b21b54ce60238f7ca66f1c9450b51d580e6475299ac54f0b514cce3c18ffd0b4d4cc6294853714a513762c284dca6574cac23b4a3ba65e4cb429785370a6628ea997c5250a56149c51d532d94ae14c45fa532b84b611d2994c6bd08f14c9e4368428a64b08d471953238e4a4be697c85a6a643413476e531f8232050298ecb05155a0cec601531b98220cec55c53198732136a98bc7210e46286a98ac537112a1fc43a4850102814c4e25a85c0a62315442a78880857b046415e530f89761702986c5410b7d4c2e1ef8de0a6130f242598404a60f129c2d55305865e047c4648370a607020c17281271e414c060bb9274875f0aec145821a821f0ebc0878fb0a5ff4b541fe52fd8732348297dc2e30e5a4ae297cc8e711314bde80892b0a5eb1fc444e8ee6a5e7151c32d83fca5e3002404252ef812a) (q (ReplayFast.packedGroup 6 0x14f47a7c58f09d1327e29e84e89937152c26783930e5a321e093852098df0be48094c5fa5ee068262dc12f058531664c2839913153156167938283fb0aec0fd81fd0302313e794831a988f1e8c90a4c41a3e61a1c3368798986f12cc77d4c358b0e13a2615c4e50775309e32592108ce7188433985e697cf162c9e74baf8c5e4fb25c3c54f0aba3f9a546c1f527cd27361dd844c8ac32a3415a856f0ada1584283944505722a9433887eb15260e0418d8279139a173c1c88b87051e13a434487b10e392e1e15c9445154a0ad45498a8d15b332341bf49cd954a511404782b9151a0ad4549941b2832093c0fb87eb0ada15bc18d827904ee19c40ef89cd18692a966338c41046a314a549c3430fd52a3664582b506fa30ca4e6c56f0ada00dc9fe8263011e008411982770635264e0038987802202aa15ccc671882090c63f42b5857251144c382b4877b010c30383bc930f0ae4a228c67188208d41218c5318fe1fac1aa941e856b30cc5f389230572264c4e68083130e00740048011175e099c0f0859d0b36503493984bf18ee2e1c5468ad9173e0ad45498b7109322da215ac65d043a07b415a49cd8a32141ca1f81649327166c2d08c36930f248c15c8aa5175e30ac184827703c22f9c2b7859b0a3216842b08507184e089410d81f704ae27344c38021007e058ca2a49878b3a167c4c38993133d309e0f089230b3a168401b93fd188e00844c3891d016a309a623c59b0b42311a615c92305722a945d7827904ee07845f3856f0ada166c2d08c6b063a30ac047822d186a00dc0108c4780ee30de0e88c32986b089410d862303ee179c01085ff007e0a8a552c59f0b420da455249938d2e264432e89929857167c2d0899f123a0cec49f4baf97ce0ae45d7829897cf510c6194ad98b3a166c56a8ad909062b4a546c59d0b3616845448a8d09062a1a5c3c59d0b3e166c5c98b8509062de2549d3111702120c5ba49938b3e166c2d089928573166c2d08c33288230cc0f381e912462ebc9f18c35170e0a34a0e82b927b651645f38c6718a6076c28b8507047a30ac6438c7f077a31bc26b898b152600843b0808b041a4fcc13042b998662ebc15c8aa50a2e166c28c85a10a0e0b0c1058c36857330d45c3941d051a30cc5d793e303ce076c491856f0a2e167c2d0850706d22f9c15c9141285e00840458261284e1d7ca15876098771aac35285e6986b30cc5d793e303ce15bc2cf85a1011e30d461d836917ce4504a2b4c3b986a30cc5d793e3011e08cc33b859b0a32168428381d102c6082ca194c3782c607424c9c99f131a247449f9311132530d66198baf27c6079c0ed94591246023c5f3899b00412f9e2cd85190b42141c0e8807702c52ebea068c32970f15b42b7831f0a2e167c28c85a1170e2ebc1608368970f15bc2b6831b170d2ebe2b7856d0b3e168418f8b8703ea0da25c3c5170a320afc552d40318d52a4e2cf859b0b422e3c5c38a8b15ae4c445c549cd993e316c11a8c46937f01ac06b494585160c6a491cc33139a26fc00b8c591876322ca0b8c35281e02741b5859d0b3614642d0850703a250340628163184e01ac041892318ee251437286e728022a4c14c820b06aa02d448d8c6318be0aa46274a939876505c61a8309051a3154620492386d6166c2d081d10a0e146461d940d02c6020ca0789cd137e003c0558391191615ac2b0847f12461134a278c82939b30eca0b8c8b186a503c1b5859d0ade15b42cd85190b42141c047831f03a250340538163010612fc63b89231906095ca158c37043926fe61a89bf18760daca06945928a526fe2b7856d134707840ef831e928b16742cd89a3137e035c9da93c2924730eca0b8c35281e167449181df011e0944613845b031251644e5945292471a4c61a940f0ade15b418f93db1246022c613826108b607b4133859d128a273415a8afa939b16742cd85a1154a128c54949458b3a167c2cd8be709462eba491cc350ada15bc18f827704ce078461d93db28a616742d08017018a1a4c2ce859f0b42309c130845b03da25144e68923056b1c9415a4c5986d64ffc6454c5598b2315411c8c9a98b308d41218c5898770bc4179836b0b3e166c2d081d1187507560ea8f4ea8b315bc28c827701cd3e7e7cf81d2a8ab07440ca542d91920dd261ac36b0b3e166c2d08c3506d250b416d81d128a9515e0ef82330bba0082a2ac5a10b3e0dac61a8369285a0b742cd8c3aa85b515428c85170b42167c1b58c3506d207d4160859b0a0e322c619940d03a2058ca168261285630dc9f654558b42167c1b58c3506d2146428b81f5058209cc0f0940f011e08cc61985dd28a7503c1b5859b0a321684283940d03a2058c01b9336a8a3160c948544f8dae4ffa646c189054530de1469400986b0dac28b8519186a3234a01944f223530d6a289453186a30daa29d45106d6513c61b545186d6166c2d09441282d513e16c9402a82f505c6355437a86e074aa26d01d0ec1512e85a8ee6a893094418f54478dea09baa22cc1d1882090463354438b361684a20c2f103a150fea068162a87b085c0b1543b82de436aa1ac59f0b361eec32e87bca81f503ca1a54018a2e167c2cd85072801203640681d2a81f0daca0754398fca1f52a1bc7d7101550d62b78561032d50ce9fe8264a863167c2d09431159a2d8c19d8a82a863) (ReplayFast.packedGroup 6 0x253e8078111160122468f2894f0e06403c7af8a551602046416687031ebe06fc2c1841d0e76127476e85a5113a01ac44a82eb21920a8c6e5862f1ee622443db51e5a50603a4a8c8a63059a04648f25519a01e2c32a2fc17128be3b92941c94f201e06fc5868a63059a046426a8703083a479426b82eb2506371aa2fc1b70116517a4a7d00f14c62c3477888dd205a3b724a6c94d129e0082170c2e1172947d620191f50801545e056847caa2b0b940b150678392040c833551387323b22428c8a5093a2142a88c1032a21190624a83990c82169aa88c53f292a3fbca3e8f22aa1f1afca86c7a10aee542e23c847d0792131a9a2d1f3268a1a1a7a4c59f0ee63d2418e517380e645ca1d7c1f5075d415682a9032aa0f48249f65093859a430282ac53b225d376e317926285c3301455a950714c6542c0e482e121262fec602841d20aa15245de94b5092a0e642638ddaaa17160c586852f0b524c4444c8c0f1eaa47f45ad83472a130724a0f5507980a160c76e8899113a3d5441488950fe2541c5868c05022e54245ad929102de50ec607819f064e02b405a8beb24f307d493c550985ae1cec84c83412551541e08b8723059a4c448fe8c0f16b60d1c9808267056207b417594f8aa0b3db4277550383b60a62a3bc53f28ed540616f911ea9ff02040f3821aa9fb51a40208037044953ee08b80e9027649baa7cc537028a1d24035862f044553de0f493eca9eb2e1c3bf54f383d20a8aa78d04b26d153be0fd8222a0c3142c2869060a9db51bc53454eb822e429aa5ad239296a0edaa2ec32f06562b3aa09d41328ba2a127f1c54109623f8a74ecdc50b723a72a74c33311ce13dc7a047f982de0cac3fc94daa9cf102c05a819f234e117a460c8c10e915366a6c8e8ea99b53346d454d59eaa3feca6a54e5865e0b3c79e8ef0a9c70b3ca70c829215d3fb608c814120561fb42ae8ffb1fd9537e1918fbaa9bb3a4c6dc85b91cfd536e0b7832b211553666da85b91cf53a8e7518dc8a9af1cdc1e78f3491cf1c841998375211621142ae88e6a64f0dd484588470aa2156c99354d58666534e8b5855d21b553461968fb928b5533e6d58e650b72396aa66ce4f0b723952752c32b022e50ec77f862a9d473a942dc8ea2a997034c3ec94c99eaa3fec0d1855d22d5531e1aa90caa98b1a045ad543f8b1614e4a1f54c38a6e0b3c3a448738d023c3478884090d2610a443994aea1c314dc87054c182de0caca2ac32328a952fe24f80a50d0210ac369887390e6231a761c40b07823b0aa5ec6470ca640e2a5dc6af06c60992a5ccdff267e38b2a5bc7230e422b82a3cc10328f152d60868190a96702d454554b18726133c29054af8d021b3aa56cf73044952aea558e890dc63a3aa55c6e70dca3a0aa54d2f70a7e44fca3b51038a1a440aa53c2772945529668b84d719d9528e09080e6a94339646fc82431ce9527e282851302c148de2859236a93b0494034549b879a485aa4cc5670af6064a754c1e103ba0b02753ce591cc6135c6bb4d819b023a9c26b8ea8a8bb0caca2e5497880a0ffc3008f7ca92b040c97b858f0a7e51dc30583b926d6064283ec17502060bc483e815ca9270d747e89097249152460b981e105061784791548f8b7e16f425e87b88e9713242c2888c8e8b1d1427a874a9fbb125c31a8fdca91b1ac4921548b8e42522634b878320d64d42a43c3630e6a049c172911aa90b0a8c14c86fd0505520e0558192a90302ec78d49199232246c010547f925e24cc010547d824a01e40af547b82ee3fcaa3cc083249951de0828f5ca8eb040c1788160a8e7163c0bb9471822206528ecc6b11e1d3b0e390876d0d2e476275ecec31d7951be84c8a18a8db150425885bca8d70c74a34c22b015551962c59464a8cf14242de54658a720444819436f86460dbaa31c5971ff6222c2aa916aa8c3161498c545f825a0374010545d86520cb453a4e519ca2393a9a3c095268d45d629b91749f5714dc7d55155823e45527eec5271fb923463d188d0951b0d24546542983ba50a2a03c331280d44ce2c09132a65b19c49e45163a6624cb2864c53721911bde29b91628997132c37b43c7871e0f1a3e5c38f0f9550ce2cf94329857182c61553b38b124eca05cc417017145962c89164a1330d6484c50c38a86430a8f5c12f23d522a62cf88a8a29b14942c0914c986b14e461a4be783962f9a8e6c1c72399516e3b6832d22d5516613c9000a6ff1a5c9bf8780a8ab20040d1537588f611e41e8937483fb09c40f481e703f9514e3d583808e5f1ccc3979039202a1e723b2c4cd0ec93f360de8fcca89f0a8c14c86fd0e39510e1c894418b1e50fe08884e8a867133c1c9854b0e5214828f3c76d23cd50be6d6836d1b51274e298852b13a550ae4dd868113c9509e0bb834724e9507e176837ea83b040c80552f78b1e4bda86fc391072a437aa0dc5390b0e40baa0cc2f90e521e9c9e6541787224bdaa07c7790af92756293853313a950360818190a80715ec0ca4d638d2e02d46b15401921a18d448053ff8b024be29f9c3910726152420153e386721dfc9edc5010341078e0f18237048633e2187c30f0af93bce2a483910726197c77953b18b3e133c1c98c878e6a321a917c339245d4e362a68460a5ef14fc9d852f38b06120c205938d256149ce1c8839325e548460b78c5e9fcf)))) (q (q (ReplayFast.packedGroup 6 0x4a4e3fe9292a4c70b34391889510563bc4157870304ce0a72915c335059a047c39182eb23fa1ff444a87f110564d64a7c521187a211f28f7c1ed29f1461e02a918715612ebe5d78742a3c7163c2be518780aa461c52f51d98e4253aa8ebc4990782539a8c3c05505c2461c58451a196aa045c8858c08a30f461c08b910b05ae16946045187883a52345aa512f812a0992894d48108f64146060802080ab01541709187234241442978583093a169c44c912f22514686828852f0b064b1424e85a711323d548fe8a2aa30f4144502516d84ee0c7a8a0c11f14b228ac24e8335242144a67aa92d9225144be2978583258a4b645345129a3fa28b2828cedd113a22548648ef10a5e1c8c16690158c5e1c0c17592629427284c1124e9583ea097a5f0cbc523c22cca583d36b28d1296e0398aea942301cc55f483f86723a52397c4b323b1154e32f9500881b1cbc9634055881a2814170840d0aa601542c7852f0b06107453982d7225e1c0c38d8713107e1c84508876d1536125476e92f9113a0c9c44a81f50e860aec317828d0439284620e948d150520fe55d892f12660d3452d4553883a29cca468e0715762a0c3b68721083a52342978583093a3b7497c8899114a0c9c7fd87e1234110361708055081a154c41f8a11083a52342c19291145528461a48a1094b71eac39a90150f3d284616b83810f5629a241fcedd113a2254297841d0b1e0b5c897870314221c843a1862f291a22647fd8e95064e107416b883e94230d2476e88991eaa107416b948d07021eac8f2483fa3ae07d422bc50b08ad154e2c1883f0ef60f1c390852f0b0612742d3889b10da22647fd858f083a05dc9c58199013a154c8ef84ef14321c842978583093a169c44c8ffb29ea0c9c390852f0b0612742d3889d112a1c0c3a38743058e18bc5084a13a3de0212508c41d22e208940f3828d100f461c0554553883a1c6c89784ef06fa0e5c3038601084a1bac2ac91e2881b01547af8fb1072e154c7038807083a52342c1929114561c8429787030b0616a444e8895081a1d0a4b5d3ed051a0aea206c3d7014a1032403c80714d122ee0b99140900f160c29785a911323d5420e948d16c650ec19385830a5e16a444c8f55083a52348f245a5869a514a2a9c0551f620e5c7af87030b1e14bc2c185a9113a22542d2877b0e421d0c1e385830a5e16a444d886d07ae05dc0cc809d0aa612747708f1d081204e45084553813a1c84297840d8b0616a444c8ffb022e226c4368f550b2612747708f1d0ab615642a9840d033e1df444580b30c2a1f2c45d869e8b4b160c29785a9113a22543818b15100e0b1c3a3871f0f5604de1a892c680ab169455680550b4a25ac50285830a5e16a444e889511321c842648593153648ac8288137027644a24b5ca731c0e2a745f08a068b4b01542d28a1314b61c8429785830e7616a49488899144625ac5628b2b12da3d5443b8ffb022e127416b921d29ea2cf419381f50d620aec13282730176030401081e72a0d296e20e948d1609284e2978583083a16a444c8f55142652347038a5a942714bc2d4889d0fe22b8c5838a1300e6045c0a282c7100d1696a8d916d0ef601542d292e50b064a445f08b32aa37015420e948d14322f84575516d80aa45b47038a6917c22f128b6c33d15da286c5f0c07320a101565f080549d2b1c848b594f50eda28aa5f0c2d71d2a2f82837c33922d92f861a4837e94b7296c5a88117287605bc193819f015a02d40fa906f17c13a5624e8e94a91b0b5c1a092829d2b381c74a8e070692160c29785a9114a1f8444c8ffb05ae10749418abb0e42468654180a50eda1df4349865f03ea5404132806b23413a5674a92e58b0610741a482d72506231651588c514d13a5674a92e51d0149b693690daa5cb160c29785a9114a1f8444c8f5505ae10741bd928323ca4a444be8979014a197c0fa93ed2a020aec0f4806b04ea30ec06880ad04c9479608b8b6302de067c05680b503ea2fcc837c6b104c93a5608b85830a5e16a444c8ffb1eaa0b5c2598e9524fa0e041938b87287606948b580b5168d3a562c1852f0b5222943f082d70dce41bc9488e9523c94a0e0bb827121220c5c14c8199129f023c4a751e5968a46e60fa94c6a0df2fcc74ac0a524d201aca804e07869a1eac9724d81858e41ba02ac0550e4220fe19e8b1480ab127402a8b04900f0d44a29405580aa16962c1833d078f2b3453988c516290cf61a882eb28a5015626485830a5e16a444e87f1112a226c436889907ae164c02a87470e921c1c3828a1914e6254c4ab81172182169428184d701da03ac03686170c76014445791b9084901562c1852f0b52226c43683d700aa1d0432f8d7b09ae160c0528ee11e3a102457d81398966523202ac2fd068628642c1852f0b52226c31f84d9073a0e7c1cb9133113a22543a184c9114a1f842c981390276140c30b863b115e22c440f88071072228c0e9832500aa3604703828d1d29015641f80a501a201541e380b5067922463d5834707010b861708891172a040c20e81bd02463cbc83393c7006e4742828c52f0b0612542d3889d0fe22194320839920a20f943a084ff0b49224617088911729253e02080aa912322444a78c0496031c84587494fa01e2c345de939714c5224660291e51122253c074852f0222295416681192641) (q (ReplayFast.packedGroup 6 0xd543dd82d91d3d5576a6982cf2a7d556ea69832b06662d5484c8c089d87159c761544f85461814a27553fa9be2d52a9ac5790331534e2158b90a99b1c6c7ae50978f36425c3d054038f9a205a1e9c3d30c592e4e7aa8ffb29a5157e3b6855f28b52d5e0ba857c963b2e4c58e833316ad2e4e19583391725479635791e4a013159ca014ec38af60662215c41d085607247618103201241f49e3548d8ae211f2a45c5d70bc21ce4a58540f8bc217741ca940ea8fb173c2eb8662a10317442ec81dd03b6198c10e4ec38856072476182ed07113b0e21581c905da42042158103278e419c01b806b1d862fdc29481c90e761edc04e8585083a51e45dc80ab07321264045809110c62f94a3685090a3a51d2a36c47d0dbe11daa35c883110e3fec438916b2717156421251a1824e0b0a761c42b039204149c5858f282e14fc97b841d23421074761842aa343043ca3e8fef05da4374a88949103b64f2a761c1c9292910ae215948d299a46842c581cd14b2161476187ad261a28fc907c635073252fa761c42b291a53348d0858b039a107453487211d8651b4528849f016a1a5ca459351064e0ce443e8a2b11de05dc846877d032e1d9c01f946a9d8710aca4694cd234229640e682eb147e29a41bf83271d863f241a18a2a9f930e6424b86350a5216640b7876d22d623ac47688ef11e21d2c43288c31f7e10241f183bf09fe483c0d34ec3947e125c5348ec314a2418c7e48a18a99b3d143d691a10b16073417595350a8251b42de847f06fe0c9ca6682cd2aba0d0c08b910b2a7e2d12a56c3f707ea52b2a9ac2eb022e14dc20e83b506fe0c9caad8bc522162ccc831908d15d603a4a9a555b822e556c1cc8dc7059a5574885834306922b32aaec3491629556e29b8c030e424a84aac90631609431e31a90c6876b0edc1da8f6d007a180411251a1a342450453151a185d64682aacc117214e2d3aaaac0731981468629b858b039a55543bd91a120c642341bf838901d20c9c3da9535161946860e691a10f6a0e22aaad5552aaf1eb47a25555a282303aa46c2eb2919554e34086d2aaa30f44010554f807e2b3aaa6d29506760aba8c8c74711a63d547fd919121b554e60b98282a91b0dac0ce948d00a933fe67f829aa91b297c361841d0e761a343408e8f1b6a1edc1bd948d2a9a2d52a46c6c3083a1a343409539014a0b346898b0903125232aa6c6c3083a1a3434080a51cd6397c6898c7d060206340c2922b1c59552e2e585cd0ef15526021819888570bac2155541942601ec112442b883a10ac38190558b1e044482a442baa8210aaaa3c5c90e7155160ba8232aa8714e4823913f1869550620e8111039a14e42cd858f099a06440ca936b0af64632a9fc0b5291554f61fb88e9077154ee0c3857ca53f1a040528d129d8729a45158a3f1d8629428d0cc0f14c647645ad442b822210aa359c671046510ae1b5819d00aa1b0c2c784cd083a1cec2158177291a27744ed8a5f16123b8c29b92a122ea167c1a3877326022ee4035857d063a09e41758f5f0cf60a343594ee394be30247718b088d670894943953688570bac3594427884e15342154b0ba3420ce419a8b0aa3432d5c19d8ac68d670dac0ce8055083a468452f95330d654946778925123f91ace20e8b550d861a0405295390d660b34584834d1cbe344c7358301253e38b2a9cc6811ca546868d08a5eaa6f089410d86231ded54d61668feca24f0fd489355338d861a32a98c2eb06fd54be0bb8773063954b6235857caa5700d42fd83a52a53216440581d2aa4f1bec3bc5525879a01ec2014dc9816a117a65fccbf1b9135ae2e585db0e392c063918b00997f35ac09d8cbeaa4722ec39a88d90042548610082c2aa3f00dc567551d8c16010c7be551b822e499aa4cc58f05265412a29c7350f3d4b16283857ca53f163c26681852457167c7ad808f0afa1dc41194de383ea0972359c58f20aa1c4c38d819502ea05cc2bd819127161a34055800d001e01049b5810f0532142c2638283069a1e843598b9f1bc5479639a87a10ee252640fa81e504bd45060e687b51e852316294853317610f1e1e6840480ab015407482e1078e23146279141258a461e9888a68a28301541e388c501d2313c0889140a1c7120c9cf4c4f823e3b74166904b2705231652f82e100aa0f1c0748537059a313c96288c51811313e1e3805501d20b3408f93830fda3d548fe8b54918b0cec7f643c780aa0b848c383c714320b8402a9187078e231416b834101fa0434138831705762454488929e959f023c05548c5878e381c2c188c4878f14bc07481171dba226444e8ffb0fe2430409f82c700d60f1c0bb8acf21c61c84a7a832712b2255452d865f044a088c14581e903f2313a871d0e3068e2c52871d45316292b3e76e852f01d222743f890c1058e0d0487143c78a5e03a476e889d0fe2430444c8ffb1eaa160c8f283c7064e2e1ca1d916b06a22b3a1e3c2c728a60f1a8f2c1170a5e03a476e889d0fe204fc03590c1058e22647fd922b1c0e0d2476e88991eaa4792915c72129ea0c9c1d7518794be0b8402a918701fa043458482d704e20d0418b82bb13ba276c94f5187a342381c584405580aa2ac48c3805505c248ac52f92c5023e302419d929305d6498aa83c58f2a0b3d7ca82535985d64aca972c6050e3948ae52f922b16a9) (ReplayFast.packedGroup 6 0x55f484c8b9f2ae62c1485e8aea973f21cc56890990fde42b43b981770b16166c20e835d173e4c043d082670e3e2c341678117065e3fb25cfc773063a19dc35f822b09822e7c20d8c730af942b63d48fdd86ba4b027ebc539208d3a8e2a083c909620ffa6afc41529ae179a56dc3bd03312b4656d87ef059e21cc08b8ad111ce162c2a0873b0d861ee42dd82fd2ae62c54167847f0d8610747514ad18fde0b3c08b88e70fde21cc56d8d5f059e045c2a0817705fa162c20e873b014a55cc7eb8703162a09c456880e901fa043462a87f30fe21f7c4248375064e303c4f98317063612f411585771f2a04e4a4b93dd17e52b460bb819904e22b4402082a09faf05dc08b858b181e300c58a84bd0b0a3f5c138835506361dd4074827102ee066456880370086010420082a10ca21c727cac3931f29357e2c58177021e51940888703033253946af4d83821e26026afcad1162934d624c80d69a473d8c9494adb8fde0b3c08b88e7178a1264039862b0fe61f7c444c0a501ad1fbe44487ef0b1655945ca849f083a24f6346868129b1217e06987e110e921766af85b91a691fbe3f786c31112150408b858b0e761ee42dd847f09622e745c180b523091fbe44488730fde0b3456f873b0a82162ca4782c7059a24f4ac2841d04e22e743908b95097a197c42e87030e820a7414d818903d24bfc0528b83090e348a42ec5850a82045c29b859910be2174074806b2245217e138829903ce217a49ec10f02222b7c42fc1770b162b440cc47ef911221cc49e8b8d0992150408b85370b321fbca5b8b9d172a2b7c25e9293112a1fc46c18502900f0efc56d47ef8a82162c5c68585083a2e743f784bd17291fbe39084c9022e14dc2cc885f0e06201c07493830fda1fbc3e8888b0c7e237c1df84db21d61d22403c27102ee06641508041100d217e264853721de1d1c1df885e9b070efc3a4814515b718bc856493d911215044398177022e14dc2c5841d021e510ca328111299a1c0c0cc8d83296e1d1c46988dd112a1fd40a2806b173a2e4c949832715b624f4a34831d1e520f2c92a4d8382ee162c0888199021e2b4620e898184e2201e1aa8806911321cc0bb841d2afa260484c88891b060b3456b956715a1360e44488731302426420e81772afa2dac08b90bd0a6e4a8456b4981883a21cc0bb957d0b1626044444ce18fb2034a4c0cce101d2260416382cd2b0a2dac0398fdc99c31cec36187b902ee10740cc923913020b1c166958516d60b1c39d90c7073248246c18217027633824c0c11721c242f45b54889ab060b341638873083a05dcabe888901d256244c1898115a209c414c835503f9562643981770b161074abe9583058e0b3444480e90332027409d95850b0a14dc1cc849910c62e0c8b88b95096a3332444c1170a6e2dacac28585263222243e89022ab0b46e456b558390e610740bb957d022e14dcac280e916d64e0c3f7863f2b05561e16c91b8ab0b05dc08b85370b16066404e8b6b093201cc0a287f30fbe035aabec1112af9560ea308b8cab030b647bb50e196ce43845c7557d8b1655f2abfc3c12365438631a80730e424382abec1992a8714e49b59542aaf7029469355798f523eb2abbc2cf022e239aabac58520fd461634b935110fe21f440188ef033e15748c252ff89620f242a092ff1fc543be29b874711aa237431f87f509b243bc0a250bd893e42f2ab3c585241d42f61cc90bc90e7162c20e8873059e55d4771956716b6127cab98acd1d471a047515573859e045cab9556b87322d3aab3c1172aca3cec59995672ad62d12abac873059e045c77188e716c555ce391832f2ae33d8cab7c84906e955b639a83630f413a8e16c868d1d4555ae03980b50782474c31555698e6a0d8c96355678932121c594553780e618aa8c8c2cf0a6e1c841999190a2530f2489454bf8f524b1a8ebc4b51e6b1ac43764873822e162c591816f22162e7479a8b8d0b0a475c5b59565172a21cc5c1840b016a067c3fd925190da10a624f80a50d0210a2439cb23022e442c5ce8f350b1605bc5c691d716d655945ca8585093e029443980ad033e3d5c06951d78b0a045c2c591d707322e0c79d8b950c6a52fa79ac11722162e740b78997133614dc2c584cd28ca50fc29c81110e060e5c9288adf0e6a54dc087956521e22e545c1849f081602d4a73819f077e13f43fd87fd0ffe3cd4436889510fa1f7c098874308c218bc34986c5084e03541b1809d00d61e7c84185b9080954de381925115be045c8858b9d02de107439d8b6b1eda44fc01e82d923ae2e0c79d9536a62702b40694867a1c2219c3f94f3b8f521ab425a93131e7616eaa5dc1f5297513e62cc840b016a121ca73819f09f222343fd50f18e6a162c2cd90f1079212c409888d90b763c8c20b857d0f1211d2ab2c7a920d9558e32f86ecaac31cd41b1879e9d3f3a7c52f4005800a1fa4077555f8e460b2c3a3555d8bfa198aaa6c40b0e953d8e16788950fe220ac8648ef118aa18ac15782b30dea036c7b15295814a1a0424f93269dc70b3ca6f4e9fa9a60b3c08b8e9f2abe2c24391955d05fa3b8c1ae930104ce3fb6a7182ae9dc72c2439182cf022e14dc6048ee31726553494a8fed11a61fb437a80db056643243158f6384de3d8c0ea555f865e2c22aadc11129993a7ea6982cf08561cecaad955d2132))) (q (ReplayFast.packedGroup 6 0x1626e94d302ce001416592511611001600294d30f9a0e6a3a2c35d0e891f361ae87cc87370e6c58444dd89ba534c4a4872305960cbc9608bb892932c2446ac005290e059a26ec4dd29a6461492c48c58a52161426c44dda30a534c26e88879612047ca6d8b5489bb059c8c2800529a60d7426e87cd865e53843a2c11f0e460abc133930089bb0d743b98177129625240418103294e3bac178831d24923c9409291fe873f533483a439b800a42c40b340f19e9215f2002cc090e8a4a54a69816701e200143819477118a0e7c24c839b05961d045638aff0732269a1cfcb2d226e2b92002c0f10e4210ac3a28b1d252a534c0b38135083a00141cd82c70596221c5638115214d0e6ea69874501e24c62002c8c5073644dc002839f15fd0e6e4628b2d073e2d22078c7210e8a4a54a698167026a1074152812711aa0b1c44388c509ba1d044d2849917622d244e789d1115a429c4d38103016602bc08d839b0f9a1f0c0fa88170fc607bc0788d709763269424c88d5083a059c94a8127058e221c26e8741118a534c3a2839916aa269e390945b214e23b427f9128934b4a545dc4887820a42a226ed4d308561d1458e929502ce04d4462800517ee0e7e24c87210b0a0e6426c8883110e21c47aa8ffb29923ce4063877f07ca157427f81a0800b231439089a5165a269c5d8945b115a429c2c288eb016602bc08d863f09b213741cf800491ab1d1494a94d302ce2354381947705b6492c9c594d116914e2e94a81670e0651dc20e8399076a3932925d4d1165923563908745252a534c0b3841d24962cb429987471e2223545a4863f2ae94b062998f3c8e8b1d1460448719106221c7fd887127161dfa3a2d2c10e8a534aa37d2f72952163c0829548a5834b041638167083a040c9eec3552505353e68c8cd7018e353a960c16724a2534c19992c0a6335344473811f158d4b0639088e709ee3cf294ad4d3230a30243a2d2590e8a2c2292cc2cb161149463819085820642128c2d0bd02cd43c605a840b27b943be08f80b50349431e7759492a17b040c17250a98b1e14fca548fc991d2058a79fc7bb0dbe0d6639a835924913c462c7853f020a52a44748b9e85cb049c04182e51e493af61b48dd89d3f04145cfc1272a29059e21581671d3d217e2ac84288ff30cbc79f4745823e239a1f1c5330b0a0e6426c874107c5028e20580b5173d02862c285290992121c205859907820e64568887910f621b431f8503084a4c6408d811d01460284002455f917e1b4a0b3c7ef218e059c531855f0e8a29642c287f914a2102c05a8807893e029442f84288ff31fe41658a192ace28fc25886bf2ada15dc92147f9893e1fe451587730d7e55b450c80a50d02201a3fcc7f91d7a18d405690a9147d1d162af90c70fde1d1452880b51e220b2ca3794c114553c4652880b5099a162c2cd841d1d7a28ac0bb8773258215f275ec16f065642240d147458a7213342af87ef02ce298c24f90c7122224543a282cb143251bca32943f14563af408790f09d7b0cac1cb870314c628fc88c88491abf0c8c1b947458a7213342af90c70fde059c5318911122a1d1408790f114320cbc08f929490eb156c9284745a18e1fbc0b38a63083a28fc31a87f9127a28aa2afd0c70fde059c531849f0b16107439d8a690f721c84199887514a21d142af82cb1432357c6c1c541096216ea6afca590e4221d4528841d147e3f2431a839914560d5475e455f86665344473855f1456047c760835514311d1647084b10e8921d624f80b529111d16a1f839728ca1c0c51f893d223228ac476945a8abf0ccc1ba94e911ce211431a84ff10ee3fec51f937f096229420b3d0c70fde162c0b382c7059628642af8a6929da3cecab28a2b14a228fc0b7832b016a4964568455f8e421d142af8a51016a22b443a455f94b2161426484b50abe21d68dc8a2a8abf1c842cc816f115a157c056840922a11d16390858b083a04443a28a51016a22b451581771b0624f23a2d4650e2614e408894cd0e8a28ac8c2893c8e8b12d44888915214e22b408a80ad1abe30ec23c4167a18e1fbc2c5841d02ce29a479d956514a228fc205848715a221e443d887f10da2254401874514b216141cc80a508491d1651f853328ca24f43818a2b21de1d1a0b3d0c70fde0ccc0b3874514a202d443a474586661ac43a28a3f217a3c423a2ca59066612d42c2849907321d1485ec0ad10eb532485747458d620ccc23c8409014a10941ba884f10e9059e3f790c70666244448a858b083a14e4a32943f02221c0c1cb924b145605dc49e84bd021e066404e9469217a294405a87450aa2153c0d1816722d5492e390945b214e23b427b924aa7bb06948d38b9ea64f1cd41b194be9e7b3cf43a352c186ba3d263b98f4925430c74437c67b0835201e197811f264d1d1620580b5090e3c74435886f10ea21dc44a87e1173e1d1440380d0a30b04442c581771b07360c0cc516d9e5215f28b0c0c707c944a643283e2a24722548d150ef8a023f82875c397287d438605a80d2a18f1fbc51950bd821e12f40bb81390d6215dc8b691289fdb01ac92a4b9f890e117a568c4990816458249ec1772af921ce39088ac8fdf162c5688b9f2aca10743f7849f12791fbe3f7858b15a22e7cab2887305fa4264ab98b0c973f2b443f782cf10e605dc17e8117083a) (q (ReplayFast.packedGroup 6 0x42b492880050a6e2c340748af326024304874828705161fcc5758dc31b1a1294461863504861b4a1b8cacd2ae628aa050c05101420dbeac38b628143423c050811b86c60b646e240a1a1320c9c1b58a2b022e1fbc59d90e916660284424837705b250ba050c7f12a6d01460288c0901422c24165832f023e046c0b783231f79046e5aa8b09065e0b2c1cd8bd3299a297ca7187448143014460480a1059e521c52f40a180a230244a48b55065654fc52f82db29a501461b5873b023601443dd8b151d7a0b2c17e8dcb01423b9ca398c02814322743fc82f114d10146028836f065605bc29780a1058e0b2c4aa895928f2040c575815d00d601dc03e8f23278a128c57d85ad113222747aa88651fc2068c08a84ff015a51d41f485090c6a1afc23d847d161a3c6c257856529050286191832b02de14bc1b888d511421c0c2c080a086df01441b5873b06de0b1c1658acd020652fa1b7c73b00a20f641b5895329260d741b749538a5e2b341578ddf02062316133870305e20a721ecc36b064e0cbc566949306df040ca3d94cd24760644a8f937c80a31f34028832b023b04747aa884506dd0476195816f1dda50ec50c405180a204741ae8dac823b14bc5668a2b0e46047c7b187fd113a2ec486d40518f9a14bc1b5873b0b320c9c197895712aa254c4ac8a19159a524ca398177022e1dcc285851b0e3e2c1418e90f709921604773822d00d6226444d889d20ea222c43688950fe217a4a618747218218bc30b83d90e0a135c0748aeb211a06442028591013a11fc57980510849046e297836b0e760a948f290dd05b6521c3dd8c031dce226444e8f5510ca4c0c5e288c51fc213fc08d811d03ea36640f788110fca04d4081815d1ada01ac07780331f6f128c1f248c585b62d8c138904311890c1e1b190971f6e1d9c1338306a41f3d5c06a51e586d61cec8f289490f7629a4167920ea3cb47945348ee316c54796a6b91e529d203a429792f502de0cac99d94e0a5eb28ac5a792f521814796a6b91e529d30b3c5158a5902de0cac2c094e59142357aa70ca590b0222841b751e586d61cec8f254d78222535a8f2c2d923ca372aa6bc36b0e76163c0ca857b212d47968f287c0a9a70d8c6e254cd8b2251eaa5fd237292552ce25180d6a12f1cd41b19096a8e3163ca384ebd86d60674a2e87bb1d791fe608b87f8a953159c0ca54978fda18aaa47c7130e0147961b191e4a9131dcc5a4546781d24c529c5c589097616f27e3c2db1f8d4c662c5947aa60b05bc91752c1815a068a94ac0b5298149661b19522a4a3162c846524b9db6106a907c2d91b95200640081a09e773cec35684b50aca159c23a851b0f314436240910ca3ff407cab651c383ea1cd41b182c2a347407c92451858a5e0ccc390811729aa2e1c894c89917622202877c58921dd448e1d492f6a1df4f3c2de84bb0f71429e287857ca08f0d749804fbb859e3eea7dac589095a519c89e4f49895a16f279fc4a327853a768e1889c855f1c8c08f82ae814302841b88b05119251dc08b8a189ae3179c341882d882208b433e42af855e20b48168fbf1ae123561b8884911aa23226efd55f11a623747aa902d1ae33bb45d8c5510b512d9e7d68f3f0f812d26357956c95ff02d42998723065e047c9c381a495cb1ea49874abd90ee47da4e8c4f72345273e2368520934f1afcab64989865e0d746ec495f822e067a4aec6b10dd5252639a836b0e76524a46ac4f7224523161aa8dd88ff31c8c1978f628f9b0b2c1678a188e970c9c1ba442b8dae49220b3c32f21dd028629782cb260900160b380050142072c20e839b085652542a281050396107497b858b0b7a411c305953d02be04940ae8391021e0a544cb8f22814310ac050839b02ce00140e5858b28f62c6c0b7908f15ae0cd408f87230a8a16f45f3841d0e761f345b385330e961ee40818989131615142c581cb0b7a2f9c2cd84c105e251d4920949f02ba1474090807d0042420c20b918d01161e2423e474b88fe067425a8b7b29664e1c0d3439b82ce00142a2858b039616f420e810307364bdc8239495021e0fdc0ae829502ea02ac0c8439b82ce001484780a1118a10ac0b3800503962f9c2c580a1211e51ec3a587f902ce001484780a1073523161658b048ff32fec0ce87a906d22354582474b800a1f340b3439b976a2c1429986350e461fe2050c167000a15142c581cb0b7a2f9c09a842b0e760e6c4a4908f28f623143dc94b7096a2e744d2874b12be2c5c58c895d01411d2e2cc816f0eda1dfc475874b08162e0a4d2c33b157925264a4800502ce423c0e5858b28f6040c2a289a5058e058408a82cb0e42429c56649a592920e6c0028167211e10ac0ce81cb0b1651ec1b485450b7a2f9c23f833305e23a724a4c39b000a059c84781cb0b1651ec215819d06d22c5446ac2f11f6923160b380050396162c1cd854508561ceca474875873223121cdc00502ce2f9c3d48585039610ac1cd8b9528f2483c5b547cd839651e21cdc167000a0e6c84782cb058e2f9c3d481cb0206057426a841d161a51e403e868d076e2bac3408dde873700140b38be70f5216142a281cb07361f3443a94db110f0454a3a4875959a2d6c197811f06ea422c43a88468f9b059c00284dd8b16072ca3d439b800a423c0b34005a9a600141658948800b0014a6988d5110d) (ReplayFast.packedGroup 6 0x470c09881f504ea407c0f482a327da086c32c917e91570dac2d1819d1156241602a8b38915714bc25385ad113621b45a28b3b1083102c2c184288e7b01cc82b4695881e12acac684530d2645ba19fc4ff08c505aea7d813e825707240958a2b03922854095816b0d7e56345999397067e2b321e2d0c9059a376a19fc3512b2905ae1a8852f094e16b444e87f1112a226443b8f550ef60dac5158117168a02d48d9921d23ee067c0d283c507862ccc349869502da05ac19f8ef12b2a2b3219fc97712f61c0c2738b4f0e0e1c14455912b108201bc37b833e82570d442978a15094e16b444e87f111323d542c8859902de04ac08b943b033e02b4482840f0d7e11f428d83bf0a1e1e842bd826324560664074813f018e342460c82ff11163414860873d051e345a482c52f094e16b444c8f5502de04ac08b819f016a47f44828afa920f04448b949058a5e129c2d688991eaa05bc0958117033e02d4056889d0fe20d4444f88c30e6a27244e582df03ea3ddc15d89050c5e540410e806b027e03a4146929a920b07d48128264825714bc25385ad11323d548fe81c9143204ac35f816f06a214bc25385ad11323d5439a879f06fa565a366c11109dd04ae29784a70b5a22647aa91fd039228642d1812b07ae131431a816f06a214bc25385ad113e230c44c8f5503921cec39a82d703ea470c7bb8115033e02b413286930d761b347a6867f23320212095c52f094e16b444c8f5523fa072450c816f06a214bc25385ad11323d542c8859f03921cd4ac8819f015a02d4483890514720b5c0fa8f7723865624a7f82650a2604ac3c48f231e29562e16b91c2942b285424884a317d61afcac68bbc942b562c50a81c9144e0d4435f958d165e4e5caca8ac8942b14bc2d688991eaa47f40b7958b081e22743f8859103920d4435f958d2b322b9c50a8073022e04fc0cf80e9015a11f4131851b0a1e1e842bd922b0331566635f835102de1cd43cf837d0d7e565eac7819f015a4482ac6c40f0956490aac5c52f0b5a226443b8f550392562c1a6958d144e2d0408b91f70d26565639a81f504ca564e9a3825eab1b14bc2d688991eaa05bcac68a4d016a067cac8c2d72b1f04548e1558d82de22647aa8117033e02d45f5558b91323d545ad816f23fa2854a8d8af6ab130d24964558580e603529d3c7ff1eaa21f444c93a708bd560e2ce86a920bd55f63cc879b0d260c9c62f81a30aa2156c2d39575a40a1182ab5c4910b06169c44c8f5510ee54fa8b6c3b122d9559e257840f0d5216741e4918920be1a141d58f06a0bf179c794905eaa9315442d3553f881654de05a9202aa2b02b48a853498b224d229d4c59108fe12442518bf3178a103c9a4c3a926e60624227502b892240aa965d2af0a364d22815c52f168a2944251816f175a4dcc57d8335059a03a48154c5f8ffe3d5443e8899275120ae24884a315f653e457542b388b254541598b4f016a4ac444c8f5505d649fc0d242b3859a1c8c297816f23fa0cd462f87fd0fe220ac9c386f705662ed403592caa6931ab49a452cb83da197c965551594560cd4a8a52af881e12bc95755238a36144428585910b3e06142be8411086a41d432883fcaa2b28ac52c8a5102de124462f54f9881e22a2a76c11121ad53a6a9a844ea9c719142004aef95de4c445eb54e186d6067402a8bd4a9af15dcab647f985e21fe282dc513024a416aa6ac3cf0a41534e16d810302b9481e2859206a31f06048c7802096e70b845b954bf82ee268aa53c2391b3d5176014937d8bea074a99dc06b07d1486e39a921a9857011c6154843894216b240cc8431031436631a90d8a27f13a489f9032a4030f049e1889910ee4802927d24f1099046e07d811a823b14bc08e5319823e0cbc0d2411d908a21347fd902d02394c0e0f081dd05894bd6199945c946f001451b525186da36aa914c1131ebd47960568f12a32b50bc6e650ef83c2077c18b4da5846a3692821c5670f353ef61e0848107c93c062d180049d7b181c302902e9b8b1eec6e54d9990fe200c0cf4d8d8c0e1a226b6c5d30d112ec65d884a109122d025d8cb29091e2cba57fc103278d255e2bc819692a7177c34448e7822e3c040cf48d58a1a470a1ecc5e70e2646520bfc2d92385028602c802080a30dac39d80510ef602841ec85a311ce0bc446a8da9059605fa473c7cd11ce252608b811f14310286050908f07b123562a290ee87b3014439d877b06d61eec6dd40a181420b3c1ec80510666516c479839b909e357a050c39b0e760dac028877b05b20282443cb332ad62cea1cdd58700a20b640fa839b29a228aa1cdc721022e535446987ed29f105fe1cd8af2823b4cd48b5411b82fe529a050cdcb211e1eea028c0a100a2046c2a2832306560dcc4228f55110e3f8208dc11b01420cac3e6811c86df48a4227411b80a2046c167836f211e29a21b7c11b058e028439a832b02de0d8c0fa82c306460454400411b8142014408d908f1dc629a208dc0a10656046a050c05101420b2c1b787cd26322b323fcc07d020e05721b7c0a1059e0dbca4383d9ab0e28aa1b8c32f023e422a050c05101420dc458a8b63263255cc534437186e24c641ec47458aca3c321ecc5450b462b342c580050b7a2cec23f84b7095a2ccc57f8b4486e30dc41ec835d1b8a4944143930087b3168c193832f1432))))) (q (q (q (ReplayFast.packedGroup 6 0x226445287cb1eaa1f84056926e8567045c390852f22160d244be89790ef61664aac84c91dce0b5c44c889d07023d5444588950fe207d41d787cb057622c494d80c100b22d14a8083c10cbe2f820ecc1d90b4607241b5819d01621b0c02a8a4903b207241598a68948b13342ce840f095e1aa48b649498b3a427a318c491016a21dc7aa855d0ab2480a159c0b10f564b0c31881c901621eac96582b302224dcc2978a19145629444a4902b147e1c8c9c391fc856718c40e480b10f564b2c50c8a51129212441594a15a446067a19ec40f0271076619e85a303920dac0ce80b10d8601540ec8bda92f7167420784af0d523c1c342868320bd244e24880b524dd0766489833d0a5e2c54482889d112a3bc438181d89227561c058833d0b4607241b5819d0d8601545ed82d7069202c41c0833d022e14bc4f989f716c605bc48288991eaa067c05687ca920b3b9c2d693a918051f2e0fa82bb04ca09d436d94f718750cf619e80b08c63381c058c0b10c62072453140b18b4607241b5819d0c62015405881170f962bbc482931122162b241a185a30e76243e3db93b8920b2c042978b0f272e0b345df82bd17fa3b9c44e88951de2405486448b18e060a345d7483f881e12ac9a4483d894601cc88b4837816a47ea412c52f0c6a210c250889d28ce443a318c8370c6202c40e4873b104a461c50c4837906e02c441e8edf1132227444a8ef105d61cec2d187b7162a49fc5c9483d906e02c43818edf113214bc39d85a30f6e07645c983272771076644e8895162a4d0c16681d89073110c21b8474906f18c4058873b104b168c3db927c903b02ec82843af81d2450c1d747cb8e76168c05887b72b1118c631880b1039214bc25385ad11323fec39eca69107e28aa318c0b10c6118ce2c88579030a1152318cedf11323d5439d85a30f6e0bac1c08327172650ec5b145c78b2203a40c492bf09b50cfe101826482570cfc09542498c760e8c113c855116104ae24891f6816304ac3b981770b3e072429780b114c6129c2d6889b10da089c52485830d1a10a434080a50812344c63e818d0af9089e29784a70b5a227444a889b0c7e207444c88771eaa05dc3b98347063a089c17e81c906d6166420e85910c62252450c87230b8e1d0c31a8633147e09248d28a588493160426c913300660e8c074885710b2066441e880b013a0c940e982488b8f14bc2d6889f1186227444a88990e0607240bb8773068e0c7411687231052245448789132602099c4d182fd0b3e0dac45582eb14b21324383870511161cf43a086d10da61a4c30d867f0cce49242e39075106e07a419282a303124efa39ec72305621d24724861900ae07c41928839102118c60e4877324361a4c35f8a51071f02d48fc40b1825605dc3b98347063a4c044d1859f0392168c05894e11dbe226c44e886d112a20941c78ef115e6160c3188b05099a163c2be8409085118c629784a71dbe227444a88650e7a3bc4575895915e61cec26a913305d603a413b86308d171e7434994ae8c6318c4904822500f6020496846318d16079c567929e871f1c0c41281170b46072409580b129c23b7c44e87f1112a226441483472602099c1c782eb20aa2c1439182cd23de0ac21c7c2eb104a168c0e480b129c23b7c44e87f1113e230c253852f071e0b343a0955315e50e3e26a8703218203a426b82a31ee63932058c117025602c41c78631161a4e5c1668ef1177a237415e902d1dce2fea318c12b0ee614bc90d86930d7e2fac24880b518be47dc90285ac871f04ac058852f0e06209458693970e460b345de82bd17f63b9c44e889503b343241758dda816305dc2538edf113a229444a87e101623bc484c897b01d244cc0888b04816342643818edf113a22540bb8773068e0c7498089a30b3e14bc13c88ab01622c141758723078902c608b8edf113a1fc445287e1112a226441484a70b22099c2978599099224149cb8723059a432437b81d911164304158863100da01bc1c780e901d607c40cc8811102e02743e387cb0162034a482c1171dbe22743f888a50fc2129c29782eb120a25ee2c88199013a034c06b80ad016a25de52d8f1315f524164ac859101d20624145813f229a01ac52d8397044a4a1c208867108a922ee2c794ec915716440bb84cd29da04447cc84ee904b426409541ed91b20b0a095c1c90a5e168c09588ab03da05bc41293ad0b5a22647aa91fd06a2286435f87352a1a1e7c056837d2b1e067a412c1ed02de22ac09585a3022e2094a1d819f064e02b435f82632a1a146c7ad847c904b3d5444c8edd1dbe2f521a6c0fd117507b60e48a2b0b460724095890511563b7c44c889b113a3d54436889503da3bc441280ad069a2b32412c117033e15442ad8429167507b62d181c90256241476f889d0fe2226441488ab022e25ec4bb8b3b142a02b405980af06a21afc13281ed03ea2b3439182cd0dee313c158806f01b61bd44124a158256168c0e489051676160c76f8117113621b444c8f55142a067a482c36b033a24121a6c34d24f128562ad8428915704ac0e4836b0a5e168c0ce88ab02de285402a8bc9148a124405a8117222928560b781c90a5e129c2d688991eaa2854528956b149128568fe816f022e50ec0cf8327015a02d44e589c915f607d416f82bb04ca09d450a901f0c1a17fc9f64a1585be) (q (ReplayFast.packedGroup 6 0x41429f852f04fa24145778843181d2bbe29f8105224651dc38192f7072e09f444e8c0f094244621d9c2db069a4bdc1d98391020a14fc2c894ed04e2029c9e581db2089241629f8105224651dc38192f7072e2f1413ec52f04fa16b4469c4a3094e2ef213ec52f0e420ccc0938899113a3d547fd889510ca45aca2d87470aba0b1c0d0816309fe01ac7db958716650766815807f016214bc469890500fe40ac082912328ee4bdc1c880b111a62f14305859104fa07645f9840f095e1aa4229868311630b6c389899d0bcd076644e886525ee0e5c082853f0a5e076213ec27d113a219403f902b224651dc97b83910162234c5e283b30a5e0614053843d15de2fcc2ce88b1069a1c4c3bc85df2aa2462213ec59129da40ac05880a706aa09f2577d2f7072e041429f81d9824e12241e083e505b6076213ec10502ee09f497b83b3072214fc877904491a74bdc1cb94770e06041429f81270a5e0ccc469873d0a5e1c8444c889d1eaa3fec44a886522d61d1c2ae82c70342058c27f806b1f6d234e297872125ee0ecc1c894770c161c0c89181050a7e049c2c889ad15de234c44c87470b5a0b1c23f849102c62eb403b834d0e26103c35480210bce029c341845295df26b419987210b223feca64945b0f0602d45998693175a05dc57750c79f7e4b0284fc83f14a1415e2488b64a0ab4bdc1d48b6aa0a3129c5ca4b7b89222dea822cc190041361622a8451081e131260cc077173d09f613e94a280ff14bc03f873d016240ac02a88991ff6306483794871739306681581030b22015482280b120560b6c02a80a701520d344cd8997164600845b6c201298d26760f0950280ff40ac081805500fe3b9c5b59373171901fe058902b05b6049c02a8899114a227c7fd87e1118626746c2906f00fe040c2c88b6b094e3c9434a806b1f862e0a03fc2db024e040c1a680a7015201fc39a8ea916da152479293b118312db64c19258933b22647fd80b120560b6c081834d00aa3614837905080ff26745b6807f1e4941460938591172a2dac4cd8997173a12e42a48f2500f201fc5a4956900423c8c2b985771e2e0fbc8b24d85816240ac081859100aa3614822d0d71645361616d812702060d3405380a916d6266c4cb8d84933b2db44ce899f1b0b3c9460cc07900412bde207847881632bdc058882b859614bc08f8c1881632bdc41580550a5e40ac5ca80b1162f129c2d640b1972a040c29780b102ee0ad42c88b1726221c8c08f873b0b4616646c28b6b218e2e726c2c73b0b461f0444c852f171a13244458b9d07821dcc5c1840f1b092c5e08193110a5e4dcc58b884316d52c5ea3b870302064dcc3918591113222747aa889523fa1d0c31a8b1716da05dc86b87730b3e22c2815c0550b4606740e85025822e315280ac2cf14113d363f4885689b3160426c4f1589a613441414ed5881e429c23e4af780aa20ac0ce85a303a22b7c57b8b0d0a5e129c2d688a5109e2b346edc32b1abd3616644857c937f1f844df81629953268c8d14af7856a040c2c890d70152029c04e811b02ee1cec56f8ddb19521c0ca3b8b150ee6168c3e08f150afa103c218843515ee3b246c28e4d89ae2c12654c1030236164486b809d014e02a456f8ddb0e76168c3e082b502ee2c543b98e4d195215f4207843115ee3b52726c73b15be168c3e08e4d0b461f047a64af7894e124457b4f4d86ba39ba78ac511292539361939301051239541b68e649bb70ccc08e8b0d12b2255401084a729960dd405682c700ee484c587c1f72939244e24890e09057168c02a852f0e76244c38f85010e464d0c56f882b0b5a22647aa8fe129262b32489c19d0b4601540e881030a5e244c0588c4f159a2ebc0b7832b115a068c58a8f5510564442058cadf164602c48fe93731eaa2dac44c873c922706742d1805503a2040c2c8852f21ae0ad44898b0f189f047c1658c19865e50b2587c09d02ee16444ac8955161e2c1477388a50fc22ebc069849109462becab38aea975f02b405a922115f52c3e4aa8959013a05dc2c89373148a22c45758afb0ee6128c05a8b150666532a489c177033a168c02a81d10b2214bc39d859915be265c4cd811f26222e743b988b1171a1324773889911160efc9579493170614441e0857d16d610c4a9148b18b2213347cc92f68567020c79241d980d6058a058cadf171a4a5c59140558b4606741b581c901621b0c02a82b303b2292239ec4a30b59076615981d9039222c439e8a2b2812296239ec77b0a5e04449b9873d147e23c425188d7a05a16b2458c1c903b20accac3931114310ace0ec81c901620acc08b910b0b460dac0ce86c300aa2cec2d1836b033a1b0c02a958726222bca159c59103b202c415981771162235c4894aef895e29141c9913c91af045c988852f12aa25645228afb092202d42d688991eaa21dc90e88d715d60efc25c83a90a76296e32f83fc9227045c390852f0b224c442cc8b05099216047738899113622744528f55111618fc3f887e1077e0bac57780e9161e296c4898afb095e476a587c95912aa05dc2c884b92ace2bec24880b529f6393a577c13f09b601ac52d839709724492458c1d90162561c15947cb84564112159c11722164c441598acc875f103c96b42b3822e442c159834912fa25e42c881170a5e0b5c088838126e62ccc25180730b5a) (ReplayFast.packedGroup 6 0x14c417783430b2205ac035807315d62bec1e488d6918b14c408b8591033a168c0e887651162226443b8f55092202d490e888723660efc0b5806b016a11640ce81d105de0d0c0bb88d7118a0cec41b8ae691af43bc0bb85910a8e19841118405044a100c0fc81e9072210f4794894521ad2316177834321de13144d988c50c96195c794831d063608b413c8c26918b0d0c8778223044a07e40f48f29063a09346a3416b822e22943f0889d0fe222647aa816b028922c61a185a3121d1d96ac3819d0b46074403f8764915b3b9c2d6853114b122863bb86a30d15221e43b8f55016a21d60d281a309fe44d2421c11703491d962c88177068643bc42188350eca1d0c42f48438d62210c345485f8b5a14c453248438aee12bc89e86a907263ca4342844d0c021bb23b2c34311321d9441ac7b1256d1d965888ffb1eaa41cc608474389222fba345c59d081e12bc853913c899721dc7aa8ae9142e55fc57c433f8e6a0d8c98191fe84ff0d5419f827e89432e1c08b852f0e422e4c89442b385e20aca1f1c32b04f90e7e02091d085cb3d54436926c80ff015403f85a3033a502a157d209044907662859443073d02c613384ca80ff06742d1805503a201fc17284a101620764157858302de0caca7241d9865605bc297882b0d1607642c185a92522228444d889d181e18fc432849b27820dd457783d707c63c4460141d98a5e2f6c0ec8bd48d1721d4a288b1481631284195816f0a5e1cec2d1868b0d5e0abc2c185a911323d5441a91fd1fc2045427f8501016214bc2c185a911323d540d180ad113a219444a889b0c7e228424e956b15f642ac5758743160a0f8c1ba4743a8ee360485442af855e521c57942af8a5e377c46282ae8d171284195816f0a5e1cec2d187bb0d16160c2d492911132226c44e8f550c7e219424e956b23fa3f840d193c117e62c5408a80ad0d620b6c8558bc52152300c1cc83e3076a3a82345c16f0a5e2f6c43a872120de4a4445693c5024e0b6c4788581015a2f2c8168bcf0d6216b4854847f1e1d1286297874311323d548fe84a1290e2b7a250c52f0e8622647fd906f17390b960ce85a300aa074403f873b09421f0434582e50eca521c421882b1599210e29785830b52227c461877306ba1e74980869304ce0abc586849d295d1d9659d909910562bca172c52f0eca160c2d48899113622747fd886d10ca210c4c08b630e420ccca64849d0efe15742ac82e527823c444434843905612749a1852f0b0616a444d886d162a2c34199885f25f11d9659d898110e91a2e39d85a30f8214bc3a18b73113e230c3b28b7720a22c8c3b9835d0d151d9646b8981164512860ce85a300aa074403f84a10eca521c3b2852f1086313c56648438e76168ca49835d0a16147c980884304ce0abc5828af3093a029477388a50fc2035c0358ee8855f14bc165832f055d1d96297873b0b461eec3b288b113022cec5b18b4f0b061274390833325f23b9c2ae85591132226c44e956b278253244368865168a02b435890ab110f2cec24e88871666458477048b18eca21d429785830b5222943f0884f093a22c42a488e9014a035c4898b1500d64c449848afa916314bc2c185a9114a213c9a188b1162a23a6165832f06e922c629785830b522294427889d10ca226c31f833326224be41ba8b0515d615749e083e290eb2bcc9888bda8ecb248c2c794770a7e4bdca0b871b10ea049c16d8163215254f41f7807927761d9439b858f0a7e0b6c093816311d20d34a3b871b099a22c44ce86a51ec20084374866d1db521d629794770e06377c566852f28ee1c0c6ef858f0a7e133449194ed26d62bcc58a93430b06127419992f90ece4632250cb0700aa01fc0ce85a303a21284591852f00aa01fc3a1889b0c7e06742d181d10e7605dca49877306ba268c18e822d16ee266c5c6907510ea3bac5b5487590ea1c0c17894f2960f0154591805500fe06742d181d111ae260616d93dc91af2e749888ade894314fc2508b231087163c0bb877321ae0d74583831c894314bc25087438b52160c5bb44a1964614fc2c790d726d626042c7853f21ae4dac44e8895056a51dc38987030e36505c266852f296e1d1c163899d187646343bb852f113a2254a5b87430c5e1cec2d187bb0d1e1baa04dc41301350e6e26792d2860f08ec71940b186460c1a03fc055016201fc0ce85a3290e074213ec39b1149076683784a711ae23c20d0c14f044501fe0ec902b00fe02c413e81a11f6e2294427873b120a376c5b141a1866614bc390904511323d547fd916b0aba068427f87830d265324056945b113a219439d810305b6241485e900710862d6c207847d09424cec90950bd9ff6516c803863516b5411677385ad094e2fea803c3331ff65324a2d80ad10863c4c599427d83b202c403f902b04fa14bc7db88991eaa1cec4828b6302de0cac0d193c5015a48845f94fb79dce300a577c2e51789241616d8103120a421413892ce8e7b4b3414c427d8a5e09f439e83330e4222647fd94c922d6516c3c180ad0ece1a4c1d78843120b05dc138900684fb14bc390833304fa16a477385ad0aa2153c5da84910efe2f7c478840f218e472a13ec3330a5e1c8444c8ffb299245ac3c180ad0aba1a4c1d790bd04f9210e05a8b4484fb4f145d641d9816240ac03f81d925ee0e5ca3b87032246))) (q (ReplayFast.packedGroup 6 0x1bfc14e43b18762133420784af0d5216444a48183030a113c22983910d060b5c4ce83d88aa737242a98f5511323cfc5e04553a3fa285c8f08b12899706742d181d10256164403f84cb17de124442f88991eaa43845148531092202d40b5806b0aa63f12870c0b502de48bc0cf9051822e299a7e2cb3100e628a2265c12b00fe2fbc248885f11323d542658aef1b924a448fe8b129b9328a4565888116c1132e03f812b022213545f7849110be226488f88771eaa4dcc265811f066a487459848d7823e235a6ccc491223e4f7a4dfd123175525de05a849121c216b42a8854d09e6068c8d38dc88d17512418d43b389ee36621a3c5510b5504ae345834702560ecc03f81c91f8904ae1a383b30d1601fc0e48977137e426482886930e52152c2c881770b3e1dcc1cd910f094e04ac98385ad1dce15442a684f71f9e366605a8d9908c104ae25386930e522264452889f10ee213c46186d10c5e04ac4e48afb065e0dd435d86b5058e5132095c0b5271a04aa887cb0d17d6047c19780b5092204ac0d2854d2351414639490a69f9f44548918bde93af13ac5fd49bf868e01fc0e483b30d1625dc0bb859113ae2e0c35f8773129213345c685810e52486c56f811f137d275e82887290ee602d47e786930256275c2a695749f9f1ca4924832713ae447c44c49bf8ee6167c92483271292143c76a913d015a11fc4df4fc592ee1ca474ec6bf214d27ce08190d6937f4f5c2d5412b816a124487085ab064e22643d08f5510ee1a4c09549778ee6167c0bb85910b461f047d68c0b17322c442538fc5023e0cbc44c8f55223e06945f780ad0d7e3b52345c3b3068e072403f90e70b2205dc3b9868b17de2e642489129065e2d2458849058f360c9c05a84912afa13dc27991ab0ab64b8a345c6ad0d150ece1a381c900fe168c48287bd076626fc5ce8977209e2c524bbc9f713e605dc2c8811f065e13ac60185250b023b9c46490e111320dd45f98f55058e167420781a5015a040c4bb847d1daa146c1e787771f9d26fe60883b39d3a0ecc82784eb221e152c2c8811b02060bd44ce90d7013a029c05489bf23161f6444c8ee7208a2fec29684a7176a479406949bf961a256458284a700423b9c09289bf1149443e5ef92db15f5275e77389d722462e327e7c54b02060bd44ce901d0ebd0ece60584a71f8a22648c583b316213f1677393c317fe448c5e04f47a3163d1a74ed133209e445c7e788992246275c19990e10a9e443a4ebd05127862daa482c347039201fc7e2890513e627dc608912513ae2fca5d7c3c1274d275e608854b175e1cb41748e9c920b450c89a8347039205dc2c8807f13da27ac5f78a45120a275a8a1c347039201fc8999135868e07248278baea2672e6424883332253438488f8aef1132448c9e18bc0a24b05dc2c8840f095e228489243b387662412892d5830c9e1a1435886e89f8b0d1c0e485a30f7644945d74e9d824e124474e8c030b023f148704e9da5ee0414891839702c62f14035852d07823a749e15125a09e0d1a7e9c3331fa5447e2488886975f05dc2c884eb13af275c5ce8c03162a1604773811f065e22648708f5517e6488c0d249d79f9e2ebc44c8ee713ae27645ef95671e7e2ed25d7cf551ff6462c56f8baf066644660d181a50aba13ea7e7c19d222e22647738b05263a3f3a88bd18b15be12441998886a22b3cfc5d6510f816a12448aa93c315d5438624885ab110e226286dc54b024e0ba40b1872d04e20a6410582c09f8b0c9c7e250c78dce1b8422850bd8b22066421e84e8a1531a4c378504da09a16b2853c35d249141be32e8762a0573d547fd87810f0615749ed500785ce1d82458c2e711613f3e05a849122aa221c2a78f47913216aa788d04d1dbd3c3e0fc82229dd7129c9db8ede9d431dd43bb8c271e521cac3b04ddf872a0e4422a4d818cc25402627c4a717d12dce32e8224960730444408b1089972c0c248937309952c1e3c184fd26fd298632e911e91571984202471b872e136234ac40f24210d1e34a819d0b46074403f83471f9e29921a3c531022e06742d181d1068e4c0413b81770ee60c744d185910b3e0e6c116822b14aa1c6c822889d0fe222ac0cc80e9021a0a2c143813f004201ac94248ab833a168c0e8834702ee1dcc980827904ee268c2c8859f073606240548a6111560082577c58117fd22ae0ce85a303a20d1c9808fcf11562b9e17594f294c31dcc4d19075195122ae144828d1e8e550238dc1770ee60d1c18e822d260209e44d185910b3e0e6c08881d911561c6c6544a558f564b824c0d02d1f7e4da4487c55121b52206298811706761c9496c8b870aa2220246bc725110122c6396865d20c21d82456c53d20691d9691f88f08d2b561c34a407180e203b409f46958eca01fc34a8ee71162231427588ad094e2952462c85f094e2982458c5311dbe41142758c0a8d2b1a5444c8ffb1eaa29a48398a188d2b1d9444c8ffb1eaa1a5425388b120e6303a458c4a716191a562c8819d0b4607443b288b1118a14c408b88a50fc222743f888d717e6303c34a80ad1e262f14039890e8d2b227c46188a50fc216440b580d300e6027434a8bc492ef167435e86b720be4074a7948d78a62045c45287e1113a1fc444c8ffb1eaa41cc46b80ad12ee1644487c13f01d2435c04e80d691af22647aa8ffb20e6) (q (ReplayFast.packedGroup 6 0x2cc5a24137833a168c0e88071026e02ba0ecc72905de4ae209bc7290f4e04da059c117016a067c0d28551064e441c3cf88990d262af2057c531022e01c40ce85a303a223140b780af016620fc78983b1015a067c7aa8899208902ce05788c500fe076405985530922313a2a9cf551132441c8d28aee816701fc03888c50aa607647aa88990ffa1fc40578531022e06742d181d1097202cc2d38491138e27141a88a550d5e4b1c3b886ef0d0a41d2059c53115de27ac05941d982de045c0ec4553918a05bc08b8071033a168c0e8807f0f56154c44c8f5503b3067c05a8bee815f2314298811700e206742d181d100fe217c05783b112721f1c3fe8f550fe222648838aef13d62f04039813f01d20d4435f879d0f3e1dc40ec47c7881e05bc08b943b033e0c9c05687c6815f05bc2988117015e47f4a1d819f126e0c9c05680b5175620f4163882e815f2fbc29880af178124de0b791fd033e02d4ab48af890bf23140b7811700e206742d181d100fe0dec1be87ab1272217c44c8f5523fa067c05680b5126e20ba49cc4a709462eea49bc37b24f22c42417c5a3098a2eac6278af900e61cd46668f7703ea20bc04282650c4255748cc48c5825622ae03f8b5e906301ac06a47c78d7e1c6e8f6879e87631eac96542e3867205bc05a8491245e4f049d340bb8a5a02ba059c3a9021e4dcc29d916501d203fc7ca8fc1027d02be25180b5175d01c638d80bb00e202bc53483b10e3602ec03880af02de045c27580b31dbe22647aa819f015a02d47898bf281672ff477388991eaa067c05680b51e262fb2057d2910eda0ce42658581113225dc057909f14b102be4c08edf11e21e04349958d17d501c605d871b05c629a403f819d0b4607441d8871b01760b8c3e384eb02de045c29885ad11323d540cf80b3015e47f444e87f106d604ac4188145027e2f144fa89f100e2300a418c07317c11f1e25384a3177d0b8e26588991e7e28fc26588991e7e3b7c5de40bb8e360ec409587c701762d8a0b5c06b0cc2100a05dc19d0b46074409588310176288c51385250b023b9c25392d9113228247aa887705c620dc51083491e26563412c866112d63e8a05dc831033a168c0e8812b0b2222040b5847f094e23ec4b9897115922d2c2078f132b1a0b8c3968ee70d26226481583270176096416188d9015244020b5c531033a168c0e885ad118a3c4c05684ab079214c42a3859102d601ac45548c58256220429885ad1132231443b8f550b2224dc41b8b44926f14c45a080b502d601ac6c04831833a168c0e8812b107e4dcc27380e911f620c451548fb894e12445a04831910214c408b85ad1132227446287f1027e01acac487532a011f1e0958b6302561f1c38d8ac31f8a226443b8f55144e20dc510918b14120ec40ce85a303a223ec47e83490e5a0b8c41793b91eee07d43a9883105864a6c05d810d11b120be1a4928d2a023ddc01d80848f8f0ec403f8591025606742d181d10e362b0c7e290e11132462c417872d05c6045c51d8967126e2cca038c07101d61f1a49bc5910a6204ac561807302d602b403f8899231620bc1a488318b2207d415d82c304ba099413a85130d6e1de4aa28948905f14c408b889d0fe22b0c1b58ac5157e284449b893900e220ba3e3c7c710620b4a4b3c531022e2b0c7e2889d0fe20dac59e8b2912ce25a40388073105f20f409f80eb05a620bc0b54ac3894e128c5974a3b90ee3d5441b921d165d231643b8f55159220dc561471b876206742d181d10e3622644628a3b20a24bec7738b05226e3eda51dc71b11323cfc77383b1142b13ac5da48c58e36226477383b1033a168c0e8812b118a414497d8b511446220456248c59e7e2cca38dc3b1033a168c0e88f550e36132c0b78a3b022e28544624a3ba3fa1ec49308a1a918b47f40b787b1022e50ec0cf8327016a2bf417183808e3743841d8812b118a0cf438d8ee714462cf429893d88e3712e40ce85a303a21c6c516819d0b4628ec0e8471b8cb621dc7aa87b1022e1c6c8c58b47092242a48fb471b8a62226c31f82f70a8e196c3d892b90eba146c396870307fa1c6c56248c5a1c204ac4628ee71e7e2caa462c12b033a168c0e883b1118a28b43d8918b24c22822462c12b033a168c0e883b1118a12bc20785910a62045c3d88b35094601cc41e816b058e02b423b865d17d314248cf48c597d2372451d918b17d21ec446292bd1585438627583b0a0a314f43d884b90cb60ea41fe851b05ee1d8a59acb3523161ec49308abe9f8b3cfc2d68531143d372643b8f55145a2cd4abf8b4697d312442518b289477462c3d88a0914420b8c93f911e918b045c43b8f55223e487419392c9157d154e2988edf0b5a12445f444cb82de3fec7aa876d27c50ec603f83b114762bbc265889926d22312265c07f02560ec42658bef1eaa154c78980ad20a22d7a2a9c07f0aa528ee03f812b0762132c5f7883f0aa7154c2d187b7033a56240e844cb8922217c44c8f5521c22d7a1d8c12b0b2201fc265840f095e0ec409c8aef0b4628ec2d488991eaa3724251910f14523f14a8a816a9b932f0c51e91e116610ec603f812b099620fc2a9819d0b4607446e483b0a21f5454828c16f0346067c19c90509b93167426685910af6503c25782d7069a04444ce8199014e02a401083d123122c4ea93877907b3) (ReplayFast.packedGroup 6 0x368a5c7c2ff060636825c2c2431b692da65b4848d16f917e61198260846f08dc67c8247047a33ca136c6f504d900c62fc803103a507ce15481f297033afc6eb85b91d892dfe164931e834b047c0d24b7b8a8216ea5b2c53520d12d4635886ee82f305e40d94b4b825e030c59ec1710375238e20e84d5073252d465d47cf816a238c67041cf839e4f3a087d495021e5442385cdd9275e3702079c0db09ae1bd407987cf0e152cd606d80ee965f337c1ef8eb09657007400780aa9653006c00680aa964b105423e4b21893a02944638b1ba76a034a58cc35f02fa46b4785851f26b507ce407881f03e617141364afd8386048c3d3872920790e1e1a7838695f33a243a08e9295df3a243648e8094230624a2f49f18bde07541d18855102113fe50889f081e30d7c0be87730b3e03c21f4c4f709fe0fa256ed12f04652b560be87731e0640da1a0c34103f92b2633c8232958716840b8839a957b29547fe945a94ab14bc2d64a4d90ee3fec2304a3b8a6e0b3c3a34a398b1616ea513c6710cda0c72511c54b0ebd28860b881b6942328446898241277d284612182451a1127c66ff8cf5048e4efa476c8771eaa54da463c583093a16aa22ec8bf118e21dc81685ab0b5a1534279845c8f0b128cac2446188c6118427e9192834f1e143bf88ed11e2140c7df8557034d1e162ae85551ea2069a232c1c123910ece44c8ffb28b62274390811906623d8a1a3c49111c622641a383b2834706940d184ff0a02156c2ae846520d61e124b5c89912d5270e0e08ee493831dcc3cc49bf87be0e8a4bbc2f707111cf617c93cc8cab150c3d285be87e31cf414e43e382de0cac0d1419f866626fa038c19f00e2072477383f0833f19540cf948711323d541f191fd033e072456f491381821a52324c1270e5a192232ac89907c6067c0e484cb17390f8e4e0819e83b31ca43d1922c833f22647aa8067015e04ac03f85a3033a0744038819f23fa02cc1a88a170d7e56520cfc0710b4606740e88067015e04ac03f8a2901671e9c39492a680cf0764033849101663b9c7e740b380ce02cc0ec84910946129c0cf83e30256019c2488b44833f07240958b1916ca2dfc891865b16f63fd42a58f5523fa2b5417492191385019e0cf80670caa0cac2d684f71fc23d54462c8451abd19560cf83e300cd19261748ea880cf019c0ec81c91705171e81c91fe833f04ac5a28067833e019c1eac32b1389019e4e281d90256019c9588f3f1666448c5a7406781662314193819f065e1ca42cf81d90a9604ac2c88899114a238c3a187e10d261e842b985770af62b344be8979024e0ba41618f170c52019c489903907aa027432a83ab22b611520cfc9c503b207240cf92b107e33cfc82a8b8c833f02cc462832712ee0cd40b780b50e5207642a581c90b22226444d8f5510ee238c3a1863f033e1a4c3d1811509ee13fc3d0943308be15cc2bb857b0a9a3c5c2758b8d0b8e0f2c56f82e91d520afc32490390ec20eac147860502c60fc422645c7864e0cd40e485a3098a171c56f87290b3e152c17482c302c6017431483d4938307240958b2292ef04ac0ec81c91645192632a8649207123160ec81c9025623144bb89c1256227c45f989f582de1db486885ac93e32cf48918f3f1651270609581d9039223144bb8899114a213c4e08d5f1387132c5c249c1825623145a249bf9ff63d5488c497792ee0ce41958b8492ef2c641998b46918b07640e480b3118a4ac44df897706720cac2758b8e937f231495881d9039202cc095897709d62d441998b1a92d706940d184f72a91231605a81d9039202cc44c8f55110e0c9c462816f23fa4c14195819f15c2045439682e92235231609580b303b2072444c8887118a0ba43968327024e446a471c8771eaa0e3a462d2f5134a2c920ecc0b3015e168c0ce81d100e2231424884a3094e28e40ec8a4c918b02bc0598a5100e2168c0ce81d10f4e1ca43a18899015e16444bb92b10e520c9c3cd879f0ede2964488891511c6407a1d9c5ab0b5a15341d94743816a3d5443b8887064e1e7c34991f8816701fc3a1807f17de2714462896b0166072403f832b066a521c56e496b81660724095807f13e225ac24889c092d701fc05981c9025627c44b5816f17022fc43b6900d1fa6160444c8bdd1e7e26fa4e0c07f039225ac4e089c293e32d845908b4313d70ccc4e3c491138b221c4e1c89912ed25ae19c896a93833d54982888712d70cac5cd40b3815e01fc53240af826a01c42d1819d03a202bc3d38729254e02ca471c7150a7a238a057c135015d25a6889943a92cf01eca4d493982ee524249bd2f5282523ee1a88a5489b3149426c48638a4e518242fc99d253520fe1668fae905f124c36847c78b1e47a20fec1db03f91c3e1a4929c857b0b3415e4553891a4e1a273c21521f104de2408862816701c4057819d0b4607442988591026e02cc7aa88990f8e154c2a387290f4e167c1a8879f0f361aec2bb857b0ede139c23f84a71386270480f83ab0eb61132273d2b117be27244e5870f09cd154e39487a70aa51f1e0598f55113204dc03880af0e5206742d181d10f4e14c42a987c7256213ac5ef4553816a12449a58c5e816704dc03880af0e5206742d181d10f4e045c09580b302de47f40cf80b50aa51f1e25384a31751154eac48afa8763363422740b391f6)))) (q (q (ReplayFast.packedGroup 6 0xa5608294770a7e06f40b882951f99498608584ec9feb23ac7fa52598fda2d92928cad52301493e08588aca4831e8cab4523f8662462c16490aea45f150c3d7906ea247124c8914b079ff621dc34b8493160d48b629e8f5ca2470ccc0d144618246448a0d1c69708c202d40d152238b163cca447c0ad064e2882382c7070e0a223a831c2d720c5465e097872d232d154e2a985030aae499a811c5352045487629a91d4a4370f0488b520b86ca514a8e9c0b5091a0f0408b91d316c9482629a8073238947fe0ee81db043925ae30592d4817702d405d911f12d51c9e395872723fd480e10b8ccca3ff1bcc94086f09fd73fac13151f78bfe47da4dfc02b137d47ee00b801f026652c28fcc103133947de394879f254a1e6a522c58d148947be8258b7e8c6f17bc1ed86c90746089c31b51eb887a449a8f4c13b004e01d28f2c6150c7634b669688aea397186431d93d31eb13e660218f99231944660eb8089009a1f0a079c5f301e53e4e8e58d9a9f0f18641ef802b0be627c40ea868127a93d7e45a86369e9b00cc7c941f381b607ca3f3cf850066135c3f34ded8c32014c88c4d9187ae10f48ef4d8f81b6511a077c00301dd36266c48d91047a363a6e7c04307723d7c7be4b9b9736090ca534d698c324462696c80f03a932de0889506919f37b46f487411b95021e04388b39b3633c411d8daa9037176c3474087810e44523f3cf4d01ed08a61eb8084810f366c02080ab23b61824043818f186630c47c38eda810f075c02080ab011605d404391db0c121a3434786c30cca19ac3f3828d032a163ca8e8d6b0e7619746d7838d045235a46968dd31b7a373c01980db0bde185431c88af101e1f0c9fb804d1b2e082c65b42299b6e369c6d983030bde185411486391166206a3f3d1db0c120104055868f0cd619942ed9507241636bc04580870032233c6958d671b6e36e46d3803309ae0a146d58da90fce206c11482fd06460c041418dad06922e323f3c7c90fce4fdc07b8d950276082c65a48cf9ace36e42fb88cea3b7366c6da91cb847a36aa467c4d70066233a433c1170a6e0b3c31a84a500e6219c5b24f638e463d8a1f4c3e916c947261948d5ea2371cb488d51c38a8211946e0c7b91d7d20fe08c883e91d70ccc815487983963702230c80311e61ffc43e80b50d2e118227dc8eb0ff61db427d8fe090eb21e43fd8874a35b151c39682e724e113d627a8144a35745fc0428037032546a60249392a34b452429041658a9605928d1c76d0f013c863f0884f06ea0354163806b1e41059617d81648a9b14bc39085590a9a4be28cfcc6118ba0aa46265195837a048c0618f2ea3070c4c8c15193a16e04f238dd34f0e3522b638c88aca30f19848975173890e54fa8b7c07d02c545b638c9070a2c32c6c2d5515b80e652ca6d2c1bd1b49455e1068260a28704447ae4675822242f220dc675083544d63f8956e918b132c462513397ce056c3dc5103a2060592897c5470809410e39490430ca944a60f081dd057526fe2f789bea24b05f43b9835f0639448e0de8f2ea23307c49e98638a22f0ccc08b90f09ab31c843c14cb199620f7c6ac51159b3636ac11a8d8a917b01fc00246e9917a1ba2889c59d0b223b52887c36701861e842bb857b08fa14740dd510181063c8287cd22504a24d52870d433133d43560fa94bb0d5e564a841d0d50b5142067ad86711f4e08ca834c2250446079c0fb918ea0a30bcc35c432183c2077c1904dc982e247aa0adcbe70f5215140e5858b1b9237040ad947b211e040c178947928ea1fe486890512482527c28e8121210212b483e90692906022c78d5081a5ee0bc484081030982029c01085e105060fc214fc06304bd056e5f387a91b92438487c808300fa01dc2c581cb026a423c08182f1032642042bc89392106173c2f085dd072251f438e8689053e1154105942b1c2a3a346be8e831c8a394c06d87410552056a87cc08300fa01dc0e585452886041484182f1210143860e590d182064932854c2330bb60a0a84fc0c504c141ae38e82a0a0d3167c3c48edb1fd215f2736ce691cda1b147354c878b3e321a82dc12511c94156925857ca0a310f41fb9495076d35b62e48d6ca08b35ac8ac503d83ba077c130500d88861a327fcc12120b53fa6793846908353f960d8952c9fa714d45bf4f6f86ae3fe275dcdf7267e388a351cebb0e823ada16ac51f1b4509b6351924282b70b547b7826c829b056c0a685209f9f071c9ab42af80fa041c0f382ae9e9316247a44fc582060fc21c1c345037e0e0a7e0c7b5261d28460868a109f6f0d3c0df837e86e7493c1b94faf85ce470a7bbc1cb00a13d4625a91529e2f1ca43d28fd09e07455c2f34af7895a2bda762c1c11fd13afe2c581c10b7d22f645e876f188d3ac617d8fa09baf04aca664dc98f4a2f9a6e1c367220937062a291389b4b048c6d1c10305ea404a6d0c07f00a1367e297914f28b5364e1ab91049b030d6c18d4b4b86c22d2a67cc34f2209050608c82cd028133d639082cf1fc933ce75c8e0b047238e24fac9f509962262670c12f02fd317e95187a0989f1a142f34bfd8e2e17f43ae4be1a32a50bc9288dc297bb0d0c119479f8e521e7a5d7c6010775233620f83dd07451c36466870c919f1bd406d88ce9757364c6d28dd497532e3c6e682ff060a367a5cdcdd1046a) (q (ReplayFast.packedGroup 6 0x11fc41b490d936201444cd815b017651f40078017010a24340e091c706ce24540398cbd19720ca4586863512a124360ad89cb122a24cc099d0290ffe1f7c24680731f8501464cd80bb1396007400b8a5b1362014417180c502b6245441789d5001e005c0ad8085072224344958133091a01cc08b80b5097632c48e2490d859e2432171c7a905c52436007801702b602141c889d9111a474c49981c115ca32ec1cc89ba80a302ec02889ed0b16178417e85dd0ef22b0c2d1800f003e007400b89bb000a51fa028c58b0bc20bf42ee87791586133c2cd940f07220e5425d844f10f206144db890d00a223da4dbc32313da3eec4994133878226dc49584810265296e52d89b095fb04bc59e4a5b8176266c4ee8afd14b52e3e1b1873521a92bf617e85dd003a08cc4e584890a5a16b4452884f171e272c244852d0b5a22943f086af003a005c13180ad018a370c57e4b8f864e357a57ec7851229296e3dd83231cc926162c69416929714eca21490b986a0a5ca0d482f8a72510a39ec635105d13c61c883930a8212f452d42e3a74a3afa099c16f022e539a05dc133133602ec3d382f706a20e020f1c071126502ee05d891505c6272c39e849113ee0bf429885ad1132132c49985dd0bc21de40f189ba85c71cf44e584910b0602ec09984f111fe441c44c8ffb13ee14c4171891d21a6465c49f44f18e7a272c05d89f70b06102c8f3849109e2242c298910705c622644948ffb21a65462320c5250c8113c64e589f70e7a1ec41778389037e1db49dc832709e224ca446c91510eb01cc4d8473da58e27722fcc9cb0bba175c36186970d82130c76942d59b9a2e3c6df423782de546a0f1c5911585070e0f182368177070c05d82d50206072417c82fd003e1784152828302ba085c14c42d583860be417e801f0bc202ec15282830bba00742eb801728320b54360873d0246031483381030532177400e820b0bf11cf60e181c91b450b560e487b105aa1cf20e1c0bb258e04cc4e58391131a12440e1891d024643843b68725066e4bdc4c5852527fd1d963b290d2838726342488335138902ee2a592c702660bf44e584cf0726007400b80bb131a24fc0938c8719364adc8709423123a03143b6941109e201c44c240bba58e02ec1a481c2870f020c33093f283870c9c4e5800f003e007400b894b09224b2a05dc2f9258e272c007801f003a005c43a894b0922070c3d881d91de60e1c4ad894112320ce405d41c393964b1c43a894b09220be400785dd003e00742eb8017161a4b3c48c8afd0386048c4ad86c122021a5c2628de490eb0be4093911a870f070c1c344f18b06102c248859502de02d443a956b09e22232967c9c5068e0ce4349895b259b1e9c3cf52cb938a0d3c48c52c9801e007c00e801728fd13e608b84f8a58f04cc5c0cfdf133504ce0998b8102de0cac4e580b528a927d63b689f6826727d409982fd1b4a2424802c5430b42133c2c581711d7e1e94a074b81939627d4493813311ee40144948017003a003c00f859b19362464194836b05fa17742eb887902b611fc49a86c106d21a5c5c050058f5e2f9a4fad2c713ea24ca6c4c32d1b1127d696489f513ee50cc08a8fe11eaa2264773839125ee27624fac32b139627d4247900513c94b260998914a58f04cc96391b712294b1e2d0813305fa17742f089f7122a1de464d895921a623c481692c70afe2b0a963c9cb092216aa8dbc123286540164e5848908fe49cc4d84d57897a49ca4e9c71f29d5117e2a187af20a504ce4e5813305fa17742f08d57200a1db419689330ef205c4561857f0b16163c2c889d313ba27644dd8ee70906102c44c932325f221dc4ac84fd06c2117c09791b694c30b9c5304de9a61637a2802c13313ed36263b686970f01355e8148f55113213ac6ab89dd1dce27626abc9cb026627dc2a1859b2052200c479832b033a04d43b691370f02355c34b91fb1b9e27926abc71f0e5a256c196877e82674014394859f026a007c00b8d57026647ec6c4853d12b20ca449989dd13b24a960b791089aaf40144e5801d002e24cc08b832b1fc23d5444c84eb13b23b9c4ee87a5018a02d41b18d56a00b1ca409a89cb001e005c961900513ba25649528547010a409c4d8849100e6131466652c187220e542c8844ca04f1ca43d19026a00b0ca416492c3258227741919004a587150c3d28ebea583276429e9442a57f1dcc1cdc59b0b1605dc1cd52bd8e5a52c267ac32319e9465e16e9196a4c31c6493052b98a7e13a27e2c3910bc20bb497b8fc4a4c314fc9304d898b36150ca584b9b9736362295bc72d254b168409794b0a54715cc2b68520a53b2adc05a8beca5372c6c2d3528d8b1216ea904c11724114a067bc9030a4ff17b41ef8f4ca4fb16440cb52798df2551c38e504b82320b349c1904b27553ff63b6916b1ffa4eaa938c4b90de149be32e86eaa4b314341a789c2a15f04648575135866204645b294630fd9348e391832f023e348a7b1cf631091348e89b8d22a15f01cc29a82c920cb44d40a24f3986622c1c85748dd859a0464391833129a255c246dc11723160b2492c47f5880a10041d68f9487d301cc31a84a520ca236c46e8f390fea0fa28c7d4bf231d49b62be84312319373e39682e7245d371e2bc844c95cf06fc1758ae726ce06446e78dc69e771ea479d52678b1e) (ReplayFast.packedGroup 6 0x68a3b4c3831e2e27b2368c6d1215a256a368c45f1286355c4a087af0782445c5f388f8871701444be838313da3c5c1c189ed139627dc1c584dd07050e2e48a82c90bf2474c4f28d57136105ae0b5838b13b912860528d24871707041c589ed094227dc3d28367208512868028543256e272c7d984a112b224542fcc2c91e71128691189e4871727b45c0838393ba05ae0b589ed00a2272c1c1838b09421a4c4e5834712651286248893312fa12244fb890913360ccc4e244898e521e8c4e0445d8db21b5c7404423914a1f84068438b8b46130c00b801d018a272c47b85cf0bba1a1c248942b1ab90e0e4f6816b139612241c58383092227dc4dd89e50d2e1174a57438387061c2a1c5c99b13da05ac244870b139612442d1838b13ee23d44dd840b0b0616ac44c889b1ff621b425086c31ede256439283311fee1e0c3b4876b0d360d6c32e8e6922be17bc2f58422894327dc3de85f913c9122638589cb0922168c1c883930e520d4c8db9037098627944dd89150d2614c4244845d0da226c4317854707f9078e2a3840282d727b4385816b03c604ac1ea41e383c6272c47b8017003a078c06289cb0e16309464d83d5017612844ad8c25193612444e28d39068e0ccc34b893f0f622c32250c3d5002e00740f180c51396124469885a309420e1c26244a19a7212443d889c506760cbc4cf43d59266078e777870a82d724544f68391094205ac08883d482d705ac38589b11ede272c1e0870b02d616540f188751e7d078e0b5870b122e078a43ac0bb0a620e0c4ac889d0fe2226408c8b6510ea0b24264898a90eb0464164888b0e4a267a1c1c7b105de0e0a250c9ed0e1605ac2a384a1256e21d448bc531139612442c880bb158606fc3b385ad11323fec48b8b0d13d23fdc4c8491792b220dc4fb487582d612840f1c70b01761c2c0f182ef068a0dfa0f1c5a30f7a36ea0b5c017003a03144e5800f02d602140f18917016a21d46564917923e01cc65a41e3801e005c042870b0176272c24885a30256074448f807303c624263d892b483c724d44e585dd0bae1b0426289290d2e338a0b5c70b02d6242405d81e29213005c00e80c5139624cc05a8d2a82d71c2c2a3859102ee005c00e85310b46272c007801f06d607440ca927d01d202740b5890916fe04fc08a81171232248c95e490989221fcc3ef80d111ef02d4964416b8a8e0e441c9816a906f1a5c392877c8e1701444be44a1897249ca1eac58d193d0d4e39487a3235d02ee3b9859f072a133c0bb926480a320dc02880bb228227741a9807f01760f5447b84a105fa007c2f0828300a2177400e87ab12120c9c119870a921341ec02848f786a602ec1ea80511c0e128648a89f70672128205dc9e5139602ec1a983d5122a123c52a88991eaa08da05dc9dd00a20d4c05d83d5119e1eb44fb872129d62452467c82f0bc2173c38e81cd0b164c34a3e82eb119d0f5602880bb07aa0d24a84473d816a34da1eac2fd003e17841418fc486a724cc1a9805113960f5439e81bf26da403c0b885a105fa133ca0789f50afe163c2c8933113ee1c844ac89dd13760cdc9fa473d80a213c63da92591d7d0d4e02882fd099e0d4c2cd858b1266473439e4353926601440df84f106a654c2278c051017606fc3db8385069e01421eaccf900a320dc028899b139613c41ea80b507c6200c479945b1dc6245a1eac4f107aa471c49943d587aa070449943d587aa2772278c99b13964a544ac84f113ca02ec4cd8051106e0f5419482cb13963ce41ba8849112a1fc447b89dd0a823afc8e1858b158607043c58dac91ef0e441c98927126a15040ad88f7219224ac37b43d5906e01444cd80bb1396003c00f801d002e14bc1ea849112a215244db85ad1132229442789d5121224644f0c2cb06e92756195911e92a3124429785ad114a213c48a82cf12a22562484c00f003e007400b83270652441448c43d5906e01444cd89cb13aa15249d8852f092216b455e88a512120f5449a49d5922a20dc4cd82cf09e2279441b852f1336272c24785ad13672294427837786460dda278c0511de624544ea89cb133620dc4d984f1025e124455e817f13ed27564cd88371dc624ca278c4f100a126ce02889b309e126de2d08123220a0d9ca4544f189e227724d9c8371336272c4d98958936b14ec9c849b393522134816849114a926a6165895186520dd2495c06b2335245e267839313ee24542a48c86921b0cb46af490982e2048c88281bd03660c9c0568f2092030ca49524837817627b2412c005136912269ce9205221904ce262836e80a302ec4f6813313ba17842e78133139602ec4cd80510f8212244f2871d28fa0e4424789b113b218d49588ecb1db2227426b8d870206245416793148913279405d89ed0b1e209405d947d1396505c4848901280212242628ece904b163c16789dd104a26c2099c59b05fa133c2c5890d02661cf60b8940e88c70b245b24133921a01444cd80bb139604cc49489e113d2516c4788fbf260904ce486899b0176272c09989a913de24ac1e0848b1b121a5c477887d016a118a099c90d1336272c099891f126a516c34b88ef11861cf2099c99b0bba01442eb890d0d8202eca3e89cb106e04cc31a89cb003a005c06289511ac6245a4a8c635039602d469948379366516c47788f110fa3efc8f0890110f2))) (q (ReplayFast.packedGroup 6 0x3b7a49cc299290a06540098938917f22fc36742d585aa2ea462283011b39358e394879a9abf09c410082ba9abb15dc3ca847c9ab709e43804d578b7a17042a187b89a6f363c0ea82b082bf0cc49914123824606f40af442388464ac2484c7f1121203a40a04d338d8e36d2697c2f122dd34960978361244d1ae63d886b90e4e1d8a671c2f7184e1d7265ec53510ca1fc48df83e492770d7c49d4cb9996a032c6954cb188e21302656c27b0e0132a62c68948993f14f42904c598b1a43d262bc48f1bcd29768b193310a4a14ac52e4c45975236f2612ceab184a3a5a61ec1dd03be097a612c3051c712e86297852517fd2e060e293ce961f0cac1978acc95cf18247c543b187621a3256ac2f32779296e26884cd0e3927d61fb915c93e34ba462849ef8ce23ea24f4c571099a158c7b98f6707ea114a4eac1df09a2133c33886090bcd272e2dc87ba8be317c44e2c6190c7526de7c2849910dd249e1ef8926936b15d42b18198934b0a3c0cc49a18c0a3e42050c037099e134c04580a0933f267c622823d1879267e121823518ad2646614813b1825262e28292c493071644229497f8c3a4fdc34fc8190d3d08fe4bf823f19fa08f4684423f848e08fc711497f9a2638b411d8e5e92e73b9c55649658946129c5d14961899a478a293c52720fd256e0cf889892a316441b7494d893e129c5d0494b8a361e5c23a44738b3a143c239857c928f3614263401b8022006c00e808b1ec10c3e188830e92835294686493f8b164c3249dc17d24e924ce1ef83a492570d7c56a4927805627c241ec5351079050629b814087ab14d41ea48cd80ee2c3a2f9c5f31199248e3d889768c83160c32048f5803a23d248fc2ed23f109b620a826c90df17dc7a64099813221ba48cd0df00a1245e3b98ca884ff40f413f49098232498a42fc2d910bd081e89482069207061483e48ff8a624c8247ec0072a8107f616c81fc91f3167476a48f7893e554a1dad4ad076923d600d9276919f14c486045878b0e550a43ac333134921760889498904b0dc41ba8551109a40b4983476984060b0a3a1c5910b1e3df239ec5450a961f0238dc043077a11249b8925c8e17497c74943b38d8e2c321cdcdb71b6a1b146d9434b9dea147c81b416b8d7e443a02ac3670d7e030c38d910f0f0e317a028c34b0e1601440ce816b1396007400b839b07661cf406289dd0b2202ec02a908d01d214bc39d8915016a12441ea8d311a7226c425c87b68e7b1c2c028816b0e860154a3985e102d61cec2e7871d00a21d0c02a819d1396007400b80c50e7a01441d98017033a0074062816b0e860154297870b13960e4483189bb21c622743f889d9122a256405a909309ae34ba3a1c39b00a220940b543b38766003c00e80ab15fd0ece38581c929990e6e38584dd00a205ac2d1800500a206740b5873b0e160e6c3b985e10bae07342c590630e72166c8fd85410a46423407489cb0766240c4d083d5891a47521d9c19d0e760e6c3b985e10bae173c0e6858b20c61ce42cd91fb07220e542ee8fc10d1211342d988ce8697266c1a589dd00a205ac7bb870b07361dcc028816b13ee55dc48a434b933601446d0816a80a301441a5897c8707133ca07434b869627744998ec5126605f41ea816b0e76272c1c1850d03820ecc2c58ebf0736510c2de87670ee611fc3dc8fcf015a24544ac89f713ca276429b8697106e132447791dd10fa0f049a889b121d226ea1d9c3b312660e0c2868ebf0f6a266a1d9c93307060704286817d07664e2c2c58b2b032d0ece0b58933257e0dac1c1850d0e7637021c1c93303824104499434b92660e0c67c816b00a20d2c1d988fd12ca403c9cb893a8da31c8c08c888a876706fc1d946cda05e0a5c27443b3868a54c21a5c3b30e060e444da89cb09221c2c1a5891507660d140b5852f072216b444e88950fe21b344a390c90dee06fc772862f25591b360b5852f0b5a22743f8834b0e0614bc4ac82cd028203a426b8ae68767252c48a89d902d6403c773889d112a3bc44ac438380a224cc4be899b07660e0c0b589cb0b1e2b0c3b389f70e420e4497b852f092216b444c889d1ff622547fb86cd2b0e23e2366c58f072228ec38186cc876705ac368899b13b216041ad91052b0e0eca368c38313ed120e1ab9016876714bc2d48959076624521c5c2db298d0e0e05d816b0e76168c4e58391072626ec24183830a1a147c8d790370f821a4c36f86db24020ff44d8438386be26ec0be81bb015a2c820b5c38302d624ca1c1c38b0da20e0c3a18769133d0e0e1c1858b0ef60e2c1c1816b13da272c2ee801d0bae005c3a188750f5e26443608697018a02d4249885c90eb1d0c1c189ed0a8616ec23f88f513960e2c05a801702d60074062838313da0e4443a845f1aae260c62c8d5a91eb0e2c4f6838302d6272c1c8801d002e30d40748be711fe031405a88751aae48744c148758ef6272c2ee85d713221b0434b8d648e8727b47ef83828da30e2c4f6838300a23f7c4b0438b870627b402889cb07161b4443a897f0e8649044b947438f4a166c64d88fd0e5a02d424987430fb2035403991ad12c921d6368876913ed1b464f683830716272c36889e50b36326c6ab845f122a26ec90d89b08da3448c4e5438b93da0e0c02889cb001e007c00e8017071624ec368894d0ed2448c4ad41a38926) (q (ReplayFast.packedGroup 6 0x14f42a38f669f03159c7c047938ad248ca312cf270c4a1e4c3604eaf886a3e5a34ac4c50d2a131a6c3c5e1072a407c6c3494d894a253266ec1c91fe5336666e8eaf07c2336266ec3db07ba337295dc5652a69327e2668c9ea4eb3f7493a52b7894612345e352ad830a3c9c9254fb1a0c62f3a31cc6190c7113be7d88ef709dd206640c8d08a54b032c6a14c599eda31647b34a7f866e0cec53f529583a237428d2c5a123494a2e8a48f2ea50745240dd524b831a492c92e527f862a1bfc1414a13942608928dec2e72379414e8298509276549de020804908a93dfe04a8061818a01847bf527595921e72939c5110ae61e62932c51124b9498e42e8f72a4bf1424285862d253149660e6819080c301840624fb9835e0742100c20124b117c61eb84c0844f17ec01a83a3044e17c26c3c3931f710ee61eb83b88d3f0c3c6c3461d8c3a1a7ca02525d831a06142be51f383be3ca45644d1d82762cd2122c2451a3947961f091e4806300c442d927e8db31b648f94965893a259292cc34d0041495e0218acea4a31b149fd415582ae05540c851df8c0e477a51bca3713f9187e1eb84be80af187c02b81f0a45f00dc0cc4f7d8e2e3df275bc2550dd52cbe5978eb6a43b05c402a4a37946e28f2905c72905e648ba904c28d058120060b78800946328bc0028a30a40b2a6c1cc8aaca40330143408bd29ed32a0c8698a728b9b17347b451fb8cf21de26e8cf931ba147de2088f5b17ba40f2509c0371425206e2e6881a8ed31cdc3b451ed94c61a0452451eb972a1a045bb48d78676235a8f3c5130a2249423a4c72305961d2240cccc9018e350a34ec61d03e2206434e40f3806603ca0d0c7411cb905460a881a086df00241b75035a06a3db27c7c6971f1d40561658d5e97030b2c80a41c5838a15145c04e3983f238e28f1c2cb14310dbe209836ea3bb4a1c25b928b0fe94756627844c970316249c587b917013d8e08c8f628dd31e8c3744fe98ae23fa21a0c2d9068147366f7937495ab1c5c56a482d8eee20b200dc009003524ce2f78932a38b09449a35101872644026adc7751ab5296e3028a5a93431b5c4d045f3805617ca47ac01111e941a602191ea84db12cc13646a78d4e1a8435680510bcd36266c49068855f0bc415748e387ae238a0d3c597034d1ba66f786e89ff314647fc4fe58b3a3f927f4c5651fd11fbe09a87ee8da314dc36844fb867213ea87cc1df21f144d624692089ae33e542024c3b9e5230ec6b8497f8a6e44d222dc45b12fd470e1b1903ea37f45248ae51b784ee44c28d7c59d0e6e5352880c5cf0bc244026f2ca6505922c42671d0390f410c861908ce30ca637928d6c393072a3ee2400c32b100107ee09881fb0581469e92b81811e2d2096164832f10493fae6de8feaa3372c2489b8b54a3030cbc58a517ba8b245be80f90a69e430cc4790505d894a41728aec17d06b645728b1d001203d457e3568c46a2bb0c849134f039e523c0a803c72d200d450623b8050a23f190c378511b83ba077c12e510f9ef21a22886c6c91b6d441e3589052a17f42fc14d51019b7a0e549758050986f196c2a38c36960f465c54148bf89261a5c58388be8e8b1d146c150bfa17e0a62829c4ad227936260ee81db043534be3d49052820f041c6974c5b8b1212b487a41b98e6a0d9462d416b86ce05ac9aa80511b1105ae1b3816b0186147c0dc50dfa1be40da871c36704c943861b38262a1bf0d7c28f9180a1ab10c4220857c8c6f185431b400d802a00340428f18a03f1afc028901e976340e490a4b539c92395c1558e10967f2a0c1948a728c93167c867864919360d8c8fb8a22965b02d4528448b97622d4c5d88b2d1762122c59f50c18e521c5c388901f0f42099485cc1f92071424e039848d01a9420e19890aea0ff1bb42dc86eaa0fb42e406848698f82482a3fbc7f710d140468fe9011118d1cc639882bea0f72b448d39304a0c71a045fd50438ffe1f7c0684c418e521d6c6205041aa16130a81ec5770af20c6a817c4a501a9405e3648e5ca00b39941bd8e569abf14bc6af4a2385d21cb45114fcf8ace15dc2274fc580b21a527dfc2f103ce3efa627c683189d3efe03e821a9f77180c30687609f7311f40284fb3881e1afc8f690a69f5312e4ab14f8f891e29327c5c7290f413dde0568ba89e9b147c28682f30cba1d82671c2232842087a3cdc7a70e524b343cd86bb0d6a1dbc6714f399cca0df46d54b19963244926afd003162d338e80e8ce28b83162c0e085c08d73197435c47cb86aa0b741a68d5f25061f2c80c4f219fee0b247dc4f178b12252277ac1cd1f813bce61a843d11c13b6629890829dab38a46fd82351cb51ce637c87389da708d47134ebb999208d46634eab8a12142c3164ced99da32ac09d8d0695f32be472a43079cca0c1c68c4e979cb2343411d8e269c7336f412f4e079b1608d46cd4dff9cca4c947024def87260e5423a805096173aec5858dff047a37ba585cebb048652e2559ce491a0e091c7294a7d84ee3e3a538cb0b14e229f419b8ab29bcb191c2f345278b0a149a6e0c1df1b7936fe3758dbd8d62014461d4c538b2a553260ecc67183a08ec6294d9d811e515a6c4d22502f5109e24b8399084d361e564857c9b0b17248bd4d6582ee0c72399c6bb0e66429a622c161024252125d4c4a725763b7a58dc4a71636) (ReplayFast.packedGroup 6 0x521414c80bb062a33ce3de8cf29e93072c7a453ad801e007c2f2922508c14eae141829c8b574da42d553a993ba12744dd53a780a212bc9d2c6b11bdd4e762088f7908994e4e97b81050b1e13342cf81770ee63e640cc5391a71a45ea91ac11b0206164447a923513e54e3638b8fbb054549ee093927aa70f0d5480c53859e1e09d481f51efa3de3b9a9c1c03f02d5479e21e9524a1f707a48f34495892a43ea20ac47908f6105428d83cf203a44429bfc66125fd4d969aa922514414a261518217200d195e17986572511429680c827105ba42928dfd369252144461799364949b12442988a4d22213a2e11591be9d0b0704476c35f11d937d69b485a899e733cc7428e0f047a37d2742c235048638fa577caef1d2139f673e8e791d061b1c7424e7d9cfa1b2c3648e8a9cfb39f473d5377847635d426b8e26a6eb14bc2478f8f222135ee7398d7b09ae3a1a999c37d1e722e165c28d8aa41f091c7474fc984763892084c53f02113c3e80f848489db0a3427646b5961613fc047823315921ad4ab6410982123f224abc56512ad354e39285252665192e32582229aa3192c7874d3f9aa635441548d3e92cb1294740454f8a9e235a4a6c965129944a6608800517b52ede907884283db44a40f6494d929a2edc24c8bd083db08040f64eff9dfe408a9b8c07f14e5242619d890885670acc55c530b96be4c2c588490992124a4a9b7c6cb1cb90f1e03d83c6a5bb0a8c070829a878b1c8c44e92dd07893c6e78d851d07a2101a78dcf1b08fa15e49414fd59faa408a8cdcc0923362ac274cca5f1d322ac29b6c40f28d94da62c18581179d4cde514807f13f128b64fc833b14594c3e558800517a54c2e55c91371821498608881909d3347646034e3b9c763a62879c2912a0943169858a669d6302d42994b0395622f4c0028c06919f53c446742b396062992085c10b0e324314159851f1d6140d6298811721e64da2276c28b206a13b2928c71328b1493e33586c0a3ef0aac7335079968a53e45994d878b9e361a466c0c11199080e1a182ef21964064101824f20f2093411691ad203942fe0f081db217d225e29f8897020e4cda8b0c4a722c1479e38b82a2919b0f44466512d89ae3c72862c10b05ea1c64930924f2259415e25190569d833d9c615829a9c7b3b041808e3c9f2707848624e7d8d8a39f2654c4cd19513a6e1af91e68e6309d43984d37893a3e4a351c6a31d35208e41187c91a6d338e0fc824f19c523b61a5930f22490f1644e8895078912161ac88ec881712142055177890e45da8f2c6c923c9477e20991f6a20345049bb4fe98bd649425c7d489171d15ae2b58fe8951b2a3415a50c1a7ce0ad27f5c44923bd3f1e2f29100988b446c7f5497fa236430249cd08d12711d3e165897e8e4f3f1c62246b98e9e1c9a13fd1ad04fd0bde17b86b8a6cb356c6138760a44b030c0289224a4d71ddc935535da6821acc27f535b86fe0e1417787b6a29f453c869535789724d929a4c0a51a692d866d08b60a2cf12445b741938b22064c1c19166a0a31ec4828509d8ad242724b9c4eb205a25ca85cc7a30e520bcc9a4865d20361c5c90c840d0f2a42e29a8c32904fa3b7a9a7c2c928954d2e6be8e7509ae3a328bdc72922de1c448bd52a789ae36ba3cdc7290f4e4a9c1a880510f354d263d19050a68f0d94882534383f2087a7c9c583014a4a6a57ec36515f923b61b19594900f3e4c6f5440b814a02d420580d3100e1f642a888ec949f0014527413780e604da99fc6bf2ac14cc65b5933114654cee7ad825108f9497e1ae93849a3b009c68e5177816a221c3ec80a501a51fde29a87f71f792bd63968af49a6b01cc69a45998a6a01cc24c90fa8aa73b145884533878214cc2cc811f0e46154c8bb50b9a172497a810d1d3204244d249bc577203521d649b8874a6632e645c18a8f0e7f0f0424685950a6e045c05a91d3226a45dc39f8552a2fb46ec8be532580be3cc27abc2371eae3f0a971d2e314c94c8e3c087830eda1c9456651ab82e24c8c00b91aaa64705c48d592cd000e005402c928a9f87124c7e15321973a2c8c547913715bd4c7e35f94d708e94c566dc87411b654c2e503800514954c26317930895c304ec65a4a918b964dba43ac87515222b82536ca8f06762b7a43ac87514d9280e9858a02a61f09549ae530d815a3eca536d40714d94c2e53383391451439617490e4a6131c0c80353058ba617543bc52fb8926221a97cc331066629ca97ad19715d54bc682c8b0c918b0ccc46252eb956a00145ea52e3949200145025087865a421a970c11710014b5e36b8deea5ab32d46d783df1b65421e843945aa5a74164566514580e62a6a675c0cd19d528c651889fa9387162c0e089c30a1a16f266dc58b038245142de4cd999b2336a759c5c91d653ffe268925c97fb2ff48248ffe9d67174c3474933805624ca756c5090a361d6a5bec487093a2df266dceb319b60f7c75652cfa59e3422968c59129d105e60948178a2830e4c1ca9140a57b17f495e52cf9a86032472d52cd80224bc295fd2bf03214a666648d09019a396a4a5c47512960f3c94c52cb837e0642963c05f08f94af683a92bca58b029c07c921ea57f06640b881d0a54b4a94664469d8cce1a727a9c3a91ea54af6a5e8798a54b4a9472d523387ae131a472c05b11c9371e2b48dc69f2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c417488d812e49f2417c2411a4d204e586868115e50fbe29e8fe7227e0fbc64f4781a98a2cea2f2cab50d022a822eec5e50bba121c2488bd08bcb124c24f84a7178d17765f1849d1791175e89892248b9f42d458b45018e6a07740f08365025e0b12267c773297d0e560c4839087271d543dd439183be0e0e0ed934085bf02d4821951a8273070405d93830167162c0e0935280a3029424e80d6803f2324474401d8ace4d7a00bc00f03be4bba007c39502720e4400780171376266c97b94430b1e20bc48a853b13ba4ea41678edd136220f444e8501112a21943f889071475005e007813900a22614417801703a2030c09c858d00a2003c4c2882f002e07445618171288614342ce8393037635741ad8382802f36ec09c80b3105e003c02883930f824abc3dd400f801e04e441789dc801f04e4a21853b13623cfc09c94430a1a003c00f801d002e22642678959201e51fc16f85cf2b1627da2e7c4cb20c225f2267c139288614ec4d8839125ee24549cb8395816627b209cc05102720e545f3800f002e162c6c180850b9e175c2f280b30cc6279426785dd00e6204c67345dd872a014409c858b1b0626c2267c39502722f9c48a4395827201441ca84cf096a4b5a267c3950b9e17742678686872b04e405989190bca1e041ca947c8f0304e448c85cf00a24bfc4d881391232179405989bb072227b44ec89e50c6a0e6424b87811d8d17962f28138899f04e42ee85cf0d1224621cac5cf0bba1a1c09c8051001e0e5400e84b11e1a37bc12a80ab047d04e644680b3099e173c00785dd003a26ec09c86870f8250ac055957a827322344dd89d9016627b40288391001e0e5400f801d002e3f1c09c947f136222f41cc8dae915306f4a06488da74e17742e786890166133c3e080510bae173c4f292c10956198c7448813902627b2267c4cf13b9204e31a89b08f3f1d0474644cf899e276405989ed00a20e4400785dd003a173c9d380ab0d1e26ec052879f096626c41cc86411a421b9c1758ab30e82347a3cfd3a500a1133e3cf80b313da01442ee85d70b9e1edc34489e5099e204c96084ab0cc626c431a8e88899f17742e78689099d1e7e4ec85dd0b9e1e7c344888d099f027405284cf137522364ec879f13ca17742e786890b0202cc4f68051094e4ac444f88c310264b0425589b121b21a4c8d680ad22c1204e2ee85cf0d12003c00e80ab2856344a3cfc77b00a20e440078395003a204c45487ab015626ec4d880a525f91e066ee85b91d95179602884b52749178604e940c870f0b5c14140bb82e207048e740b38166277405d892100a102ce3c085a3070e003c00b80bb126a021449480b30bc217942e789f713621e8c3539555235a3ee43cf481380a20e4c95789f68f030e1c0078017017624d404280510f0212bc4d8888d1bde4b0425188128f0313ac4dd87810176250c7e38924928724a42d18387001e005c05d8935010a02cc1c8894300e60e6465d8fc703a1250e05d89b1126b01441c88c368f0324a4059899b0a620ccc4c08b8711e21e043498def235a11fc056895b0b5924a61c389149243162c7a840bb8bba173c34480ba900f0cb41918372817702ec49a847f100e133ca1594d8900f02ec26780b3001e173c00f85e5003a005c11f945722f650ac3de8e8e899f16446ef40bb965602cc1c3892105e624a426788070176266c6e8832312f9201e48c8806899f003c48c859100a216741ca84cf003e007400b9457061e561c05d908d0f7a0a2c8664929801e0e1c0598b2b05e6005c02889190b2216741c88395099e007c00e81d10c6649744949457061e0c545a580550f7a4332494c38701660744028805501661ef47194921923201441c8892912420744319805519e524a62ee85cf0d1213fc5958b9b124317742e786891232003c00f801d002e515c05d87bd12373a3c732820384863812059c051001e177400f85e5003a005c48d896d015608fc5ee945701660bbc41a82031f6e50ac4a18929253e24824a1c9e5253e39ac4a1833b137925b648d80510b3a003c1ca85dd0bc2133c00f801d002e16446ef896f0f4e25b4a2b877924ba476a4b6c96d12de1e9c1c880510b22246c7838fdf06864d6a4b6cfdf037e25b24b7d2b5123616446ef80510b3a0e542ee85e1099e25bc3bc925d12ed25be0598050923717742e7868f274e1a221c3c387123650324b6c00f003e007400b947f025627721c3c1cb12360bd41c892f700a20e542ee85cf070e16446ef844f095e1a221c3c91b0bba173c3478387126b45046f78255047d0e1e23f85cf0bba1a3c48d8051070e131c32e86b1235a08fc056824d044601ac06a87df113e16ac4ee491d86d21ef443a8dd892372cac9d3891b299a2472403c7bd100d24762ee85cf0d12003c00b801f1b3a476c48dc051165616442ce84cf0b9e061448d8def25821ac4887491b80a2167464d839125ee4eb4595854b1e92072417a84cf072a49743b381850312164404e85e508fe12bc22193af2166246c1c18d87015a4b244cd891d298225ba48ec91d298225b248ec5250b024a6a48dc1c907224bdc823891d13ba375c48d8925126a14942c0815e923b2634038891ca19b39547238e6f054e2562719ce651c6608f474750b385ea01442a58f490b3a326c2f0801f051a0a0c05d87bd219a42cca1e53af803e) (q (ReplayFast.packedGroup 6 0x35ac2c580950d66316c56481df08e632ec06f801701ca0a720c0c4b50d6227dc0608095045a06044ee868f045a12d435889f704a2077c5eb856521221aa4751c2790bcd2f5e35884b50dda085c04a80c10302277411689f704a2077c5eb8577207a0a3465d8a7d002d32ee0228049235225047518bcf014a343c24c8bb497af12d40bb89e493ef18245eb49dd83be44f42c48c5b081e143c1e78609089e35740248cba8303077c020894f030216244ee89f71ece25ea254c47b08f2142496f441f883e0f74254505d8116018c0104c1580560922609cc15182615f263dcc7918f615f22b5c6f30ad61baa705c6211c1512062408ec888d309c416d8298883711a420d505b8b120f5c09a840f095a4174824d04922fa0212824c0592649410e2cf8f2724290bee17d8924a0732614215c42b0819407637f8778a01726144e04ff99cee0f6c74040c9819232aa063c0cb018d33ae6758d469fbf1b543708d889fb712745e74fd987a225da7e6c54b1f992f4608080f920b62f424e7c59d139d3f1e21f8fda9ec31b5c3d04f51893a127c6024f49930a429a0a6c14d03a13cae40e92209d7b3de4303868e925324a492449698a6225a2743c0e7004127162f589c4818f351c0638d0e9d07395c7418e6a99f333e47334d53846605f468f4d3f9d1a39fc3658e8699f31b2c7344ca98c123e42369c6d3271e16b25f6c6ed0dde19743dd4bd78c061bb25a0c62d0bcd2ca63dd8306849317bc1ed861504912c064de86ea92333af434744d99fb21362400c171123249f23a3c2dd2371073e05981cf01750d162c881bf20760d1448c4295852a30148478a62852b2fec2c78a6322da437414a8c0b00fe2ad22a2c53d0e320a74151866109d90bb60f081db02060bd414c41cf86b627620b0cc050b163f7c0b082ed14c633e40e742ed85da2ad405980bb16522002176c1cd21d22ef46548ab50a6a01cc0e6900f2a3202cc05d8b0102320b3407480a9014e050c3e888df0e8e1c0c1758f9317364e820b0cc05039a162c7ef819d02c216f4284854105da302c9758bbd0e7e2fac207932b2a610bb6602816110f2298a0b0cc05195200145a08a6317aa07340818161015250320b0c58b039a06542bd81910a8a247c1768ac302c12d066028ca9000a2d045ea84b717792d066028ca90e7e07345eb84ad17da47645a083432a612f5e0028c05039a162c5eb91d9167242349c0803f159e021a654cfdf181531be5318073177920061a789d88f8f2b7412f4727a44a348238ac1170a330c8c40043ef86aa548217cc54b05d2049c0b1900b0e52167c266858f28ee04241f7905b0e2a019c4bb91af130232a20c9c2f90f4e1ecc79481c9020631bc91b815d024a247c0c98177211a4f1c6c38567006e1a34567831f1616085c14689248327247c0e48c6f024a0be40ae8aff006e25dca5482f903920574637812515fe00dc0908d9d0a3a14648058b0d246e152c0ce8977158600843e381930aca15fc045868d0e4e085c49294790416507c14684c7129a0c9c9958e7b1a7e09849008fb1253a1a4c6a94f29956a369467ccab519f23c8e89987c09b0f02a46c34f1b82064e3439885c69e1b42645864637806618da785cc370ec13c0e6288c65046a30fa765c0b310e93b1e20084b90f810e1e0bb8173070d3ae601f81871f3a4632750cd051c3f08ec70f4a25a66e2892676ce8b19da08ec710813b1ae93a2e655823b198d3a0e11e8e2497f32fe4741494192823a9a718d33d1c623a9a4a0d34b048e2502718d377128106863cf8e31047a398c0d08e489c6338c471087411c552fe611e8e2a85c30b845fc4e27831e54ea707c13b286e01d25c2cb851b55382e33b85e6801f003c91a4415801e10526fec00f1d1507b600781ec903b003c40e4def801e3c6a6efc00f2735171e00785c6912f003c44b4ddd801e42e2671c00f19c5374600791109b13003c95e4bfd801e2ff24a5c00f1295361e00792c48403003c1004d83801e4e8a6aec00f23e5349600791a49a43003c9454d1f801e4a0a5d8c00f176133ee0078f0299e7003c8ea4c45801e3112673c00f23b90c8600783209877003c61d4cbb801e469a64dc00f22b90bde00782f692ff003c4bf4c4f801e313a3e5c00f0f9530de0079048984f003c6924be3801e489a206c00f08191ae600786b897a3003c8814bc7801e36225cdc00f22912e1e00790f89657003c9144ac3801e3fe2522c00f231d0d060078340821f003c087497b801e25ea48bc00f122d0cfe007833e9423003c75049f7801e559a4f6c00f20bd2796007958293bb003c52249d9801e28424dec00f2979236600788d88ce7003c33941fd801e07f24ddc00f184d037e00780de8303003c0c0417b801e05ea42fc00f10bd26c600792869337003c90f48d1801e23424c6c00f203903e600780f88227003c0894985801e41d24c0c00f2071081e007820692fb003c7b04977801e3c8a4b7c00f1e51101e007840692db003c79545e7801e179a010c00f00411e7e741879f1ca5254e2e8895292b7180400e49599cba37f41218e8292873a0c72e82471a2124d611e8e2692533c2c39487c0924b152c3b04919814e02a4483491598da43b46144907801e452477248c98a0e145c3af482f801e35b434485df0cd62ec2122c2451c1633ec1238e0e848b20bc1228eb8905f) (ReplayFast.packedGroup 6 0xcc47b1837488cb0bc426e82f1270e1ebc064846501be168c971923f162111963d780c915710bc606482f1034e1ebc06f846516be231406f87af034e0bc455c84658b464b8c16794d10b46001454142f18ef60dac0e580c9211e0da41788be0834f1dec1b581a703960324081908f09ba3b2c1b48dac834f03240d341c58ba2076c2ef868f1615069e06f8aa101be1ebc0d385a32aee4b8a0d3c0df0f5e2f620d0c195007e51a2064c0c9028602cc05d803f0b1607047998465178226b407e8103235648940d040c98166040c09b814309e203242c581c11e66119406f91ab038a29945ec81a717fd071605980fd0f5202ec04e80e901be06840568529179e071452c41a1816602ec01f81c119b61b9c37284bb011e2c2c14b8291034114a604e80e9015a14a44dc8911038b12640e24529815a00fc04e80e913b2377c19385290b0a12644318399038a51ac534452994922f2c24681c489774e54690445f970e34820a1c0b3017600fc0e0858b01be050c2df41c580e60b3c83e41a780e6238a064c58b03823ccc0648b98826f05c40e09470819305c40e080c928e22e32064c0bb013a119406f852901922dac5ce8b771e76056c2c28399170604dc51940c988ca03245b541438a1a474479740c98e4202ec04e80b301d2119406f80c916ee265c2c2886307322764193887081bf117c2f480df034e07142a98a330aa614cc9c585230976117c2f480df034e43a45b580730d2202cc66d80bb007e2e745cc87210286416456f4143971a13244cb8b9901d20b3408c81430fda03f483b8ddf1705154e299938b0a4643a425d869108be17a406f81a7038a1b0c2c480bb1386029c19385951b560c8c2a98b63178a3b148578b148aa702cc074862b17822d7c84185528c570b3c39083751e823cf442288491ff61fc46ac877f027a18543b58073135626bc3828bb48b2b02cc48880bd0be5162625d8cdb01bd14ce0e080de87873aec661433d98a2319411e8c7c86770c041818e42838f17542e48e38834f071c7e040df834e12ec358905310f20cf425d840f0d52162406f90f5089e0e440118c4f26823d9c389946481bf12ec207915109760cf419d840f0d5216242cd91070d6214742878fb501be1b847f580a90312061492e939519e6207437f80e681bf162478384bb081e114c02183af08ea3ed404585090a3a0f440c4818501be475c5858baf03b613b4743433b881e162482442bd8d5625ba0d3c1a7154e117c5f785e917e612ec43c8ef514a22e0c69191d913ee2d120d3c5e908be14cc77a81a715722aec49b8a05151e0b3c4e689371dea2a3c22f8ab9140a0b3c29b85e915761c8454d892d1262165408c8331057a2ab4264833b0a0655ba19dc33102321b0c1df83c324aa01ac31591751f561fb43828ffb0ed645aa0d3c5331dea17a422f84bb016a21e43a781a717822f1451f8d2316d5069e08f84bb10f217a422f8ae5173228cc5ce87210a6e0b348aa833b034e15741df8fed11cd2b9625d8879054a117c19793191eaa21141ba88e91bc921ce4748c108e9f3bd42f4845f0e9e21cc58a958729822d8a439c4bb10f2117c4398b112b0e53045af487390e627dcabb8a2a93ef55dcac38a188e9f2e645ce8adf10e6561c5914533878214cc77a8937140a117c55c85e915761c8454782cf0e9e2736539958729a22a0a49bc4bb10f114ce25d887908be12ec2f4893714ca29a405a848d07ae14cc50c89cd26620ccc4398a2b06aa399a4e6c7b52b1124de05a848d07ae01cc66692cd27a2351a397c34d004117a6697850b09761ea44708ae50b12559422f872f0bd2273405489370b960eea4e6c9cd12a2011c761901a939b10cc27f45e98e5e12ec2c487a911c22b94697850b0a0a117c2cd8fa50bd224de0c4893703c217444cfc5e320d524de35786ef1b121bc242dc06900411cbe25d85892aca1ea44708ae51a5e142c282859b1ece17a40c281db0e5e1abc377472f8d0a3e7420689bd0f2a1bc22f4c937089d161e0c48df2895307947ad85cb1399116618a91fa882f4cc41918a8316be28ac5a2873f16650c6661f8c65048631f211cc99f18a2326411c8c4283a710d41d589ec81932ddc24c8b6a818f26346ad4031818e33340648cae8047037c39784b50d6211ec1e884790aca15e443c89dd0952105c33d85770a1e0ebc22c859b0d86077c2f98199129e161c91c918d00460c64370868f0bd218140188ccd1986332c6598cd5199e074c1ed885b10dd00c64fb80cb29ba35e46fd8e79006239c24fbcd291a8a353469d80311a910c6620f89f70b4652846a383191a9527de06585b79cb616dc73d40c7818e33aa4eed17f245e02122f9c10d01fa008220fccd113ba330a18cc41f063217ca2dbc2431bf5037e35880df0b1616dc25a8251012a077c32386531aba27dc239847523123d6c751903c93ef162c2cd85750af205dc23a935d0a1249742de45b7896a1ac406f824d018202542db49e5881e1a144f249dd848633222dbc6ed25ce1acc10f8671096a21e42db91bb0c0e563434745b782ee162c25a887903be25eca8f8199239e45fc2db8efa921733c46d582411b1509b62fe868e830303f4086801681bf12d4358809503021acc37787af0dda093412880c10f8e2b2410b826d2312143c10a80df129e3ed40c28f1681bf02543598c591216))) (q (ReplayFast.packedGroup 6 0x4cb4016c30d060a33f4016868c8843253492185dc805b0c340168306805f0294524402d8f8a00bc1869341052e0a341498cb91d420c146ba80db005a06441bd87b11c4a24f417f82a709aa10823e2ce23060b0c141869341005e0a34682868d061a4d040178297060a34240c881cd25964f1c661934105260c0c14b81910c120e44347893d0cd6163c45d8a2519da00eca12897c860b0c349a0802f052e064411d8d771e723994802802d1c921a343d8828d127a294c26a80db054e0c14210c7c504d100be346830d268232dc7b988fb1d2e0c1c37286e10dae295c0178e291c5610847174a57805e08ec72d8e6108423972529ce1f1c812806715823b1cb923ee04388fb0316060c18693410c1230743478c1b1ef123ee186819119660c3499e9341196e3dcc7188bcf032202940e692cb278e3b0c683868d20a21f8c5008aab17ea3b7447d889918023d548f08b4d06863592500c741060e1b8468847e394a6280403f8a5683e707cc3f18d1c99871ec41834cbb85fe3a8265cc23b1c4132ce1be830698933124625857c978f396c1208dfa92730a6c1848cfe88431084124430d85d60c3434645078a22145c621430d8a0e0c349968a9315b10c365e386d70a0e021c1bd830d008224e25e3cbc725661faa5e3cbc727923d0c657c66d0cde322c62ccc8924b92f1e28382a303122eaa491cc7318ee3de2283c60510361a34283818922961ec41c445078c0a1a3c335866d0ce2141c6b584cd0b1e248c0c98041178e06542b7918c978f0dec49cd1d104c5248e302868f0a0e35ac266866d0cde3d0c645925c8a0f19b4337868d0f6224e4283925d1245141e283851720dd24e6282851120dd064e5e3893903262c2c3729341061a3acc22485d90dc23b543d589a118b251cc1bd8189062e029c0548f4f04ee0084284850b193308143164c59a6823acc224844b0bb217542e98f03154a1de47ce8eb909d20614054899b0a12142c316806300ba32e25e3cb0b03261ec418686051e064d04552871d127a1bec2258eb905d6513a49ccb0b03260c347818aa5127218145e38c158d1e163c7bc4bc782222f1a49ccb0b03260c347819341154a15a42bd8eb912722f1e30286830aa60bac14c4939a68206140434193a6822c2c186868d089245643368d6d178e26847818aa51d72064c49c9045186a4dcc27487b71dee142c3d08379142524e6585830d268245643368f03154a2f1c75c868d0c0a310c177818501520dfc1a4893883274d0434684431daa11245e389a1257241140c987531be208d63648234861b0bac5859341182a2f1c7818aa518b20dfc1518eb90af61e2c621954b061a0a6a62cc2eb191a4d0211ace2f046a3982621cbc7221d08d611a8e00982b1eac7819341154a2c2c1758ad905460a6c0c781871d723de4186901c97af07dc12f430b861a0c2c7ce4bc788961a325c9c0a917252ebe04580a72a152e4e0538020923f247c4a54b87929a45a42ee4b3f80660922593c6c918292c3e22b900695cb0f4406084769423164493e938102ea1aca4fbc103289d1eb60bb8173275505862d187ad02c1279602280410321216e289850f09a6216a4eec5090a1a01a24e6c19124fa00e44bb494b8b22361c4a549c393b202ca4a5c977032d24f640d92e4926f08f469349318032002c055492d88964232473c037007e057246bce65241e3462450c33106ea21144268ffb205a4cd47fb4871a1ea22844f247db80b22772374c2c920050b963ec82e50fb51ab60ca954f032d0be608282f889bb457c2bb87a30d5a1ba423a8ead09b9218e3d292148ed7464c1ba474f8592046483244f5822e0ccc1ba908b108a21242ae8ffb0fe213d43bf46b99f262842063c5e3018d069e08f81a68d531dc482142498d920922348cb0f167d18ae7c98f0a8bd3077c6fe4597891a3ac2277c58f09dd071e2ec81c687df04c41f7459586aa429222cc6ff08b116260ee905c8aaf077c705455585e643ea2a9c1e10dfa179a299c041089202aa294ca7d178d148e0c692ac8a07150467344ef9fce13ba278c6af24e913764a58d828403077410044818e9a1ae2178c3990901050e17881a10b1641b40a18be715362814039853509ba24846e78aa714e61c9408c82c9028a1fb47fd90770aaa3fda26ec1a117ce0bc40a18a0515720b3c2c5906d153601cc06f8aa1093213749028cbd0fba4d2226ec2f10342050c5f38a0515720b3ca688a830b1641b406f893c85e306842c5906d02862f9c06f85a305e24b8cabb8bc117b2126490d8bef096a3a02178c2f10342162c8368be701be24846e78a1915f62bac90d8af289772cc40028b2688cb045c1998b93292d0bc619981a10b1641b45f380df023e0bc429184f30b7612d42328a4921e22942232c8db174a445c5d642f18342162c836814317ce037c2d182f125c6236c5d2800517810bc608f81a70342162c8368be7124248fc51f83c114a1069e0d385570aaa235a0d3c5970e4a140c94941a18342119401187af05e203240d385a309760ccc002917717dd12ee06f802301322a9c05284870975068623282f101be16e40d044bb845a037c3d785a309ba4b8c0ef81770b16166c68794692a3e010c666914529c6100432889ec834305dc2c581a12701119617884dd0b46069c23280050f5e0bc406482fd01be4b8c9c382cf14e6) (q (ReplayFast.packedGroup 6 0x2b64659802d0b220a1c0cc80e1196d0a1e56c802d0b221fac13c8cdb050e331266dc37d191932de2b08ad9196619c401685910c7a49f40cc8f8321020dec0868a4519862b64659802d24fa0df465b88fc99ab1fac18a8f9c998b0dfc184834919fd32de56c802d0b2232da661d0c7206132de56c8cdd032632ce2bd856f0aea15a4189908098bb31747464387a6362c42143c287211a06540f285db070d28867728a2111da147c8e24ad9a6662b62642c7731591317670182431cc52b6658584ff18ba0c2456c4c618566301a62ecb0b09fe023c18c82b91eb6079456485db19fe0d2492e837e988314c48264b418a1e13445a04b7d96fa2dc261fc8c7149130a62988f10983f2f3c24e854f9e8e15442a74c1b82ee164467d4c01850e48ea5fac9850f412f9e013802b19dd2ec615b93f8970305f41ad8a7d0bd20c725b4c08f1eb62b2492e4adb97362f8a555d04724551b3628586cc885718144c2859f22b242041ae842a94db18143f589a11e91295e7478e910d8e3a02529c05900ba097488e8264858b23641624a2980b225da481c1db03be2c2a473d2a10af9072e0e588e72266037c48148e78396162c0818ff3281a0bd46d1899d0af6239c56149038b163fcc481940c943b2f1c68749f1814e49f24f4c5912129275640e9211004104066c3894b020206424e0c58b21ad267e40e91cc93230d74a9749678152029c100493f82062e7a49ec1df1a0124be39685430ec5249e35880c308f524965fb8067155924567618f70922329b45ce48fb94e6019c58448cb831a49b2455ca8f173201fc5c8486391562a0a42bcc1100fe2aea429d371162120be0ef822d1e91204e0ab82a28f9b0d740bb926b1e9117b62f68323168a12445aa40cb8486383469e80cb19891f1675a8d550196337a3d2c43d24ad1d6e0ee942913d91c260f0899e8deb0c8c4bc46a9a41a147c492468b8482307a32ac49d01ae1f7c44f88c68bdb415c5b445e58f02204c19a85e487f3162c2f683f90caa1c4438b901e8cab1a2c32a8b0b09fe023c3d2872913822b2443146558f4a150c2f687290caa0a4c3b146558bda18343d283f90dea195434587111376167c2e987710d522ec42bc855724ba08fa37ac68b0bda1e9426892730dea17fc2ab833c8deb17b43d287290a861d8c14987a524e61a2c585857304a6358a36cce59199239744938e108d5b045c77f88428d171e942a187290eb6482c417463d983631941208c3e8bdb0bcc86143f983be076c2a1920b0f4a0fe47848c41038617b449f43f9a586077c0ed920b0f4a150c2c5865507f24ecc62081c30bdb0624273c2f313390fe63d2854317ce1ca44e4892f122240844d643b3938602ea182c0df14c5057616d808b11ce0574181c05900410aae2ba88e512ed03d603b8020810f0e3401989332232214a001c0f500060a4c1d9828d010e31f2001c0f5000601242668f7303b60a5c18140f581ea0854001804901ea13347b981db05220c0a07ac0f505560c12160c2c118350aae07a84cd000615d42b1828b15b60aaa1d9c003078e19344ea42ab89a603d4155827100060124288851313d20cf46ce896704a24672155c0f50516144c00184cd07660fe479284d309a20a0c2888fa1041a0aac63043c7899a314419e83bd0f890aae626899114ca28643e682ab03f60d0c63443b381ea0c161458003009213347b981db060715d426985630a0a066447a843d078e00820fdcadf059a28ca07ac003010e0f5c2668c8518c2317463e86f5077a1f1462889d50c26193463c87410bda18f44658708810f000c33f8049099a3dcc30781db09a2134c2888505067a0b0460d843d011e31cc01081fb078e197c1068557233e0ecc64040038a221414001850f07fa100c04387c518a20c140f4820b18360b0407a89d4858331941238c7c8007021c3e28c5100060a2c14b8291008a0c140ed84d10a1e14442898505042e180c2ab83ff1f420834273865f13621f1462885750ae614442b186ad058227c405d85b90f320c0c117885a86071f1462885750ae60944345887518d10b062ba85630d5a15c426981cd09862074820408780060c140c4894f010d000e18285750ae6143c28885130a0a000c14682930db2100c7928c65136a23ec628831f067a318462e820d0cc200b44c88303058228a45c08a1c8db3000c42b860d060a076c28785110a0a085c10583fd0db218b44ea8c510f8a0284130485798ca31f419e824711f6306a07ac6d90c59000e64283d7122a30a4636886f0066214c42b880f0fd230a407b80f50006036c62e828518c2264410b820b18f24fa462648fb929e0c162ba856311f6066418284b70972076c2b984d10a220104221893d042e180c10a820d0cc20cf4047855710b609443d092a913e124f618284430082076c2698505067a023ca92802091f70a440228305096e12e40ed85710ac623ec22a8189014e0cf449e8217041a198442d89f104a20dfa4f8c7c1191124f628285710ac623ec22a81db014e54942f949398f8a314247dc305088612e44f887c5983608ec63243058a1e14141ff821707f900b6182802d0ce2206c34786090bfa18143e2837f039223ec9f68cfe91f719c434786090c0a17f415192dd03be089447e822b007200823e2c34912710c360fc8adc860b0c141868df3061a0c141be890a860b) (ReplayFast.packedGroup 6 0x162c0d084ff01be24c42cd8b0b0632023c5678099007e0a8415182b709e2116492e857d0b7e05dc285850d233a42a20d0c93703422b6406f8a9316ed2b6654989370b46032406f81a1039628c454787ef173106863d480df0192168c0d08ac7a2522aea549c4ff1616023c54982b906322b645678591158e061c0c4934d03352b6601f8ac785d60a8a549c37d191a00021bec37d000124de27f82c1125b0bcc15142b7856e0c2485447b396d22e123a8c67b0dff49745c245af831a2e12160c1891709039673280e51c7e091c68140e5847624da071c21703b61974330823f1eb6038c26885db0466025c04a829d0dfe039415a857d00620b042d7854312590b0610b823f0466025401886610cba23d426340e5847e02540c881cd11ea131c01840e3853a08fc0ed89bb0cf2180c2ab86610a8a3d9c4a0821711ae03943d38f8b06c60a0c071920d14b22acc58282c9171903960f3865d0cc215140ed88d70ea21ecc072800106f606644be81732b020a0a072c2c103ce1d4411f81db137619e47ad865d042e1ef4a1a857d045e0394a2b82832b0209440c885b900611ece7b389410942162c3de44a18f6616444a684c71f6212845e74303806e022c1814a2994523a2220dc431083528a674786c51d21289e72d90171cc11a1e2e885df0d0e240a500c50b248d090e6be8d77048635ba4f8d29f179d2696173892e925b180c10a8c370ebd247e11995271eb63e9a456c0df1261228e3028f64910b460455d452980e63d5a112c22303f208940f4896f0a5122066ad85e6838b077c0e2483394662a3c56f8b9111022e7240acc331862389a3dac08f24da1b7c64287bc8eb731f463c86c51901199603b891e88b7191c3db43a1a07a3d6a1bcc24719550b4e37384c485a338a411e8e5a84f708f46ba425784922fe411e86cb1c5109269b78e5a844f38a411d8d0e83df1ed434441a3940234420b0c1f704f500060f7837f000205842bb8f5b1ee20a1410d41619866000461888ad011e068c0c7818703de0dfc01f81df0afa2b2433c8c8505222e146c5802d0892110c20e8daf1b6217cc07e8ae50492058437086851b661d6c1ed82271b2905860b0935a849330c461986c3206235b4796910d1b6507be0d18c31186622b4000808f17ba19e433d8e26834754c44568001049207bc0208d67011e0de45ee85cb0bb6199433b8db703461b0c3d88251049634ac6ca93f700a6204442a825708b61b9c6d842579b2a1b0c6d48db51b661bb42f58d69159e4c5420e843d0e3a36bc26a8f6a834722b41248001011e2f7433b81ef1b6a068c10b820b1b660e6c6ca85eb02c200041a882510f6e34ac39d8dec83470004456808f17ba19dc1bc8da9064e09240f78db50082359c0ef8ae120ce47b4531899b26ce244c1a88a5114d2068c5024249915a00045c287eb125a00b20f7ca932a6100066d58e0723b622b4016841d088611246d78db103de1b0c37086d71b6636dc2f783db0c2a0924593863b000232d4457820b101e07c46ca41ef9862476c45682eb1b5230cc304804103b6310c0f782170416365412b8a291a55095e8ed81ff1b4e0aa46d98619005a22b42218db1089236bc1ed85ef1b360dac8e58f590d9220546db883313424c5416941ef986622b48ed86091862310c0b4802d088636c41758da903fe4d842248daf1b4e0dfc20e8cb507ba095c1068d950552013c015841d06d60d0c1a7834903de2afc5358811102a43a4410885510662b1c451826b074222141684257996a36cc1118b2704ae36da456c8b30fc6284401647e39b6a36ac1238cf08a0f25dc4f885f287a71f8c0578aac83ff086c0ff80e503c20a1c046818505d60dfc0bb8041004232cc1a481f70506173437086d704f7509411142078dc21b5c1e98c4e83ff086c016828d051607fc42f821b005a0a2c14382eb03fe09cc22580410c1200440ca837b039a081a0ffc21b050e00b421b844b05d60a2c1468609032a0dec0e681bf03fe141c13d85db0cd619b43388a270f42262c78a82830f6e2524009876127de455a13dc21b1f1a07fe10d828b005a0a1c225819506f6029c020860903c21b8436b868303fe22b428b851526f2313c13c827b0fd61f1c2c4826283ff1a0c28884d309a22d0401081ff189d22b610d828b005a0a1c225819506f610dc0f08cd524ba1bfc0e38c4e890b121472b458d80923e5c4568f6700f619846b844859f92342a143c21b050e0124016844505160a1430481e1032223d492c90d7033225f41bd86b301ca081c14185cd0dae2f5a103c275040e5604341872d0e6a1eda143c21b051600b42c8819111ea435c968819906f61acc37280e51952173474a828284370a1c0c9934109fe19c4659802d0c0a45642a987b11b0a16344d24193850e064c2428185043600b430284370ce21fac3448553062a15843d889611b09086e242818d039206fc1be837b030a064c04782870dfa0ae418c8b69062a086c054894904ee291456c93d100ba099447e85ff0aad2b6610d80a9057212140c9831916d20dec18a8277148a0df4942421b8632121415c819316d208b41be82872a3e2b642ff85530c46086a56cc48506320ae40c98b6906fa53f2242c28703262e1437e802d0c0a112c6598a93032a3fc48a5428783262b640168287062a2b2422c86ff11ea1e242428cf6850f)))) (q (q (ReplayFast.packedGroup 6 0x342c3ed90048f8b0a2c071479d8f3a0df4719479d9c663edc11f8b0b066a0b5c000837b03120634741861d14e2006e02087b70e5a07b400d8de28c3b1e9c603433585ae1f140ed861d1c660df41bd8fb71d0607a43ce938516aa2ac419a8b088f3b1cec3db461d8c3a1cec46b81e50cee19e417592ab1f6e0e240e4879c8c3b18741be8ab3000207243e281db0e760b5c3db8a5f059a2c240f491c304ea3c3a30ec37b00023d6c39d82d703ca19dc33c85870f6d0b5e40993b905ae187437582531c65187632e8c0685af1f1440982d727720bac1c481c91c663d6c129824b0dd6085c52f8b09059a2acc020808f030a0634631861c902b388411e8e52902700043d587b1039206fc3ce47db848e39aa3e2c5610f8a00042d28b0a8f8b0bac2b08b0b0712169627f831916d10b5e1a4900f2a120b5c41a85a50f3b2d5474c8c0884030104047820103da0aec860851109c91b367c6866d19520dec3d387a10d9a41123a8d03f14e11c2e6a5823d1a8104ce0cc897d0af201ec099437b86f60002235c56108d51ad60be835b06391a7e2098b568cd7103c99445d9814e02a43934589a682110c585409b82ea026a0bdd35503ba16240bd426d9bfe19c42ec826c8cd337cc6ff867103be023c2ec867f0cd2093c0fb868f0c0a181c2fe85f30546083c3788e7719ae52ac702870b07be54aa334c6712a3e2b9c34745d99be637fc3f584371916112c342868303be110c2ec4665996633522ecd3890bb118760ef869f04a2216a2ecc17713d917561098307070219c457f92cd17b9154e7408e7707ba335a1b7c6830b220bac119838111ea092c08882230dc60dba278c9810f75138e38e914b1e9d014e2cf84ff0d5e240c585808f00a609341288319190a138c3a8855289c70c64585808f12061bb410f830309e2138a2a9c653137a2fd2029cb0b0d5e1dec72f8553049639846a186c31c22014c34e456b92061e2c580455392061abc2a98b010f39154e357826503ee13fc585808f120615ac2a987ab0bb215942bb85790cf61e8462f89850a16194c37684310baa2c2c04781d12ab60abc05545d98d5e13fc58585af170917562f981948b5f023c64285878b3e49943d0456b8f4649ba07ac11b01e903e607c94a28aa71ea4732450782e600821a7c03b03b6022c1cf85072b1a4f441a781bf120d141e8da81c90cc913c601b81892a3e06140c68b6911960c5489894a327a212ac3ed44e5a4ba0c545b444e380b20c0ca8f803726aa252c9f784ab236911e621e842b808647421e2d405102e1f5c334804f00ea1234252861c870b0f5c61543518bfe154a1a2cf4904650ace7198dff0cd64f22143d32d01be4ba2103d0e7292507be0f783810522161c1c241ef805a0c5c33890ef040a00041be829b0c124ba41a081ef207220d43728189068a05dc0e48871124a297447d820702563b9c15983c51409081e5588c0714be242460442058c0a0a5c10383912682511431e867122b21a3c102847906a20a3c8ef8287061e20d46c2896f1ee10a1e14b8207040a0d446f9828700020dec848435188f2081414b8207268219c4302868f0c7a51141c885910ce24564302842b123e0d442064479852e081c9a0867122b21814347820509ca138c6f986e5050e477c227442b8ce245643029081123e26043d18d84840b0a5c10393410ce21814347859122b237cc31e9445072210ac3d1874d123e08ac3888c4f040a17ca215c6710c0a1a3c2c8915901be452c3dd86fb0855081e23c8297040e1a348ac8aa51e0610dc3368e268903134478181df0ce2179a23cc479052e081c6ff4479852e081c5528f0309e211e424044f18cda19bc7134481852e081c7818aa50dc2181434784370902389c37d914a89031d5471386fb23fe179a23cc6e5007e176475984f10902062423c44f18baa18148a5420783be19c430288a30d1e110c21b844b040e29b406f81e5007e061c0c480010f76120423c8c3313d911e62ea82050a0d081e10385d50d56447c8a542078312023c6ae8814840b081410344738a222d02235d25d22290c266b38ae11b510b0623c847508e614240c285bc856f17fc6ae8553063506863d887a326421ebc3d1919b0f46068455d8b63162a24042758c02834306847b4897311e1068615b84eb03410ade292858125224b6456641a1960a44dc5a740cb824a23940b1400b89fe16bc49b8a9309fe06840058b0b05720c6406587bb02ee023c6428f990d5e20bc329861080172c2c27f808f1526032c0d089370f76321418c82b912062da47ad86b51c4e0a8485480130016266c49840cb89fe2c2c18c82b901963f743d940cb89fe2c2c04783190572240c15b82c10196116401b951f0b220c24529897703350c2658584ff2a3e00dc04783190572240c0d08a9302ee08b486a86ef04aa354c5c281891026074215bc4ff1616023c18c82b91526094412986ef056e05dc188830921aa0a8401f80aa856f023c5648b691eb613c471382a3176205e415b40cb89fe2c2c18c82b90582032c3d942c189fe0b0415040cb89fe0b0418c817716160c5427f82b915b21594151819508d6232c37782550f8a032c747446b8aca0c540bb808f0152239c2b58b510d6211ac108826495b32c2c18a84ff06320ae437f44f18542158471341a183422b6423f8b5109e12b662db84b509e3) (q (ReplayFast.packedGroup 6 0xb42c88ca91f1a4ba43db81ed0cde1214275818312ee04cc0384193800e07fc1bd816105d60b5c0df81c90036079c0ed802d0b221e9c3d592e903da3a842428175030625dc17f8a2514a633b20b0c2eb05ae006c0f381db000e00b42c881931cca0dec0ff87a70f5632a47c692e91ada1734336866f0b0e07b40c18977053a0fc43668f5302c1064e0c98e648403085c304802d060e17547b2825324e1064e17582d70036079c003860903b600b42c881ff032623d414e86b313420cdc39d87b10ea63e341008591083a1124221818512460b4c8878c2d193a323c31b8c9485a730bc1698c82866f268447a86b3083a1edc52d86830dca1b84a93827b089210dc92e8c2f1906324c169cc97167e324213dc591040305844be419385d60b5c00d8007005a16440c4818303da1ec40c941ed9f1a4ba4336866f183a24e42be419385d60b5c0c4837b0036001c01687b70d061b5c372929904161f1a038c59120760dac6768cbb14be01c44fc41338266016496340c18b3e110c21b86831fbe1bc435387951ffd006e00d9341032637fa00dc007005a1acc47a820500360df40ff829a8037001c3f58df2800f001c175820105ae063400d81ed011e447426984cd0632000c020894f0952367426280c10d2907b6003801b05d60b5c5b48a8d28620cdc645401b800e0bac16b8189003602be13d8d768037001c17582d7037e08040f6801b1c9238cc16b81bf039202740578a05156a04ec77540af85ae072403f837b1d0606fc72f82d306720d245858041015e47446f185e485a71e0454180af1455006e00d837b1c65006e175881501d2001c0f6838106fe3a0c0e482d30276006c502807f06720d2653287a714d1006e00382eb06fe06340e48e8307022c2c1008a250f4e006c5168a0885a70dfc0c68185067a2c2c11e820b04be0974045839f27fa4f4479386bf16262522100c2eb000e07b4169800106f6064c3d587b1039206fc0c482011d060e2440a837904f604ec1a4823d99a208f4663427b84f635f21c4c2d306f608047418007000206240df81c90f621eac0c982eb03da39246bb8349199204ec1bcca0300fe28121a4c20b04be097435893e0853f098c14f93ee8403001c1698193008200040c4818d030a1ec41bd82eb1eb607940478ac9223a253c10085db13163ea41bc90bd07e23c541a484e486f300040c681851eb6023c56484a912c20d26a18833786f631aa169c2eb000e0e041c48185031a06247198f5b03ca023c564911d0692176c4c586ef0f4a3d3c16983f11e2a322c27242d3811e44749374007800e0df446b42759dba029442840e386f23342003c8d7000206fc11f87db06f63d6c27f8903000e07b40f481e705a6038c19b9385207e07d43db828d0516115c8a1897d0022294c11186e70cbe260c7b38274866f07b457f800709fe235c00087db037e038c55983370f560b365318b0d059a302a19bcab310ae4c2c4298337059a28b2170cacb00fe29aa071c37b0f621e9c170903f0e1e07d414580e285a7235c00081bf0fb60dec27f800703160b4c3d887a705c21c3c0fa80e381c62c3a170cb0d14fe303a169c8d70002062c27f81e903ce1d0c2c785910ace06fc1bd800715fe07b413a82d30e3a1be417087ab0b4a1e82170c57f0b1e29742d488991ff6215c985885326223da2169c8d7000206fc3ed836b12822f3c17087ab263909d627f81e703d208fc481834d270a40fc0fa87b7051a09d46e0894122422f3c00b8059093a088c37383348507079c0f487431ee604444be400787a600540098011000e1b0c11f88d71eb608cc88e8ac900020dec2e585db14a607dc1328223103a019416987b715224e143d082830a16138c3a183f508a6177419a44e389c60ffc14e84c303161152169c4eb0cc20b4c4a88421929a0cd21e9c6c315fe07b411f88d71eb600040df85a507a60cd44c1842087a707b457f86c311ae00040df85a5120613fc0f38977047e0dec0f48f5b08fe0f4c2619041098e16740568181049a3b0c4be8add12c21d0c2d588a50fc227c44a08d6b0d86151c330883123e90f4e23f84ff03d2079c11f8f5b1206164422a897d072e03a414b81110be645341dd83d307ea0fcc117862a8b4b13fc0f481e7047e3d6c481867704aa44742b0847f0b4a164422a88f5072e03a414b8111229a0eec1e98c371f41169626184c70d7e1af43db85e7186e1c447d04561866a260c5c343359cf6396c1238d0e85df3474a1c91e8832700040c4837d03260a620f6c335180e0bbc0f682d780020e220f6c79d03da15842d241ed837e0cd460382ef0f3a3d6c16b879b06f618740f6818904020a745388f1518d62da20f6c7c5066a1e6c30e837b037e301c177879d0fb629c4117872d03ce07b23e2c7c5066a1e6c30e837b037e1e740f28add049a1f6c8908a708f8b0cd43cd861d06f60b5c0df8c0705de1e7433b824f03ca1f6c5388b0f0f8a0aea3edc37b0fb51e6e19a8c0705de0b5c3ce83810f36079446b479b8eba232410b825103be092c11781e710b62da407181830316066a16bc1bf05ae301419a8c0705de13ac3ce81df102607944a78185031a01043cd86770cf21c3c53888170702094447c8a290cc21314254481786f61d4c7364813851a06fc6028c0711ae0dec30e875310261d447364813837e093c15d8a710fb7) (ReplayFast.packedGroup 6 0x499c6d28bb2822705dc5dc811328de3fbc0958a9a82272ee40898267209e2eca133cbb9069e099c5dc8171220a06f41938353053a3fcc599857f1ff90d4e00081bd08c21cec3bd86c30f7e030c3618bb9175a131462b42679772099c1a7cda11535099e1a98bb902e20d3c1b58a1f1dbe237444c8abf21fa2d2c056826686d70dac85180ad1e3e4dd45d6436b8a5e0dac50682cb11410dae29782cf11422baa1a9ca3f0eda0cb467a434f96660a760378bbc84cf3e3c5d6400dab0e2ee414e800d06a62f12006c267069e2a6c197865d05e600346ee833b14810d3e5768a6f0ee61ca424487a322be1a4c4828bac853b2ee413384eb15d62ed451f85250681099e17688d1178a369427581131dce22647aa8ffb15d604768398a9a82272a54571854f1bae3f6a04fc35517c101be000873b00de1eec1b58bc5013e2bac8518d931e3e28fc16780ad0e422ee44d689af135614bc3618bad149a124434986990d36295405e80b7113a2254a61928f0c5e1c1437886eb176a12fc089829c813f2ee40378bc506620b2c08e837480df05dc1a7806f00aa2eb2037c0010e760d3c1af9105147e522457581190e460b3c5dc89af135624ec13384cf0922295462086af29261f3444c889d114a437c2858829112a1fc43f0955b015a0ac4a6186f701a62ed402793e900de027c0759402869f0d3c54d436b95362f041a7cda1177105761a681bd08c222a4081815c869309c416e8355270e2db448a822b0be50d0e00087c11cc907ee00081fa86830b24450433b823e14c4164942c8673046423143379b724a9c6b343259cb633241ee8e58862700dc01d84fe80e301c4150875505310c1600087730f76001a17bc2f324310bae76a8df107c20f0a170c1772a710b5e40d8605182a4b92169c4ff03ca2c2a153c1711a3d0a7e4bb8e86853b00042c88443257d0a6e0bb896c84f700045be849d22cd09ae394939084bb04ec6d581891aed08ee6bb8ea701b60a34720421b961608fc664804d1b5606246bb8ea723d20a4c72440fb824203ec0b142038002086c1018b1c84370cac1998b6104070ccc19795871629080600081cb060a29220f7c11716c907360e69341114613fa0e6c00107220a5c14981e7039a07bc11f8ca90f821d4c13d41ef8b2200040e681ef03ce0a4c30683910f821ef4974874d0ea645ec8e28f5b12fe1154229824b07760fdc11141ff844607dc4bb41cd8c1a073418341ef80021c643e0830725d2235a0e6cf6511ad07262cf92730f323de44c241938ace15ec0cb4071840a0a6a003c669123500060388007043600041be8192800f0bac00381cd05ad001e9598006837f080c747419385320a6c0c48161840a13fa0a9c75d0ec61cac4c641518e16350a099c23b1c5d03062178f5b047d01c60388343000e0dec7a24071a772000403881cd000d01c6038804103b607a40608acf073e05446b240c182ee49ac00081cd039206fc1a081e9018201c404e837d03b6029c0c9828d1ee21dd44b7815303f208940b086bd026505861a7826482674f4413286930d5605843b381ef02662ac43e78be4826704ac09988991ff623ec55d8837154d07be253849317c9064e03880a702ee49ac0008189039a06fc1a081e901820bf4020837d03b60dac14e81ff04f209dc2f380210c26054c0fc804b044a0c0c03d82650d561af43db84c5245a16340b08e51032607bc72f832510761f240f88e1d1c32386c6b984d7263907be3658e691af64c720c9c8fb23ee384a0b0cc0502562ad20a9c9bb08b505464b7814983f20972099d14702562812060c7731aca509c11681db03d209e480f8f4880e30304aab8071284e001a060c001039a0df40ed8007018204cc0f48317212240f433c8149106a30dc7c68ec3052e1ae47d08f9708aa251c2104149800e03048488149052e435a0a4c1e9000e076c099896f0f6e191c36180c10ada15cc848834105fa0584000837d053a052445d81ef03f22acc4a1815102a6091c6858d170e820e1a0a9c5eb1c823844731826b0e82209c449863882a31e7c630414982a605440a4862882c306fc0004133800e03047b840c79376354461b80c6818301c40038285256501c614682850516001c138837b03fe08fc1898071112222ec0cc92cb0b223dcc4a08bcf014a4c74685407180e21edc060878d03fe08fc12a800703fe08fc189837b051606642c885652a1e130c2b040c180e21edc00381ff047e076c11681e91e9101c614682850516001c03881ff047e07a406085450a7a08b431540c185160a3403881ff000e08fc18981e703d20c5413b87b106f6001c0cc87431282128433085472a4a2912038d359000d00b63f5888d0d65006e27f8b0b06320ae43d94007800e006c304802d05d60b5c038838101820c1c1008f6504a64d5c1b740c18c12076c21b8189191632bc7c680c116263162038c16105d60b5c00d81db000e00b41bd81ff00e21fac2218189053a268409985050a1e31440018a5b18e60bdc41c833b091504ce16b8189030a1fac1bd81bf005a16440998949053d04ce304856d0cda310c3d58b1280e301c41758007005a1b9436b8683032607fc1bd8161003604cc3598add012a082c01841338f620dec16b81bf1d42121417f8751207e0b841538cb91a0d01c60c9800703fe0dec0b082eb05ae072400d81e703b6))) (q (ReplayFast.packedGroup 6 0x235a1e1c79508190c367b3860f0dbe08fc275800103b613c43dd86790ad61dcc186438f871e08e446b438f800208e47c08389056a0e04024860f03b6037c2c8819913061a7c07e811105160a4414b85f31d8210447ca807b0cbe280489787010f761a9c64c85e6871308e427f4245848a3084625824119450916219824486ff511427f863d1f05091612284451f0631243458ca084db1b8413642398472112421e844701be0dfc0ed860f07120e3c1e1896f130200042b6857317da3c9ca9383d30f7638ca1e9c65d05e618aa1e1c6ab0c8e10f422486ec871f00040478c851aba1aac5f6438986fe183c0ed82390712023c5648d5d0eea191c0fc8dbd1d550e261bf8f970c1e076c11c844901be0e24000864709e238ca1c4c00106fe3e5c30781db0472112421e80df0de61bb435584f0870f00046f28b9886ff08e4224843d0016182c00586fb01be240c585808f159235741828dbd0c861bb211cc449086a10f4021844713160dfc28784d3099a0e0411c81df011e002c010923100f64dea1c0c4cd00063d9a1bfc435088e15f41bec00105690dee7d1800c86f31bec1ec42eb85d60dae200800c869f0bb414e42e380021f0418388d725d237ca14ec5d103b61c220a9c2f302a5020e041800c836b43a4006412b82fa120a089d373001901be2078055a48600360068b3302560a74089806f05c62ee40da8a3f02e2409c02a8bc1175a0b3c24889b3228d01be0378a9a836b01bc54d8dc3053901be0da806f1779056e0938fae80df01bc0ad834f135a04ac1958bb9053a28fc4e382671dc62eb423f84dd17810d3e0378bb902560a740ec8da11781056e0378bb9001a258c095829d1b423774598406f853a0fe406f85a3001a12ec095829d1e762eb419580df22ee2e92006c06f001a044e0da8bbc80df00040da811300de2efc3b9815b07f23a140bb858b14c62eec54b834f175a1fbc5d189490a223a721a7c12b00de06d40898bbf02b6298c7428a9707f22eec16780b5069e4224421434f80de06d40958113177e3a1454b832f1e1901be089812b01be42b45d3806f244624840e08bad153a45dc197874715d901be00080df022642b45d381cb14822f0c3f7811301922a72006c12b00de2f04006812a836b0dac1a78171053a1ca40da8b3306be24ec49582790376143456a891686d70d3c000829d0d860de40e0836b0f822c621bcc29d11da0dae59981b5853a0d3c0da8bb9017602cc0e0803f135a05aa1a9d0b7028106d61b5812b036a0ca41a9436f8dd2451a1b5c12b069e06d4194836b260e22944278da506ea0b2451f436b8b0228521a7ca9b033a0a74095834f036a047c197836b1772056c1fc8a3d11d20b2c51b884529b63d5497d8a1f26324c345d6436b853a0dac394812b036a0cbc4e38bad06de3a74599436fa52e28521b5c12b036a0cbc1a9d015178106d60da8aea85f33fcc86887f905f10d3e09581b5069e2ee44128aea869f04ac14e81b507f20d3c1a98b3115d205bc164837086a704ac0da8ee32ae62afa1a7c12b036a0bf41a782cf06a60dd47b18aea86a704ac0da832f15d50d3e14e83f917810a760898bc4836b044c0da8bc484cf0cac4b441b5836a099c54d829d1b91099e13381b507f204d40ce909906f506d6133812b1772338454d8117094e3b7c44c8f5510ee3f840da4267947e056c1338001024e338439a86c3135a2a6c05a8bad267e269c3e0873d0ae61dc43b782e9235e179c081938c85f301dc4bb426784ce28fc670834f153604ac5dc86c300fe234c17c8ee711323d5443b83e3036b2ccc3b981b4869f00046118d39024e1cd42cf8bb90d86234c4d687c10e7a34c41748efd2026321c26284c708ce2f4447289cd139e2eba133cce11772129c13388a51dce295451f8a9b17720be64d68bb505f22f02133c12b19c2200c54d83e3166605dc45b41b5aada269c349838f175904761918dd4822704745dc834f025606d4a398bb50a4a099c5e089ad022628fc1a08352823b000409581cb147e0dac5e09577023a2a6a1b5c001025606d40e58a3f135a047454d923f06a70d24575411d869e06d40bb91cf135a04720dac001069e1dec1b5836f0b36162c6ab83790f7216fc282850d06a605c405d8f2f036a0df42608cb11fca552c98286631ef600043bd87b914522ef21bec08b02e2110c0cd8e3286f704ac5e08b33147e3b8c54d437996660dbc1bd837915d50dee000876d039628fc790812a86f300040e58a3f02560c8c970919715350dbe095836f06462cca1b7c00106d61dec3de834f1ba90dae1b5812b0286099c5e0436b80020d3c3bd812b06d63694a0e82f506d22f821b5c4eb176a2ccc095814317721604997834f28122a6c8a791c715d50d3e1a7836f0e8e0daa1b7c12b06f22ee41b7853106822baa1bcc1c115360dbc095923f15d50dbe1b58a3f000204ac0e5811286930d2416e94c712ce1f2a1b5c353166604ac0de834f0eda28fc79092f486a72ccc09588c515350d3e000812b1782099c0e081cb069e0d4c191908686a704ac53c9577143d0d3e000812b1782099c0e581c106d60d4cac3834e86d704acabb8a3e86a7000409589fd1532072c133434f825655dc46e8a6e853b070454d412b80022daa08ec35b1385044e5dc81131dce22647fd8f5504ce3bbc08e8bc1209e2baa089c2670226) (q (ReplayFast.packedGroup 6 0x72c531453389722cbc00644178f120baa184c4171cc1075666483091cb9022e04586e503aa003466486e512860f7c72c80190a65075672f89430bd61b0c1eb8e110c3218ec457880f03aa3322299c4ff01ff3dcc42e822281171a5495292990086022c10f853303b6183c37686b91eda3dcc29d84051ae214741e6817301fe039c59586fd1b791ae600c869485270a4c87946a78dca0baa350c3451b751a767c582ea8d333214175458d8e9a1e3c1a245698dc227ba2b3ce5b0d8e398219bc98506890c261ef8e5883ef396c72e83db1cb1061e0c889e5011e01940ca8591015501964f285690aea15bc2bd817502ee44748688065042a07dc0c3819120d2463400c83091b6e36c46998a6283ef07dc0c3c1870fc507de0ba817700ca08544f2890312ee07dc025911d061236546d78d67196a36dc9f8802b10221f9459a80f71b4e0a3419b45419c2239849f888110fca2cd407b8e41051a3a9a1b4c3f906d101960ba89e502ee43442b7890312ee07dc2bc8173223a27540b8857b0aea15a4111829100ca064220bc6c51cb9019611182f305260a4434c911d1206463420e856700ca150428590330b1a105c7b386d88b1b479c20245679b56277420b91e70fe915067bf8251238a159c2a084171b9915062a08fa90b1901c6038823e8d37396449a8e748d330b64a77469588023364006468b8c8e179a078d21d1d3603c2342c02103ce521203dc07b001919f63a98e648cc700dc0c84639899e44941af817113d223d44958d528c6f0bcc32e82248c5b0bac732461d85e62dca302c1110225123e801914687930f24006436386c60ba409387690a961cd478d42078a820032034cb7b0019014e2478f8f1132451a011c02300d2014c58540018002081a2f6c0010f69179600089108bbb000441941cb8002072a1c9c0010725176e00088aa882f000420b45d580023c8a2e8c0011d8d16c60008bec8b57000449445a580022ca20a6c00102991636000891c8ad700046e24567800221d22b0c001146115160008fb88a7b00048f544f1800221a2276c0011aad138e00089ca89c3000439e44dd80022d9a263c001212d130600087ee897f0004a4944bb8002265a25ac001133112a60008994894300044c741d180020742245c00115bd12260008b78890b00045b7448380022a1a23ac00116e9119e0008ad288c700045b8445b80022a2222bc00115ad114e0008b8a888b00043e0443980022e0a219c001172910be0008b90885b00045c6442180022e62206c00116ed0fde0008a2e8787000451943898002282a1b4c00114690d1600087ba861b00043dc42eb80021ef2160c00117390af60008a8a856b000453b428780022a3a122c00113f508e6000836883ff00045c441c780022e5a0d8c0011645025e0008b1e80d301a425a80531e6901a601186b122ae037c0298023073e08fa029c4b500a61b842fe80df0d1e46242848a3880a74b9c034809700d2037c25a80531fc64f2400686712682068c7b68cd91d160f7c74b40698dae014c7f184b501be3fac01182eb279219bc336858b0581014e0d880690dae12d401b80df00a647448554069836201a425a85d1115a0c0c3a28052836306c497385b1012e0e4425a80df0b36182401d82870d1e24e48c48fd91ef106c60d88609012d06c625a80df0d1e46242849138812f008c9a04069896a238406f92ff00a7037c43c9170803300642b485750ade15ec04b844900a606c49a04053812e1a0c303843b00d2014c32e8f9702a630dc1e986d70e3226347b383cb1f36082c31640538002025c2248053003215ec2b785750ad2037c59481b182ee420204bc00100a6006406f808d0f2613fc25c860f00920eec27587bb11ad02360008019011a10f402980df02ee06148ed911d17d901c60c291da80a7014c034c90308920e42029c01900d21a0c3508fa900e2025c27f8043087a16dc00080df00a617b40b98f2a812f000403486a10d0600642bd85790cfa01c404b8c471f521dec06f86c300923d9c0b9817112ee012c0fb89130362105c0e88e5f1ba61a746cb41b1824a225a038c177003101a603486850c1e182c00540698032071c0348307089238ca034c6af000200640e3807108922c2c046843d00861e8c4c2857b0af215a406f86ed1f521e8410b820d0c8e3d9c2f392510e26523c656907109da0084284850d00d211d40d884172529071e04b86af068901c64c2801901be08fc9a08fdf0dae012403881ff26820004024856f0aea15a44bb807b00ee239495f84e11ecd01c621d80190ad20a441098209050a0a4c8008c4f1d560f648198f668033000406f8239061a181c3418445048a1b5c1c88019056a0af427887bb0f1601c40e3437f9d16332215ecf9707120f4a038c7730f161e1c6718adc8033037c18686070d06091411c839106fe4d0400c8305062a01c200cc0010dc21b5c35993ed003249fc03884f10f7607e43c58adc80e30bcc0384245861a0af412282b580020e0415a8f82848b0c3415e823904890af618682bd0cd10e3e00086f5132d0af618684450c0e10ec11c838f1ece4f94000865f03b61a0c06f8bfd0de20f0c59482551e260af406f86832a4e2be45f78c0709223a021ecceab1f350e3e11c81111d850e2614b8198861b00041c4838f0972037c11c843907020ad4216857d061a) (ReplayFast.packedGroup 6 0xc4c00d8177012603fc0a6cb9b06b62e045f189d9062a039a07fc1d11709024e00d8b0b09fe023c042c9030125013e5c2837d161613fc18c8b69045a013c0138085029a06a407f802301be2b3c92580430eea50fc38e85ff20fe093c10f41a9829a013c1be8b0b09fe023c18c8b69045a0614481835d0e66411c15b828904490536042804f083e009c1be8b0b09fe0c642c58b69045a06140c481cb1206002c62e8fd7054209e418a82431f32528426b80ff0e66179c3088659001a01cc52c40ff861a06fa042c4ff031224b4027837d161613fc18c8b69045a240c4c6871113764d0a027c37d161613fc18c8b69045a240c0278085131a1c444dd82f3282902160c4892c809f2c2c27f951f06fa023c18c8b69045a06140c48903010a0a8c150827909ca09dc0278503043210d42db800d12b20f6ca504085961613fca8f80df06260c641be8b690312072c48180ff1de63c246c2800d010a3cdc77b8a132b0e52844ac828907b6411c2db92790b6a239207fd51f01be0df40478b69045a06140e5830d190a0d74399904714fa0adc14488fd004103de25f8345123503d6175891a81df00647e740db83c60032049c07d01e902461258ce2811b167c049408b8be625f2044ce7107be39e2043d2e9060d01d6048841a809f110421884e5032901362fd8f9e8053023c34c4027804e022c01483bd099a3fac22480430d1a0714026804f0cbe1c6a027c6cd004d013630387430a2a0f344bb8ebc8057100c006402980521a5401385fd0056009c0458c6718ca36ac0c28c428057009c3708e648053009c366808b201a009e045808d005201041be8c65004e083402781d5001a01346d5802b129e06345b48185097212dc12585ec809b022c014837d18ca009c106804f03aa003472c8e5f1cba17ac664808d073e096420e84b71cc20c244df8e650ba2185442c873b1ebd00ae7118d43011233240268dab03ae013c045802906fa3194013820d031202bc077808b19920134711804f1cb200ac014837d18ca009c10681d51cba086c03a8087029a036c1428e4081df332472c802b071a39743e987d50f86215411d8932809f3324014808d011611e421e8dab1a863db47b99263031201341eb83f31eba0a34177402781de476c077808b005201040468189031a06149368027009e10f407f404f9cba384472f8cc91f0e3962013ccc91c22013c057802700520234481808b20d20854301823306f219cc2a040ef811600a4020808d1206023c3d2894f083a16442188065045a05dc187926d190a1dd418a86d9042a180c4dd8d5d0c8e17b4186943f07e206246ea402980520c6415c8b0b01ee074c6bb81a90c46022c04687a51cb2107c72f83fb001a01cc077800b18ba3a9c27790630fcd03be0e9825104220a62014c31905722c2c07b81d31aee06a420f8df70052022c04687a51e9e07c4404880b0fd2216410482511c822cd403980ee84a3188c04583510cf613946d542099aee396472f800b18ba3a9c8318f8483a7074c04540ef9bee00a46bb81f110121fa41088e5f1bee17d40148e49029a03bc70741f19cbe4df46fb41a99cbe2c2c04580f7049e398404687a51bee17d420f802903aa25644068fe881ef022c0468b0b0f4a06a400681d5083e384407b81d3831236aa07bc00d00e635dc6fb80291616397ca2e88051012203c3f480f7166a3a9c72085ff0dfa155ca028e608353107c708804f1cbe37dc2fa80290116023458587a51cb2023c1eb81a9015600fc6bb81d310de0e9462e945d1c1e20144058e49101e207c3eb828900ea3904075801b05fa09bc2e281f083a7397c6fb85f5005254a20d4c08b011a2c2c04782b9063212e421884b703523992046c08b254a36ac0c48e5f011a107c58582551aee37dc730824d004e17d47088f9f280902360458e5b1b5606140c6818904ba0f5c481800306fa074c66480af004e388c0468215041a39241198e11009e0f1417791e91cc20a343ea8f271cc621544d889b706f23e6472c408d811636ac0c692a5073e0df40e98e5f1992062412e8003030a0f5c481869504ae0eac7cc808d1e4e0944104862706f2179a128ce5d1c2234b44e2408d8d2a397c72d8dab01164a941cf837d03a6332472e85eb011a095c0c4825d2b1a39848f28e1100c608249f78233037a298a0e9c25d01164a941cf825504a206141268e5f0ace1644001890300ca08b40e982150cbe2d4ca638b0c83a71a541ec81d284bb003412e92a50116396c1928cc9094610ac039801914c6072c602425d894a396a119ccc9015e04ec72441a98d321bfa0a6c25d1c9102561be908081271dcc0bb8fc68117399463286e901164a6421f85330dea206404a93410c1222cc60e81cd072232a4175834303da35b42e689810e523e2c04981a90a8a060c270806108de053464387ac812b19c404a82550466094436246f588fe533a045c819253208fc73287e30b721bd41758251253239943f185b9103208fc12a8095190a3e2c126808b08891ba640c92990dd208fc37c87e31cca095404a85b905c60bac64282511f151bd611f86f510311be640c86e9047e1bd6732824d01174a64373808a8dd31ba434642ef9aee39041778e488dd34a64366c6e51cc914ce21d86e30dca14ca2f6ce650bda1b162d582ea80cb023c0cd8b6900c91ae625c800c8c33))))) (q (q (q (ReplayFast.packedGroup 6 0x279a09bc05507f202cc074813720b22c3416681cf839e0d6c87742cd88662fec2958b7f0fda3fec60790d316b504de09b8054823b081c75f410782e206f47f9405580aa10ca04bc3c908ed01561668c05156a0d645ad811d00aa0c145864055823a0b3455a8c0506b22d6c19589c717d6041c35f89a7012e15dc531896908fe128c02a411d956a0d645ad82cd180a1114605807f02390d661668c05156a041c1ac844518163eb403f898916190d660838773059a301455a83ff161a0d643498347134e2faa1ffc1070e520b346028ab5065e271c74e8bea812f0b3408380970c910b3655a843307fe041c1fc84010396298c16694df16b5100655a843307fe2c34197810707f2072c53182cd08022f5484483ff161a2ad4219832f020e210c05680b51f662faa200c10707f2302c2d1800515690ffe219810707f2302c0e58a63020e0ffc84c8b5a87ff0b3ca6f8ab487fb077c6a942a183b60a82155c56f05550cee197833a81f305cc07c42578cfe095a1fdc88505810fd60088a5287e70bd435440c18862030211ec23d004d0fb62c8869e87c3133c3e643dd8bd21ad2125c56304950bde32e82f68137029c04d43d99802481a012c02517cd0f5e0be8d80879b0f5c26243bb87ae0eea1dbc3d7076d0036202800c87970ff400643c587fe00321d6c4ab00190eae259800c87530fd400643a5875200321cfc3ad00190e4e1f6800c871f197c006438d8cb60032040c08100190e06326800c86f31914006436387560032190c651001901e603c800c852b14ec006425b879a0032117c3cb001907762a3800c838f0b74944409183ba0242083cab5020e072c5318433045e303c0e3830d18163c246378464838f041c0e58a63038e14ac1178c0f04b601ac63784b70cc2461c500851d077e069c5868fa303ea0b9c904924484b7278c08381cb14c6071c2958433181e0ccc08b825b17d602d442187fd0fe205141648b0d06920d8a12dc22f020e072c0e38433181e298c29582950666045c789958d015a1a4c42188eb10061fb4479814523460b1c1648b5b161a096c190429593c60ccc0e58a63022e14ac00688db161a0a545f584ad06f202b457b8f310cd61a4c35b83d111d61fb409f80e9131a217a1bcc1cb001a298c08b88430d5a1ffc07487df019e02744e083638a322d6a14ac333016a12345db422f820e072c53185a3045e01cc006806b08662ad46078bd50666001460586611fc645dc5f5422f981e10cc08381cb14c608bc1648b0d059e071c55a89e318160a543e58b5a852b150c5ea85850a5613540b790290eda13e43fd87fd17d618fc4328295001a0e6424c852726120faa14ac5430e5a2b549bf422f981e10cc08381cb14c613d455a41c788662ad45fd81070396298c08b85a3045e13aca1f9465061a0e5c38188e106f211fc81487fd10ca0a54784800d00e614d40e383e509fa53aa14ac363181508be11781070396298c27594650e064644605422f820e05dc27585390b460c3460688e1000a19d45ed4107820e0bac602843318162ad4607931100fe080c8c28b0d1bb20a541aa940916b5041e55a84eb17f630142c08525020e2c3496c8c0e820f30142198ee7113618fc44c8f550a4a160417582dd217e1d1c0838a6320522d6a083ca230e22433c081854b173e049c1a68c191376041c10b8021045e05321bccb5d23222d621b1c00517b6442c59c4351829e25f2144c28919c90d0e2bb857901320c72192c6c308890c8613890192142432c81e824d049e11f218ac50f29190c26330800c84d712f400641ff896e003204bc4450612128479482eb180a152c17a810303fe09ac04b41ff89d607fc250929706c62c32184c445062a3014175830905ea152c176810304d50c560ad82ea86132c347948b5b060b24044eb42498492397a177cbf91cb9089e1138e5a8007085c001800d0aea15cc6368c7307b631ea15bccb51b620334678424b8ae20e04226406586fa0192044c401001a092c15b808919990ade1ed83e11995092e20082b70019086e72c821b1a19038601c824b00ba3dc40708a4485a339dc1ef8cd6856f39e466783dd1ce5038e07180268543180c34542999daa37c41ed81f71da637e20e3cb5d181a2adc75281c685133b3c1ef8ec884df3b5c67483df1d990976191802684b3396468682471ce909461688e7a848712c400642418a6a3f5426d423b816a2b4443f87e1212508ce01187a90f5e2fc210fc5a30ac2050c862421b848237e210cca63091e3012108c007265a235a0b0c29702c1082622193c883e3133c1c741d783ae10ba0f1c5490019075e1918b5483ab263461b888083a737a466041a9a84a25da0b1cb0b0cda19bc2e985cb09022a942be414d96164d04336866f0ba6172c240846a81ff1cb418640f78b722e12049c3df07ba256437385b68017024c027831909fe0df407f8103003605dc2348b85031a053400581a9060a03dc7cc850b0a3e4bdc0b192790512411a0d4c04f01fe040c00d814d012618720a6c90301ea246c22284e105ea09aa07fc01b120613fc585804f01fe05340b88093045a0d6c0d4831504e209e40e980f5001618dc19080f703f21ce20e9c35b1442063407841a9961613fc0478903009e03fc0a689930be60a6415093010726246a0a6c171011e02a40a64093809e2c2c27f808f1206) (q (ReplayFast.packedGroup 6 0x2a0c08b80e9204a1fb43f987d11eaa21dc3ef88df10ce081c1ac8b45092646c47e183bf09fa01aca61862f00190356072813f07ca1dec06a80ad05bb2a0c05a8b45075a0b7209fc5a300a204d40e881b10a6201cc79f889d0fe205a40c880e9027a04fc1678117150105a679f88a50fc202748ad40d58b46014409a80e503a2035403984a31e7e22940b487e1213503562d18051026a03940e883e5080a05a404e8b1b01aa01520b4c8991eaa01442c8819702d2257c54140d587ca101445287e100320352202c0510a622c5c8a38055092241e2072c3e506ca2bf428083b3015a2d5421480e5003203543ef889f1dce3cfc3028b4e81ab01441f287850d7210145a2849101aa01ac1c7836a81cb0f94280836507662d5457e80ad00a201542788445094e1a4c12a8b5f163638dc04e867f01c910a659d805107ca14041b283b316aa14c4211cafd083702b469b440587924aba201c58b0f5201a21f2c3e5036101a6135806887cb0f945aa8b6300a22d7cabb88dd25a62a0a1f2c5a3003e01442988acd16be2d8c4bc9185150605c487e80b7017a02b469b8b3b0b220d342f98b93033104462c7811103310e7e0ff806886b30f24121931e867f164410381ff089e0cfc1cf8020867f0d8c39a859f0262096c951852109a20cfa04bc40f012d057601e83b680a328ac02881cb16a9048606f805480a328ac028812100d6020c79f84a3114a1f840ae82ed00d6035c04e8b3b06a301f403b859106a20402082c10506b1057679f88a50fc2128c444412182420e940ae8863024206c42d182db0d422f846dd878b098d0e9616d91f8824301ac2d181b1003e2b2c6d083a514d612742309267037a02b456285e1084501462d18a2b0362007c0288acd0362048415a94d3037a2d346d08a7a82431354081829d02ba218ca6940519456014409043a594d60e9456041218a96168c6d2893f0241014651585a300a206c21e7c055071a0dc21d2c591020d0bde0b881d0856b14fc74f42b18a96439214ac3c908f6071e3588054826f0f7c0154121856a007c535405189d6040c176854b16aa007c5668b4f0e5a2e7c773806b114a1f84090813700a22cea09bc591033201f415541218206152c5cf82f50e5a4e341a682ed006e027403581c7019e035c38880b508fe129c5a280551b7a267a00fc137003e3694541832f16aa271c09b801f05ea152c17684eb02060df41528b4f168a1494773910925b6226444e816916c63d5443281d90e524c6402a938d247a02b425386bf062a0484906852100d6020c1df83cf07ca26041cc91131675048628e812129021a1200fc13716aa007c9338b5f10562a0a00fc295023e0cbc5aa8b5f1742007a14ac13702062d545418ba1037a11849b380ad1a6e2cea0b2c08302c904de5158b55026e1b0c08c82c9107a106c5b182f716be015c5a7858f02220a547a783a50805015e3918119059220f4298859309923b9c2028899113a20a444588952abe1d2438386170c7622bc407881f00ae363c15842f796aa20f40ee82f688372d542988340880b14948f7440396aa0464164883d052a20fc44e88c71675100617b805487ff2e3c02a437187560f241e543598b1e0662182cb5504330cbc1648375108a3d5442180ad108e21b497d83710ab61544857923f04310b765a28b630d7e0f2423d421988522d145b18b3b048645e20d9cb9b0042096c90b416b80d6009a09bc5310592046402a84a7104a30a476f85cf11420dbc074889b114a0c9c194886d0fc22d8c0f88a8302e248745a28841167616444f488f50332347c04e9312825707741e4800c80ab05ac02a8433026e30140d981bd14c614c40958b0d05922284607412b843201540b8812b13d20d344f18c26825704dc6028055036606f4531853102d610cc6078bd502560d04586412b826e301402a81b3037a298c2988f51273e2274432858302d6303c175843302562d6c1968d9f26c6302c38f84fd05ba13ac5fd859903ba0c243b1412b843204dc6028055036606f453185310256428c76180ad013a4a6a166c0c321f9086610c81b3031204dc0b582eb03b624f210cc11101fa04340d980e900aa06f45318137180a14c402a817108662fec773889d0fe22dfc6138b0c836701540b881b326ce49f407e89e30bb106ce02a817128e204dc0b582eb086630149b481b30432298c29885a9113a1fc416680e9021a03f45bf8b0d025e3cbc4f18dde859b0864531813702d60bac0d9805502e2301421981950aca0b3479781b70a3a04bc1938477161a11fc1b742cd8186015210cc13702d60bac0d9919500a906ce09b8c050986379c24e81b282d701541b3816a836712445e4416b80aa05ac39a812f233905ae0b58b5b00aa44140d98b0c83d70bcc22241b3826e298c2198c0506520b2408c883d0a6208641ba849d109221343f8902d16fe3b9c2d480e90afe2fec5ea8295074a13a20b5c13700aa05c42d084cf224a1dcc0b5921d0e6649ac11585ab16323a6c12a878d088a06ec1fe812d0be6075431c81eb0a461a3427f416b91da015209bc6190866015409b8171038202cc05d8ebf0b8203a404e850d040e11fc0d98073015a03443ee87f11fa64bc209bc055038202cc05d80e9007e04dc82c81cf161a0b340b5830c859b10cc02a81e103be277c4b8814105aa1fb41b38ffb28b6) (ReplayFast.packedGroup 6 0x1a205cc04708ba14742898171036e062c04d805103be27641d9851f0a1a077c2d084ff008a34948808def1e961b7c20b409b80a2077c4ec804708ba04b428e91050186026c05c8d4f0dae1b9423d40b9807208a41d591008137011c02881df07662764974921d05d637ca034ce651c8e0bfc737405180a21174086804701720e0c5cd4051831227640f08068808f0144023845d0a2605c42d0809b031200fc4ec818f02f6177c2f190ef20aa097c34386af0ef1026e0288047047e1a340289341047e1824023845d0a2605c42d0809b03163e2204dd341017608fc22e851f03260a5c7a683071ec21692028c45d025a06040ef89d9008e014404d41ab851200aa04dc2110d1a235a028c171036e062c0ef89d90766011c22e812d0a3a144c28691050b42014401c8229013613fc2b4868d1d7a1b94138409b8072441422e812d04520ecc4ec851f0a1a082c109821705060a5c132876104e21b7c17140518062187c26186e50dce13fc141802a808f1174096812f01ba144c2d0804703c220040d585f307da49fc04d404788ba147c28e85130a1a011c23189d9100206ac73280511a9e391c737803905fe3494048c22b003d01462328050808f117428f851d0a2614340b885a108ee06dc0c481c1072a08140238d2507da026c33c801905d61e248718d8d09fe183c048420582e211dc0db81c10312164422e851f0a3a144c28685a108f20fb404d925322ca19e437286a7088a0f343c490e3040a330c3b0820f005511e60b88477036e0e5422e812d0be5070e0ed8953038511de22e81ab1002077c034445d81fa0434772845d167911be34e8444871b0e341d5812a8637086418d446b894a0f12232c4651c75118e0f081df21de007c612846308cb0c0417f8e3488c707840ef90ef003e38ec612445d872a4892144c61f0512126495b422f845e0e04015443fa42600aa219cc7318fa1b1c640442b8b720a3a214c35d003d101eac3801e8047008c02a4405807208a21f4cb9b1df2101c03d81b287cb0c2417d43afa2f6007a1c7c60f07750dee827801e867f436c00f4233840e162c0648403028616ec554800504650c5e06f84850286100c5e641b98646176c0de81b905b90c1601b898704510b760fd838685ab128c14442b78fc60b7416a82b685bb242c3f192e911650b563728dba851f28a4375805484e3143428e83ca84c312642518462848f13b4175422185e60d1210cc773068906c6379805482d70e3c02a41698b16081c2de413f84e2007a06ac26d206101d673e86ed00a901a616a8051862e007a027c38d00a9007e02780d5003e01a49208b3b00d2006406a801f0cba0b9c396805103ba1ae41e5916506d6147412d80811d521cba028c0d5003e01a46e7805116aa3cfc45287e1094606c45b18785015a01d422e83af168a27ac583407580a22d540b480190b221154060845080d3035400f82e70e5a014402a806916aa3b7c45287e1027e01d40b582eb237a1d7c184915b048e19f20b5c05100aa01a45aa813f02d602b433f804f1676007c09a821915fa05a40e887e282d72c6c5d4824702d508663bd80ad15fa0b7203ac13f00a201540348b551dbe22943f080d503ba01d48ad82470c5904fe0278b3b00a201540348b551dbe227c46188a50fc2129c29880d5003e0b9c36986cf0c5e1a4c09f82eb16c646f45f4869703ba2d14039902f081e545a09fc06900aa01445aa8edf113e230c25386cf0d2614c4369862f01aa007c173813500ea3c148cb91c32ada0744147900880eb035400f82e711a901a60d88055003e013c06a805100d225e459d834d00ea2d148919059150501d62a1805520b612b49d9830907920dec89e800d1e6226841818c5a803f007c566404f803e2b34028804f16aa09d406a919700a204d402781d103ea0b9c20e806b00e62984184837b0f021a3403a8220809f07d406a82e7083a01446e787810d1a13ac027806b00e60c241bd89a504420a5c7b98cbf0b720daa027c41d01aa373c3c0868d00aa013c94f951f19a1013e06a8dcf00aa1074346878103ea0b9c0274075852e32fa027c34d093e03542a183f90b16166c396841d038a4a7c0278c7d1cf608f41818037042e09841558f0500ea3c9c2be87110ef101a606a83f916c5007e0d8813f01aa014400f82c90b16050c1fc87af0192008c0348a8523a62d1a09fc13f150603540d8801f07f2015402881c116c644ec2fc908304862d1209fc13f003e06c209fc05500a208640d840d580a206c419f80d5003e168c09f830500a904fe02881b101aa007c19f813f09820f9406f80230806165c59b40d581aa2b3219fc0d5159a01440d8813f059e007c3918a83019201541f482070b160b3c05d81c1016602742de80e908fe05043f987f10fbe2124069888f06e904fe06a81b107ca25d4565801f027e04e4540413f83620354565813f0362014406a8acb0592007c1f280231686474c201413f80aa007c2d1830500a1035606a8b5e81cb4c9c02a40d58362014416780d501ca0f9459d8a83000a130445e8583119e03a480484c681ab03940d8805101aa2d5406f805516be2a0c09f886703fd04fe1f28979027e02a405388d902fd04fe1f280d516aa039406f805503622a0c4bc859100a204fc0cc88f50af205cc433833e827f06c402883e501aa2d5407280df00aa))) (q (ReplayFast.packedGroup 6 0x2349ae802d2102471447a81d10f1602e203bc7290b9a35b41c8860903da4ba42e3916f02e20b8400f81d126c1012e0438df2802310ec014839101be1ae437286e30cd20c1c7448a1105a200ec1a8822903a2004402c835f0d6500a62218903087a029c0148093015e03cc00d821706fa03d488e8b69051e134c0508c6d010a31e41058b930bde0994025807703a20d9c1a2873b072903d61be8029088603cc00d80af012602a4053843108820cf4719925d01ea0f9c20b878b0416097a07ac4af0d721b7ca128229020e082c84f40f3815e01ac01480a9014e110c481844108fe03d40798daa81eb176407e936681e7007c191837d120602741438c3123b605bc88e819b040a0be421c82df078502be04980290886240c220800b015e03cc618806523b503ce00f825d0312176c0e882f50a96483407d8125172502be221802906fa024c00f825d0152029c4818431088205c408383c301e60624057819b1592134c6098073036502be013823d1c6602bc039813b0d7207ac40a40f39206117c8ed40938052110c48180df03fe12b40e5805501260fec05981c101fa1762049c1cb03fe02a40538443120608a402c809303823482049c029039602a40ff822907ea017c22180a7095a037c02a80930b36110421e80f50472006c10b808511ca03fc39b828f0b7e18cc79640938396240c09c83fb0452024c00d83f5042e1e5c3c7828e8127072c2cd82290036085c04288e50b6a0e6c88e91da810b0cf488e875a805302a42218903086211040bb80290126085c042859b01be07fc25681cb0452082c10980f701e62644399822d03d227b2079c055039e072c2cd80f501e503de02c84410a22074c312942506220992079c22907de03cc17b40f58b6616d46dd40f3867a1d6c129820f18d1021604981770886240c2188441010a262c07b822d03a603cc35c80f505d6322c64490d481eb05dc2cf873306ba4c0425f89ed050a3eea079c177010a074c07980011d3a0f32079c177010a03d426880f3068a3222079c177010a074c07b84310882262c0148093042e02a40538443120606fc3a3825301e625147b88dbd050a4e320e9c511075506fe07b822d02ee02140148093042e110c481837d21aa082c32b847281ef05dc0428443067a03d61be90d4810b00a405480a708861dcc07a83e71c661ae436f9425010a08a207ac7730ada15cc0148093042e05dc05480a70886240c2208459062203d435c83ad05d60a3c7378255049e18941af82c5041d03d622180a7015200a4049877308b2240c07a83110ee611643ba82171206082c10982bb01e609940f48dbc81eb0c0c02c80f9045103ce17583cd051e11c4737835f041d024e221800a805305dc221843d004e00a420f82b90632528486a877301e6024c07b81be8127246c04980f481e71ae40ff80f4805305dc05480a70886240c21880290b420d7c1ad804715b64d942eb81f309a613940fc4029805206240f984310886074c2e485cb0c1a03cc14785b903a20fcc271821906ba161a079c37d03f2062405480a70886240c218843d04aa093c42d83b309ca088436080df0d721b7c0e8826f026a35fc73b8e9301e6391a110c4ad08da0744a4e800e83f3110c21e823d05de264434d83eb07be07fc1f341d386fa06240f981770886240c2188441087a08840e986ab03f21aec11182f3061a385c7448e8f1cee3e1c66b422186fa05dc22189030862110441683e1051e27b42dc84e3044235420f9c1770886240c21884410c06083410a837d061e0a2c41683e1018e0c347198d7f1c2e322472a8cd7230607cc723428b920618840e9c9ed0cee0cf4793402982ee110c48184310882065414b81d30c0608541be828b061e00a4256844522c618840a3867712d91116481882d07c2031c1868dba861f1b74323882d13d9074e2208177032a110c4818431087a11141be828b00521ae48ed8c3103a60c3c8238637068900a60bb844306fa476c6188dbb00524352222c43d25aa07fa1fdc01f04ba0a1c21c8529078506ce91281b2874f08fc74b841d060e1b9422281cd0e764cf471885f70e1a0e9a12cc0e304b2235c1ef86e712850fae35c83df1c661b9c17743e785d638ca1d9c59f0ee649721d5c51721a90e566b48c4c80a3081c0ee8050870740c46c6836a826704cc68a4379943a4ba4113435f86b605f488d8d1e86971d643ab928c866f17f413686891eca053217fcff91d11086e50e821b07b6346a17bc8e504510a6e4e0801e85131bc402a426b86f201520dbc6f1036d0936021803d26820934018422b8c0e180403a420f8bca4be41fd41318c0e13341de820e81ff04c4290873501fd065e1a5801e8223498417b8110820b163c08281d1032d083e2669339136908162bc817313a907863968735068906de577805480d316840344193875601520c7c35f003d062e49d801e83030f9c27983ea82f730dc19b410d986e261418640dd8536007a04dc26b00a901a62cd81d080a301542228aee808f117428e804700a2077c1d98069003e026c08680dd127640f4a3682ea81bb05c404d81b7031601440ef845d025a04bc06e85130b4249fc7a585f2821b01a400f805103be117428f851d0a261434086822b1a49043602881df0136276401c8d4e8137030c0234069808e030c04d805103be276405c84ff0516) (q (ReplayFast.packedGroup 6 0x4400c817b000e085c2a94197889610dc07f831c82f7031c0e181ed0182002c00c80c10b420484008824b021a11f40bd8fa5032d03ee07d81d483db004430185ff0bfa180496e82a3003a114401f83dc8387031c008862102ea240c0e1895b03f1070e063817d0386180c00341c382ea070a0bdc34502f6088a0a3c0c7064209ac0f6804b187a07e40a383ee83db0c841358175120607e40e1c903079a051e04683d6818f031c25281c3027600440f682550cee025c0a3800b0c06155c145c08d08dd07b609d80110016180c18483e1010e295a0efc01101c600c406682551a261b1c68a41c383be070c11f85fd085610f449c8c1d09b9077e25281df067a240c585860306fa0e0406e808d09b9077e2fe8471087a07e41d5843708961124252801101260374240816313160df418582170a1e0f12063c01118ee31cc0638ed504a2076c301842b087a1372063c0110276031c19a413b8bfa1312063c1df0a2e004472785b72406180c10b820d1b6207b41458189018e35e424783870276478c16e451780223a02281c1af008d140610383ca89f30c2412d802a802b1b0c00a40298d8600a21f3c6c3249d0ece36183e6803f0ecc00f40518d8601421c1c6c307050de6361837886bf0d7c00f44f58d86189202ad24100a913ce361923289e31b0c2f8423384660152201c40300a90e361c6805483871b0c0e144c38d86130a123c6c3048d0386070801e86870d0c00f431b8d86382210cc219003d0bf618d801e80cb0bf4032432186420152150c2a100a903be077805486e30dc402a4317862e01520eac1d5003d0d261a4801e843f087c02a41478d86051a04ac2fd0129075e17e81d689df3cd402a44ed92ba0152274c6c3114d138e00f863700a9073e0e7801e81e303c400f44e19d0a007a26ecc1b003d136e8c1801e8423084402a44d18c3a0152267c747003d0b4e17e82d28033006402a4007800e015204fc09f003d0c2e185801e87a70f4c02a40c7818e007a263ce9b003d000600f800100a9068602a82fd034109b6136805480370bf400d4225844a007a262c6c31ec913065c0801e897f0bf45b443d787ae007a25ecdbf00a912e6476801e896f249c02a44b3922a007a258c991003d0f861f0801e8287050c02a446988d2007a257d00b003d03260648054895b0bf434844ab8d8632a2250c6c31f19123e36185d48903359400f447d8b62015223dc2fd2239079617e81e488f3133c00f4415882a007a23bd1b7003d11ce3618f9088e31b0c4a9446fa08e007a007c00f003d11b69c9801e88cb165400f43dd87ba007a231ce9d003d117e9b6805488bb29f400f44599bba015222acdd1003d1116935801e8887497c00f444185fa4cea21ec6c31ad90e2e1c5801e88770bf499144319d6e0152215c6c30b99105e361853c87f733cc02a43f5803e311402a43ef803e30ec02a43eb9936007a1f2d0df003d0f7e36184f0879b36f402a43bb9e9a01521d8d381003d0eb636184ec87571b0c81843a98d860ec21d3c6c325d10e6e8138054872b1b0c940438f9b9e01521bfd125003d0d767b7801e86b7291400f43579b26007a1aacb19003d07660ec805486a3007c7ee8054869f01544bd801e84ff09fc00f433793e6007a18fc01f1162015218ec9ed003d0c66a5d80548623423400f430f96920152186c0552af2007a17cc4dd003d0bbea36805485d7268c00f42e3a10a007a170c055215a007a16fc6c326890b4617e922a85771b0c79642b9897e007a08dc11b003d0aaea39801e8517531c00f42799fa2007a0fec1fd003d09de783805484df426400f4259a2a6015211cd0b1003d08c6851801e845b424400f4223a06e007a110c2fd0fd508167d6801e83ff0bf47ad41f992de007a0f9c777003d07b6116801e83d70c4400f41e98462007a0e9c773003d07363418054837f1ebc02a41b38f5201520cdc6e700a90666372805483071b7c02a417d8db601520bbc6d700a905d636a805482731abc02a41258d4a0152086c65d00a9041e0be801e81ff191c02a40fb8c86015207bc6c30d8103d6377805481e7194c02a40df8c9e0152060c6e100a902e618e801e815f0c7c00f409382ee007a046c279003d021e361830c810b1b0c175407786aa007a030c277003d012e1ad801e808b0d5c00f402d85fa08e200ac015021a2392004c059045200240624029818a018400a810c804b040c1a74011805216440088025005a49f40cc804b008a006422a82590182053c0e8835b008d01160258029002213fc2c8802d0332011401288d705d60f34207921d08aa04141c7404b8052004427f8591005a066414b927d004a235c35c82e305d61ca41f281d106ce011a016c0290022009446b84ff047e16441c885790af605d40bb909d24ee447400c820508de0b8c0e682eb05e60f343c78f9707521d82012c029002213fc11f859101be07fc25680bb03960154012857902ea05dc84e9277223a0fec30783bb042e10ac93040258052004493e85b911ad004600880550b2200a41c8804b004a16e40ff84ad0176072c8e7938107f605d401689cd26ba32a4a12402580520044025843b0b220e4417186a70e5201dc2a5808503da4ba4a068183004a00ec155402580520dfc01283a6810b1ca40088029039a0cdc17d40778d4e1ca42cf80110b2200a403b85890c7a) (ReplayFast.packedGroup 6 0x6bc0548003003245941af401d802231cc001801900c602242c8809d178e03bc2288227007602542604013800604840088db103a2006497b8025026a004c8b28063083a022472d8c7318ee39c47408e67029e052c0ab815925a235e405487e71cfe1634065829f1726003c13983230342176a009c003024200640318011064e004c00a820f1b6207440ec85db0112396c0ab836d1c9d00560098011000600648b2859100c616840b89105008e27a4968809d011231cc63a8c711cf239c46bc806b273a00cc06b87d90fbe227c00a83fd054e076c76a40158bde048420e805904520e8c42c88b50b8618ec52a861714be1b445844013802605c4023812f13d22cf4001801900224b448b2812100c60224740805903c24c0c1818273053d004e2c880030242006403180111b6207441d28127002602246398c771d02053c0ab815903c24b448d082bf019610dc3148b9305020fea009c003024200446d881d10006048400880630362078403a8019011209440ab927a8007018c0088013000601d400a84a50b6e0944020808f04aa3a0423d825306be399c00e820f08ca021a00ec015094a004400980030b6e0944047806300ea11ec12a8db1031235e485d8d47049e384c9f5881110aa024c2c88c7718e610745558c85051a3abc69f8f851ce100560088063000601d4009801d008610d400a808f04aa11ec129835f005200d401c85b71b6207f41078c73003d00e60088063000601d400a801304a600a401a808f08f60074021825506be025c24986cb08722a9c4ac832f03fa2bea01ac063002233e2014c0150022018c00180750026023c23d801d0086024c12a809704a6093c21a8447120631fc73d8c7d1c2a39ac26d857d0926391427a82ad058a2bea00ac013014e004c0088063000601d400e8447067a095c747803512062c2c1be80391c5a0d8c04984b11d5e3c9c1d982bb010e13d410381cf0c26189c179864b08aa00540148e151ca20a345c981511c8a03647ac82a910222084134403986c6024c75786bd03f100d6008800304a2124c03182571c5a004c00e843504920c8c18084391cd60f24995401d8022018c0018075049200746e3803504a22c2c12b84931d1e00e4284851b0792012419184388093018c05c80af0f220a341428761010d00d6001801100c602248cc801d00ea240c009808f04aa11ec129835f006a117401040358022018c044805f00f2140401c81d11d123a3c3658de68007004c0318011087a112421b808900060884024805f15ca00d41e580390a16014413c83e6806b0044031801308920224024805d00b2000c1d384a5217637ec7388d471c2600d402693ea8093004c00880630892022401b8003011e11c401084d3009212941148c770cca03e2024c0030ce2004c1108449087a018c0088049079600e4285805104f2095404b80f68093004c2248063002209c426980030442024c338844b087a14541e4866508de039c07b8189048e06da001c0130022018c2248089006e112c238843d000637fc14c8aa51e063b546f882350072096c1e483e70f123b6c2838f9c8073018c0088501079607741924003802600440318449011200dc21b844b08e21284255837d000606a49ce401380c6004401c837900264d040d184ab0d9204cc5134013802200e41bc84a50b22004c03183a7098a19c4303838307523f3c96881ff01c2087201cc5910722004419a898309fe114411f84a5082601240ef807b0115004e031801100ca0de40099341034612ac3648d15042603346694013802216440328379094a018c26286710c0e0e0c1d491651f9e4b4413881550072255c0ff80710026017c1f5850103a101c62c8839101150196008833509fe08fc10981de80c701940318215001501960318065042a09b2032c06500c610f409d8071010a08546ff407180ca17f42c8806300220d2c043831b073d01962fe859100c601c40328757064a085406a843d02760c6c0b19341030a06d2032c0710bfa11cc93980710b3e1644032857b072901962c885fd011a01c47e5921506360e7c032408d83a6024c23c81c880e317f40318175018207341368213004e07c406384ae80c7018c07a808d0b2200440328965073d01960088e651d02129c0eb406380c603d403285fd02760eac23991570299018e07a80a100ca04ec238807100c502862cd859f010901c600885050a1e0f1c49c8c73014211aa031c06501ea17f4274813b08e211cc33f8591011a18bc008839507da05cc0b8806300de44f425283d117260de2031c0c500b2018c12f825d064e0a1c21c8493110e157a032c08d0022019411f81ff1305019607a8591011a0044053807108f610cc005821700c901c604680f50b220044585833d04a2085c0388493094a09741848439010e01bc3c4894881eb023400881210b22031c0608019021a371c2268345082207fc1698217041a0974013823d02d6205403981b91fe60f0a063c011018e03d446b812503ca38ca063c011003209b410b855302d5023608380c7011a03040be800b0022164400c844d08220484150828b08f902362c88121000e02341be814707620cdc0e84147839a180c0ed8093032d0236003860300320044719844d01ea155c04682530741041e08380c70022051c0bd81db133a3e4c175838504da00720bdc147018e)))) (q (q (ReplayFast.packedGroup 6 0x14bc01e93690b522294427808d06ee0b1c04b84ad007a0c8c12e8103024e1cc404a83f0812f27dc00d409580120a3410b86a303c2082c161408d80062ae429793690b5222943f0807900ce2a8424e80031542029406b806b0206002415c850b0a3e3ba2045c44500c901e60018079007a2a8413e88c680f3000c55c852f007a01e49b485a9113222947fd884f01162aec8b58559000600f429793690b52229442787e1113621b40818aa1155a1274052837501ae1094165806b073229cc0f18b9e811709bc4f08a7280f3024c00484cd25ee3fbc08283970052027424e88c7113621b477084090a9a007c42b407580064b6c60f4071801210ba01ec009007a10ba037c00905f100562a58193002900f601e828680cf024c0328327088901960018009003a0d140038041279202ac0488e32807b00f40328063118e22647aa91fd0916521c1604065807a000c0498009058207641a882b9085212c42ed82fd006a547c1ec403d80c24a44031849d0a9e00f4245406380061032030c0030b06103201ec1f50715008e0048a5f0012008c02888a50fc200f40e88a05006a027459680d280a3000c61f403d801207440118db1032600d46dd80490336066496a8b850c1e3642011c003093a2922004c58b039600f412c800914ca072c06485a30012281400282008013000c2d180610012008c0028bdb02861032011c58b007a096401181430841008e004858b007a0964608400980a2018405a803d039603240118403036612340398ce500123582030c00301922a8406482870192050c55d800300a2121c01e80c9080606cc03988e119ca05741788aac80a3000c01e80c90046168c028806108b62a7c0a182331552126403981b311c23394551815d2a2501862c5803d04b2008c5f7800300a2008c2d18005062e121403981431d4a0b845ed40518006162c01e82590396032401185a313fe293c521403d80a203240118aa7007a01440a1802300c20fe45f9406180a2168c030800500462fba030c00300a2008c5e54051800603240288aa100a2072c0648a0500c603940018061007a050c06485a3158d018e02880c914e6026c039803d00a20b2408c87f7072e0e64a1f80c915590186028803d0286026c0e580c907f2281c039838f14ea0b2408c87f7073213ac557405181360f0401e81430396168c05a80510146001411d887f10060f8c98c806107f20e3c50d40618396299c1868a1680a3000c01e81430136072c0308bdb00c601440728a0e80c7000c01e814300c22f6c04d91d30e7e0b240728af080c3000c01e81430136072c1fc81bf0a86292c8e9902105922bd201ec0030136072c0648023007a120c24283f7078214d48e9873f226a0b1c23a862f07f206fc244892f034e119a01ec0230872032404d803d15a20a1a01ec0030136072c06485a310fe200c3f0803d00c601841b4856080c301cc11b806080c721ec432809b0782072c0648064807b21ec432809b0782072c064803d00c60196122853500e616647de90eb0579018e001887f0ef6072c0648063043e0e2483d84ce80c71f84401807323c201861ea926901d2027414d403d90fe200c0e580c9007a15741e1951b050d00f643e88ef0e4a0a943bd80c9041e1dfa00ac003024e0f242ce804f002a04ac39682e91e0a00f464f8f7c80bb037c07d405180060f042cb832f023e43c4523404d8006010c1db83b90c163f5a024c003060900ee0018211060d00e60028286806b000c3f188b3265a242a019c19901820222014c00317b201fc550402585220a14259401d800616941a28210803309b4005401583ba0f3a009c00317a5004600184ff268219c434780f30456086a007c003044e287499683348007004c2c88003024200640318011011201ac0078015085e297c00e8be5091a09c4012844f25a215e44ab80e903a2140c0dd92cf064e075c3b5823105922c22012c0030032018c00880130242005400789db003a2f942468271085e02240359165013a02a401280ad00b20c0c06787df109603f414f827300c2472458440258152000c00c80630022004c0908015001e276c00e8be5091a09c4044806b22ca00945c980fd0242276c4bb842f14be16440ca8113053e07445fb81bb0a560c9c139874f16110096009800302420054007801d17ca1234008801900c601ec044401d8022000c00c8063011216442078277089e02a400e82ff045205dc7e2401d8022000c00e40158022000c00984a3002a00760e3806e802b004c2518491001e0044001801900c60224528801900c600441389165087227242c8808100f6022c2f9829f1726044c030827317be0c8c9a78afa801f0044001801900c6022400992f7004a005400e815900660dc4007849100ce2a9a007c0110006006403180890066004c09092f7004a005400e815906e200a42178ab117ca02d4a60800e8067000c00c80130022018c04492f7004a00740a792d1030a164409081f7094612340eb834f17c900a600880630112048402c805f00f2128c24682ff08be2f9200ed2f7004a00440318089020236cc6d783db00f100560de801d08c1004e001801900c600440098089002a4bdc0de8461004a007602c8100802b004c0018121002a0074008801900c602240358e5b1b62035c3ef889f00520c8c0eb9147078500a6008801d1a1e) (q (ReplayFast.packedGroup 6 0x29943a4945b008a2862017c027005a00c444c8ffb002e00bc00e8033002a0a741e180f301fe2994a2d81f9098100be00e81e70031009e001801d002a00242c792670222556ca20936b0772449c1c9801700661dec00483450046005425b80271d01007600b80330ef6002400e802f2ab6450c1a28713120612f2018c0030012005c52e8df5004500be001801700661dec0048345005a29740119369003a00540b884ed051e009c34985a711323fec0178031007a06ac28e81bb04aa38ca01ec0031ee6002a018c0150066005c3bd8009068a0a3c349802f062600c409793170efa1d9c3b684c0806305c40dd84311c6500be19383610876012a00ec02d0006005c019877b00120d14011801502e21684018801d005e04c430382d70d1e450c3388f73077a4d02017c2d506d50076001801700661dec00483450062005401e801d00a21684017800700820824055866d083249746dd40518a1e305c6528137194d007600b80330ef600241de801c807b000c0b885a1099a163c7bc8918806301ac01e802f802e00cc3bd80090039009e001849d0922290a00bc003004e0e440178017021a005401880bd09a20a0c044402f802e009c0018023002a003c24e84a30922020c52183c9096d005e01380510076005c0cc8312802f014400b8193004e005401d819909fe084c0178fcd257608a402f805905dd00be028847f00d6040c01740518006008c00b81930a5a11fc0138033002a22a427593690786169c12e889b14b229241ae886d073202942128a190ab2057a00bc003021a002430f81dd00ba147400b802b09d60bcc02840178006005402e80090c3e020409681290a3e0774013810d05e60eec3b18199030608fc0b084ff002e064410581ad04c9017600180090c3e11fc00a805d00ce01ac01740678006009c27582f300a20054004861f00ba07140ee810d045e00ac27c851b17d21d840cc823f131a13440f3828d052e0a7c0f4825d0785014600183b4805f000c0118051114a1f8401780d680bb06f40b24027804e01ac00a8da5007b000c04e80230caa2922013c00305e613ac01e81dd021a009c3b0851b001a0ed40154027800600f401382f3021a3c6427580151b4a077438b951d045e0dac0158be90332002c0f3828d0156023c06e8323078500f60018023002a369427583c300922964524825d0c8200f438183ba807b008c29680151a6e02b40258b3c806700cc1e1803d002900ce00a8033007b11840568023007a01e49338c030a4a34da01ecdc3002900ce0018023002a29a41cd813914922994297803308360f92019c0030046292400a839b14ca14bc0b88033083643f2019c0030046292446388a5109e29944d48a188047002452f8015020606f49268003004500b60818003002a048c011c1bd032200dc8e88460802b008c01680091562000c02e8103007a0024019816f17a62c0c60484eb226e132c27d876d17ee2c24430888318a61cb41588be500d600541cc84990a4e0604381862f05f500ce001800916060174604803d06f62c24086918b10d61c942758bf70666152c5e989db023602948bb8be500ea200c47987831fee1a4c2ac8067133e13bc14481e71f7e01f4126803280cf16140334075800600245e9917717ca02942758bf70b0a276c77681a50ab602b40e3841500cf11fc033405d800600240ec8b02805b000c0118103007a00b402e81d9038a01fc5ec80290a5e40240879369179e16a4452884f00ea23a411c8af280ff076408188c7014a2c844528655016a213c0358ddb0236074c236807f17de10a415788cd06b501fe0ec800900fe48ec15c4075800624041878af280bb008c03a802d007a040c04b88c71132026c2a582ed09d60bd4050837b160a2c547fa89eb033e1a4c57d80ad014a1954035920d24260e3428f8b250c824e3402e87030c550286463889d10ca226443b8f55093a160c0b7832b25223f848b993c1162a2fcc60184f70562005403584948137002401e802d0406025c46388990b0601d4081809b10ae214c948902b033e0b8c23480930d2602b4306827e8137002435040978006025c27589b90052043a04bc003007a00b403c833300ea2f3ca048097000600241a2802915e601de03b8dd8812f000c1bd8af280f3000c5ed4075800600b403c809700ea2f6a04bc00309d62f6c9888bd880f300b401e849d118e153c44c8f5523fa01e42758857055501e619788c711323d540d280ad1dda156c8fe88a5109e12742a789c710e6231c44d886d093a160c2a582ed17e6300c0e380a5082a019e2128399032500b6016807900ce076404688c7113229cc1078abb1ff6434c04b80a51a15025e08682f505da027432a806b044902360018aa0805b000c016809d011a01ac04ac65515410236001802d007a019c0ec807909d64da417a82ed020647c4906818d15422ab45398abb093a14940af876715860434976402d8006019c0ec8079005a046c17a84eb05da152c08192bb021a02341f9921315422ab4381864109b20e5c015408d8106000c004803b0946003c0cc81830c3e08fc189809113a901e603381d9007a040c19f80790006040c19f82b109d64da419183730a5a020a03cc32d1575019e0018079011a4bdc2c7853f2ab6019c09382db056a042492d4067807a12b42368066811b000c03c83271572) (ReplayFast.packedGroup 6 0x442068015001e00043818011026a0024463889d112a005c08884531de22d2c22b40178006000400a801700d601cc0c983c90032547426f816b001900660b5836a802f027400788c7114a1f8424e80d1015a00740078019002d007600a800f013a231c45287e1093a034405681350092005a00dc00312d5003e008807080030044004842f0002000c004801104c2005409a8019009200d401d800f03a2060c0cc861f062608fc114805b017e017c59e844100950066001801500e6002400882610a6201842d488a50fc232d43c28cd7199a02b430f8015026a01a400481d10306066418a80e3047a107c04784bf00820d7a000c0030022000424e840c80030044000848b07fe0072003c011002a0a1c11b84388003000c00e801f243a0d9c09c80011b62003c00380990b5d001e001800f1daa438402080188003007c00e8367008e48741cd80010046001c0cc801a8047000c00a8531002201842d4889d112a226c436950708421034216843920963bc4052912c8003000c00e8367008e48741cd81710b3e0054298801100c216a444e87f10012074c1a884b9096200040c58343098e066c0cc84e50a16146c4b084ff1ee600ac4a0806b0dee114a00fc003003a167c00a8531002201842d488991eaa04d400481d11b62064c00f91fd03a60d442588001033202642888035170a389ca8f8186803f0044143401d803a0054298801100c216a444c8ffb026a002416085dd091605c4869804b008e111403281dd0aaa0f4a00ec011004605c487e801f016e02f40ee801d0841008e00882c1002a14c403085a911323d5409a800903a20a1c8f0831f0d41007e008817121fa02dc05e801d003e108200ec0110976002439d8345069a007200fc04f200d005e0c982948023004400a81350012005c0e882ab064636aa00bc0030012005409a8011022213ac2c784cd02e251c400b834501e204e41b382d104ba098c01b8019816e02aa00bc37d005e00c2008c0170006004400f8015003214c49b485a911323d5401190291575008e0018015003214c49b48806802f101c00b40118006009c008802317b1009e00c8017002a14c469b8275015a01ac12e82308047465c00bc003003e005400c853126d216a444e886511323fec00b801112aa2c445798b050046005413a806b04ba012c271402380062bcc24e8b15002a04d400481d1041e29cc6d88d9929ea2bec27e85990325007e00b8011003e255422c8b10803f000c00a80190a62004402a8bd90846000c00c801100aa2f6424e80150a624da42d488991eaa04d400481d1157236c408b8fe100dd00660048011180e005c5848015026a0024173919703a22ac438a809e802f002400b80190046007c604402583ba1002011c00913b6116200fc019002e0bcc198801505920024790923f1c961db40258ab08033000c00b801502320b2429893690b5220f444e88a5009e1fc4427814516fe01ac07484e705e609743a58224802f000c0088015001204d452e8c0717fe005c60881390592046487b806b17b2097469b833b0126074c21480ad18be2ae200bc341002900460018017004a00540138011179e2bcc12e80568023000c00a8537004e4da42d4889d112a226c436889910ee3d54012801f059e04d4004849d0022074400c8191013a008c78e802d160a29cc26b91b309fa28ea016c015059e009400c889d112a22647aa8ef109ae059c5564023893a008c00a8135001207446d88193004a2a9c4158afa8047000c00a853726d216a444e8895004a0b3c01189d11079004600b8010804f000c00b873b001200445814025802e0094008c25d0021009600f8017002a002409a81d10e76097480481910012024c137813f068a00bc057401f8006007c0748015059e1cec09a8009004a07449879369119e2a8447f811505b205fc2b54025804e007e0748015059e14dc0048019008e0c9c00f8b0916fe1fc4008884906ed007e0018015059e14dc9b490030b510066001801500124c3c9b4904b119e29ca00bc003002a01ac167801901d204f43f68ffb002e1cec0048b03008e00441b3945b1811006600c806b003e00440128015059e14dc0048b0902320ca48324025802a0b3c16c800903ae392200fc003002a0b3c29b93690b522294427801906ee004200cc00300d60054167873b026a00240e88191013a2c0c9b490350129005e001801526d23b62008c003002a0b3c39d8009002e007c1a2837f031e00940058019033205dc33882230d1e142c28d860700220f2a012c003004a4cb4559401f8076005e0168017002a0b3c39d817106fa002400f837f015e0d140188dcb050a2eaa018c18d006232247bc8e32803f000c0048099005e0d1425c84c7003d00be001808f01560104003401780061cec00481f30432005c055808f006100b6001873b005a0714004821903e636ec0c4801708ee377c01781eb0063000c00393c91c6500be00182a71bde023c159402da43a1cec0048345002e1302011c01500e61fc465e83391c9a04f200ec021002f079c00340158006008c00e801703c6128c00a8461037a00246d880c30c3d005e001801700661dec011801502e200b41e18a490b06367c025808a805b005c532402786c2011a00ec015003a009c016802f008e00c444e889511323fec004801714ba18bc01980150786))) (q (ReplayFast.packedGroup 6 0x10bc0018439118e226c436805a801b0004006401ba022000a009c029002606f40e580070036004c00e81cb0ef600ac00a8309219d00ae0098029039606f42ed401d8ef6004c0e58007003900a6009877b039600a2009c0130785006e21782870a9e122a009c0030ef6006c0118013003b00040188049002a3b42009c01b0ef600741a28e65006e1084001801b004610bc298939f113a1fc444a889910521c842c1813500260744015848b03f604643b2814121923bc44118f74806f000c00d813500260744011842f0a624e7c44e87f1003a108437b848b0057006c217817121fe0b34056805308710076001801b085e160c25d877b002a04d400981d102e2008c0ee8309237a122c3b281530096111200dc0310092000c01194d8802700ac00e8135006e006c06180731e5e14340618f2f0a3e144c0bc801b017602cc01f85a1002612ec393808f006208f201bc01d005602cc02383270092011421c402b8ef600546dd401d803a000c143805108710076143877b003a006c014401d803a1dec014c015006201246f5401d8006045c2ce877b0b1600f400e802901d2408c3f687f309961f7c1d8809d1a6900a60c8804d186a10b200ec00300e6162c08b813509aa16141cc88e30482013c0748c391bc206540c885b3012600dc4e982f68037090c0b440038006018a00bc049005a000a009c8e505ee101433140118086017a007c72908c500361e4805c8007000c00680110026003c00f805506520cc4197807906aa0232009c011001a000c003801d002601e43948017003601641648119107a0cec1b7808d064e088c1bf809104aa48741f4805d0062079c2db4017802e042c01540178a96004c03c8729003a00440018da502060bd4046938d12020eba009c0110006001c2a78331011a0dbc6d2801a8023004c006c00d011a072c00883f9000602cc270801b001e03a41a989a8802301e4006800300221db479081cb003500460e7808c801b072c00d800d000648fc03c400d80060cbc1fc81cb0036003c4748ee31ec5002602e8db08007000c00380170036072c0098009001e007c0068abd00f24d1c0148dba801b072c004801f00260d5c1028029011a080c03b40098396004c275837b1b4a023402b815b00f1000e0048017099e000c0098531000e16b4452884f04ce0974486808d00d60032001c009002e00442674001800613cc00040618002000c278405f800602aa02ec0010006130a02dc841000101669a8800080a7014c0004057800646fa02ad015000101462058000809f000c4fa40498002000c20b4045917e0002020c427000100f61d680008077000c7b9403591ee0002019c00100060b7a018c0032a660002017c8c1000100b634080008057000c5e74027892e0002012c49b0001008e24f8000804318d4000401f864a000200ec0031371006e0018a488033021c0004015810a0002008c00307f22f6c82c88c51541002600782cf0012001c00881c1016605c405d80e9008e027419383751092212c3f887df18aa4e6406940118006005c55095771dc609bc5ed40098012005c00080030986003c5e9801116962a82008c001059e357c77182f90405002600180071b6200240088bdb002a005c5ec8003000204d40e88afd06ca0f7c167853717a60c942e7820504aa38f200bc00315e50056001800900222f6c579800f0006001c6d881c115423b8c13740118012004400180071b622f64abb81c101190046001800915e6000c00381351b6207440078bd30002000c55e8231015a014c5a58bca801f000c5ec400d800600045798bdb17a63ddc57e40098006002457991971541002600180071b6204d40ce81d107f22f6c4dc8af3118a0d22003c001000611fc24f8493094a129c003800917a62f2c5ed858b039605a410383c90b7629240e08087154248fc57982e7061214040068f0509d6006a004c0030002127c20640078002000c24f840d0002000c253849f17a60004001849f094a11fc0e5816907f207045508a4917b2001c771957315e5001e0008003094a124c24f83591795000600a81350012005c0e8800f00021c0c0088019118e127400e8899113a22946d88f5510ee1f8425484b5050e10b445c84d901d6190407480ed073a064c0c88439000e02746cc92692a360d1c31891b325e60c44193806d02da199c30d84fd045a02c4895401d80021c6400e800f002a231c44c8f55026a002400b81d1093a36c42c18011050e007c17c816f12be02b418c401f802a004400b8287026a00240e8800f05824a44155401d801e231c44e889509d6007a00bc003002e003c0008703002213ac00e840d058210b43208024803b000c00b80010e221c5c275801d021a00540078531002201842d488990b261c0c01184bb081a10b42458641099222e426c81190e4a222c0748397077e11dc06d807b0102008405b8091009605241fa4023803a00540078531002201842d488991ff6434c245401da32e005e00780171dce227444a801d003f00043818011002a1084778848a803b00043818017001e0064320816b09aa22e4074829d02e20d349f681e7184d005e0088017085a000c0b880010012005409a81110b1e1334007801104f6451c44e88950b421c0c16b800b08420a340f382931de202ac245808f23820d1471940198006004420640178006) (q (ReplayFast.packedGroup 4 0xc400b8e5f0026000400380110a6a000c0e7800907f209bc55c8a7300420054391802e8013000c01880171cbe004c0008007039e2aec004840714e5000e01880171cbe001c008800f003a1f643ee8f550fe207bc00c890f0005000600380010015001e006801f0062005c003805d1cf5007e0038031002e5362001c2e50005007669a80028013420c004401b8082000a002c005000500661b68008802b0b3c004401386460022008c0270005003e0528002801b000c004800b048600c40168e8f1cbe005400f8323001d002e0188003004600b473d40098032004c1fc842f00060094009801907f2002490e836700ba011c2aa801b009239ea004c003003a002c012801300320fe40e880091b620adc35f800d00025204008830901b500260e88008803b01ac00583c304ea000a005c00300320bd4081854b004a0074958889f118622943f0889b10da13ac01880490016029401a803b01ae0104317806b087d007600c84eb0859006e39480328027004c1604019803a168c00d80190026007c22182c0803b000c21080050039006e0018421003a0014014801d0036122a014c0030842007478080190026007c99f82c0803b0a1c00c8013243a0b0200cc003003200742d180390841006600e80b3008e0d9c0e0858b007a0064030811c803b) (ReplayFast.packedGroup 1 0x1c00085a30396005c0188e5f0026000c0e78a05000a29941fc84cf09d629a450c8a59001e006c8c5886a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41376 : (runProg 6 (evenMask 217) (s41376,get4 s41376 0) p41376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h62 h64 h78 h84 h87 h88 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z979 87),Z4931,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1886,Z5861,Z1886,Z1886⟩,⟨(R u113 Z2551 113),(R (R Z7431 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3690,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1296,Z5265,Z1296,Z1296⟩,⟨Z2050,(R (R Z6482 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u22 Z2750 22),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z496 78),Z4088,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1468,Z5694,Z1468,Z1468⟩,⟨(R u43 Z2224 43),Z6967,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2942⟩,⟨⟨(R u109 Z664 109),Z4554,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5771,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 Z2330 45),(R Z7257 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1039 84),Z5005,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1956,(R Z6100 u64 64),Z1956,Z1956⟩,⟨(R u113 Z2602 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3762,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5290 u62 62) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2066,(R (R Z6598 u64 64) u94 94),Z2066,Z2066⟩,⟨Z2815,(R Z7753 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z542 107),Z4224,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,Z5714,Z1518,Z1518⟩,⟨(R u107 Z2241 107),(R Z7021 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1753,Z5791,Z1753,Z1753⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1112 22),Z5028,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1984,(R (R Z6304 u24 24) u88 88),Z1984,Z1984⟩,⟨(R Z2654 u20 20),(R (R (R Z7634 u24 24) u88 88) u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u87 Z345 87),Z3828,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1410,Z5655,Z1410,Z1410⟩,⟨(R Z2098 u72 72),(R (R Z6778 u16 16) u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2834,(R Z7807 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z588 u16 16),Z4480,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,Z5734,Z1599,Z1599⟩,⟨(R u107 Z2273 107),(R (R Z7095 u24 24) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3067⟩,⟨⟨(R u78 Z807 78),Z4658,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u43 Z1789 43),(R (R Z5814 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2485,(R (R Z7352 u16 16) u64 64),Z2485,Z2485⟩,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5051,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2020,(R (R Z6454 u24 24) u88 88),Z2020,Z2020⟩,⟨(R u84 Z2674 84),(R (R (R Z7657 u24 24) u88 88) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,Z5671,Z1445,Z1445⟩,⟨Z2196,(R Z6868 u64 64),Z2196,Z2196⟩,Z2877⟩,⟨⟨Z614,Z4516,Z614,Z614⟩,⟨(R u87 Z1615 87),Z5751,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2313 109),(R Z7162 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4712,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z4991,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1890,(R (R Z5868 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2555 113),(R Z7457 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1337 90),Z5270,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2054,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2054,Z2054⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,⟨Z1503,(R (R Z5700 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u107 Z2228 107),(R (R (R Z6973 u24 24) u88 88) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u78 Z708 78),Z4566,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5775,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2357 109),(R Z7294 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z5009,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1967,(R (R Z6186 u24 24) u88 88),Z1967,Z1967⟩,⟨(R u113 Z2616 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3767,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1362,Z5297,Z1362,Z1362⟩,⟨Z2070,(R Z6710 u64 64),Z2070,Z2070⟩,⟨Z2819,(R Z7774 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),Z4240,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1573,Z5718,Z1573,Z1573⟩,⟨(R u43 Z2245 43),(R (R Z7041 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z752,Z4612,Z752,Z752⟩,⟨Z1768,Z5798,Z1768,Z1768⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7333 u16 16) u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R Z5034 u62 62) u126 126),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1988,(R Z6346 u64 64),Z1988,Z1988⟩,⟨Z2662,(R (R (R Z7643 u24 24) u88 88) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z357 8),Z3837,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1419,Z5659,Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6820 u24 24) u88 88) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7822 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z592,Z4494,Z592,Z592⟩,⟨(R u87 Z1603 87),Z5738,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2277 107),(R (R Z7113 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z815 78),(R (R Z4666 u62 62) u126 126),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u107 Z1815 107),Z5819,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z7358 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩⟩,⟨⟨⟨Z139,Z3660,Z139,Z139⟩,⟨(R Z1275 u26 26),(R (R Z5056 u62 62) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2025,(R (R Z6462 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u49 Z2694 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1449,Z5677,Z1449,Z1449⟩,⟨Z2203,(R Z6880 u64 64),Z2203,Z2203⟩,Z2887⟩,⟨⟨Z618,Z4527,Z618,Z618⟩,⟨Z1621,Z5756,Z1621,Z1621⟩,⟨(R u109 Z2317 109),(R (R Z7179 u16 16) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4720,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1862,Z5847,Z1862,Z1862⟩,⟨Z2522,(R (R Z7391 u16 16) u64 64),Z2522,Z2522⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1024 84),Z4995,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1924 109),(R (R Z5872 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2574,(R (R (R Z7503 u24 24) u88 88) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1347 90),Z5276,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2058 8),(R Z6576 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4114 u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1507,(R (R Z5705 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2233 107),(R (R Z6977 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4576,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5781 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7303 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z5018,Z1088,Z1088⟩,⟨Z1973,(R (R (R Z6246 u16 16) u24 24) u88 88),Z1973,Z1973⟩,⟨Z2633,(R (R Z7576 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u8 Z304 8),Z3794,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1384,(R (R Z5305 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2080,Z6742,Z2080,Z2080⟩,⟨(R u87 Z2823 87),(R (R Z7781 u64 64) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4247 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1579,Z5722,Z1579,Z1579⟩,⟨(R u43 Z2249 43),(R Z7062 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z764,(R (R Z4616 u62 62) u126 126),Z764,Z764⟩,⟨Z1774,Z5802,Z1774,Z1774⟩,⟨Z2477,(R (R (R Z7337 u16 16) u24 24) u88 88),Z2477,Z2477⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1188 87),(R (R Z5040 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1992,(R (R Z6402 u24 24) u88 88),Z1992,Z1992⟩,⟨Z2666,(R (R Z7647 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3854,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5663,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6825 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7839 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z603,Z4504,Z603,Z603⟩,⟨(R u87 Z1607 87),Z5742,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2301 45),Z7122,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3083⟩,⟨⟨(R Z828 u72 72),Z4675,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u107 Z1828 107),Z5828,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨(R u90 Z1281 90),Z5253,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2032,(R (R Z6469 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3885,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5684,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2210 43),(R (R (R Z6920 u16 16) u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4538,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5763,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z7203 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z4729 u62 62) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1870,Z5851,Z1870,Z1870⟩,⟨(R u49 Z2526 49),(R Z7414 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1936 109),(R (R Z6053 u24 24) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2579 49),Z7542,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5282,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2062 8),(R Z6586 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2801,(R Z7711 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z522 43),Z4206,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1514 u94 94),Z5710,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2237 107),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4583 u62 62) u126 126),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1742,(R (R Z5786 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7319 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3599,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1102 22),Z5022,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1980,(R Z6266 u16 16),Z1980,Z1980⟩,⟨(R Z2650 u20 20),(R (R Z7604 u64 64) u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z341,Z3823,Z341,Z341⟩,⟨Z1397,(R (R Z5310 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2087,(R Z6771 u16 16),Z2087,Z2087⟩,⟨Z2830,(R (R Z7793 u64 64) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z568,Z4471,Z568,Z568⟩,⟨Z1588,Z5728,Z1588,Z1588⟩,⟨(R u107 Z2269 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3047⟩,⟨⟨Z775,(R (R Z4642 u62 62) u126 126),Z775,Z775⟩,⟨Z1780,(R (R Z5809 u62 62) u126 126),Z1780,Z1780⟩,⟨Z2481,(R (R (R Z7341 u16 16) u24 24) u88 88),Z2481,Z2481⟩,(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1193 87),(R (R Z5045 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,Z6436,Z1996,Z1996⟩,⟨(R u84 Z2670 84),(R (R (R Z7653 u24 24) u88 88) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5667,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2176,(R Z6849 u94 94),Z2176,Z2176⟩,⟨Z2869,(R Z7848 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z609,(R (R Z4508 u62 62) u126 126),Z609,Z609⟩,⟨Z1611,Z5747,Z1611,Z1611⟩,⟨(R u45 Z2309 45),Z7152,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3098⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4688 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R (R Z5835 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2514 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3392⟩⟩,⟨⟨⟨Z176,Z3682,Z176,Z176⟩,⟨(R u90 Z1287 90),Z5259,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2046,(R (R Z6474 u24 24) u88 88),Z2046,Z2046⟩,⟨(R u113 Z2725 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4076,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1458,Z5690,Z1458,Z1458⟩,⟨(R u43 Z2216 43),Z6942,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z657 109),(R (R Z4546 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1658,Z5767,Z1658,Z1658⟩,⟨(R u109 Z2326 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4926,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1879,Z5857,Z1879,Z1879⟩,⟨(R u49 Z2531 49),(R (R Z7427 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z980 87),Z4934,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1887,(R (R Z5862 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2552 113),(R (R Z7432 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3707,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1306,(R (R Z5266 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2051,(R (R Z6484 u24 24) u88 88),Z2051,Z2051⟩,⟨Z2763,(R (R Z7678 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4092,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1471,Z5695,Z1471,Z1471⟩,⟨(R u43 Z2225 43),(R Z6970 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2946⟩,⟨⟨(R u78 Z698 78),Z4556,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1674 u94 94),(R (R Z5772 u62 62) u126 126),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u45 Z2331 45),(R Z7277 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨(R (R u84 Z1040 84) u88 88),Z5006,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1964,(R Z6106 u16 16),Z1964,Z1964⟩,⟨(R u113 Z2605 113),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3763,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5292,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u8 Z2067 8),(R (R Z6600 u64 64) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2816,Z7755,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z545 107),Z4228,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u22 Z1521 22),(R (R Z5715 u62 62) u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2242,Z7022,Z2242,Z2242⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z5792,Z1754,Z1754⟩,⟨Z2435,(R Z7328 u16 16),Z2435,Z2435⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1113 22),Z5029,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1985,(R Z6314 u94 94),Z1985,Z1985⟩,⟨Z2659,(R (R Z7635 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u87 Z346 87),Z3829,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1411,Z5656,Z1411,Z1411⟩,⟨(R Z2099 u72 72),(R (R Z6781 u24 24) u88 88),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R Z7811 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z589,Z4484,Z589,Z589⟩,⟨(R u87 Z1600 87),Z5735,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2274 107),(R (R (R Z7109 u24 24) u88 88) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z809,Z4660,Z809,Z809⟩,⟨(R u43 Z1801 43),Z5815,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2490 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5052 u62 62) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2021,(R (R Z6456 u24 24) u88 88),Z2021,Z2021⟩,⟨Z2675,(R (R (R Z7658 u24 24) u88 88) u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,Z5674,Z1446,Z1446⟩,⟨Z2200,Z6871,Z2200,Z2200⟩,Z2878⟩,⟨⟨Z615,Z4518,Z615,Z615⟩,⟨(R u87 Z1616 87),(R (R Z5752 u62 62) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2314 109),Z7164,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3103⟩,⟨⟨Z883,(R (R Z4714 u62 62) u126 126),Z883,Z883⟩,⟨Z1858,Z5843,Z1858,Z1858⟩,⟨(R u113 Z2519 113),(R Z7384 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1018 84),Z4992,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1892 45),(R (R Z5869 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1341 90),Z5271,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2055,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2055,Z2055⟩,⟨(R Z2783 u86 86),(R (R Z7682 u24 24) u88 88),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u90 Z501 90),Z4108,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1504,Z5701,Z1504,Z1504⟩,⟨(R u107 Z2229 107),(R (R Z6974 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u78 Z710 78),Z4568,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1678,Z5776,Z1678,Z1678⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),(R (R Z5010 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1969,(R (R Z6188 u24 24) u88 88),Z1969,Z1969⟩,⟨(R u113 Z2617 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3769,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1365,Z5300,Z1365,Z1365⟩,⟨Z2076,(R (R Z6719 u24 24) u88 88),Z2076,Z2076⟩,⟨(R u87 Z2820 87),(R (R Z7775 u64 64) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4244,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1575,Z5719,Z1575,Z1575⟩,⟨(R u43 Z2246 43),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z755,(R (R Z4613 u62 62) u126 126),Z755,Z755⟩,⟨Z1769,Z5799,Z1769,Z1769⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R (R Z7334 u16 16) u24 24) u88 88) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3299⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨(R u87 Z1185 87),Z5035,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1989,(R Z6348 u64 64),Z1989,Z1989⟩,⟨(R u84 Z2663 84),(R (R Z7644 u24 24) u88 88),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z360 8),Z3843,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1420,Z5660,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6822 u24 24) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,(R Z7826 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z596,Z4496,Z596,Z596⟩,⟨Z1604,Z5739,Z1604,Z1604⟩,⟨(R u107 Z2278 107),(R (R Z7114 u24 24) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z816 78),(R (R Z4668 u62 62) u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u107 Z1818 107),(R (R Z5821 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3323⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R Z1276 u26 26),Z5247,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2026,(R (R Z6464 u24 24) u88 88),Z2026,Z2026⟩,⟨(R u113 Z2708 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5678 u62 62) u126 126),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2204,(R (R Z6889 u24 24) u88 88),Z2204,Z2204⟩,(R Z2888 u88 88)⟩,⟨⟨(R u45 Z631 45),Z4530,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R (R Z5759 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2319 109),(R Z7184 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u90 Z929 90),(R (R Z4722 u62 62) u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1863,(R (R Z5848 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2523 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),Z4996,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1925 109),(R (R Z5982 u24 24) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2575,(R (R Z7506 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1348 90),Z5278,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2059 8),(R Z6580 u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2787,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4115 u62 62) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1509,Z5706,Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R (R Z6978 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u78 Z719 78),Z4580,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5782,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3248⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u86 86),(R (R Z5019 u62 62) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1975,(R (R (R Z6248 u16 16) u24 24) u88 88),Z1975,Z1975⟩,⟨Z2639,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z305 8),Z3795,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1385,Z5306,Z1385,Z1385⟩,⟨Z2081,(R (R Z6752 u24 24) u88 88),Z2081,Z2081⟩,⟨Z2827,(R Z7782 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z559,(R (R Z4248 u62 62) u126 126),Z559,Z559⟩,⟨Z1582,(R (R Z5723 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u43 Z2250 43),(R Z7063 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨Z1775,Z5804,Z1775,Z1775⟩,⟨Z2478,(R (R (R Z7338 u16 16) u24 24) u88 88),Z2478,Z2478⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1189 87),Z5042,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1993,(R (R Z6404 u24 24) u88 88),Z1993,Z1993⟩,⟨(R u84 Z2667 84),(R (R Z7648 u24 24) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3858,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5664,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6826 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7841 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z604,(R (R Z4505 u62 62) u126 126),Z604,Z604⟩,⟨Z1608,Z5743,Z1608,Z1608⟩,⟨(R u45 Z2306 45),Z7131,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3089⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z5830 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3677,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1283 90),(R (R Z5256 u62 62) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2035,(R (R Z6470 u24 24) u88 88),Z2035,Z2035⟩,⟨(R u113 Z2718 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3886,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z5685 u62 62) u126 126),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2212 43),Z6933,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4540,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5764,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z7211,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z960 u20 20),(R (R Z4730 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1874,(R (R Z5852 u62 62) u126 126),Z1874,Z1874⟩,⟨(R u49 Z2528 49),Z7419,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5001,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1939,(R (R Z6054 u24 24) u88 88),Z1939,Z1939⟩,⟨(R u49 Z2587 49),Z7548,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5283 u62 62) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2063,(R Z6588 u94 94),Z2063,Z2063⟩,⟨Z2804,(R (R Z7740 u64 64) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z525 43),Z4208,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1515 u94 94),Z5711,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2238 107),(R Z7005 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z4584 u62 62) u126 126),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1744,Z5787,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1103 22),Z5024,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1981,(R (R Z6292 u16 16) u64 64),Z1981,Z1981⟩,⟨(R Z2651 u20 20),(R Z7611 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u87 Z342 87),Z3824,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1407,(R (R Z5312 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2089,(R Z6772 u16 16),Z2089,Z2089⟩,⟨(R u87 Z2831 87),(R (R Z7796 u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z579,Z4472,Z579,Z579⟩,⟨Z1591,(R (R Z5730 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u107 Z2270 107),(R (R Z7070 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3052⟩,⟨⟨Z776,(R (R Z4644 u62 62) u126 126),Z776,Z776⟩,⟨Z1781,Z5811,Z1781,Z1781⟩,⟨Z2482,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),Z2482,Z2482⟩,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1194 87),Z5046,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,Z6440,Z2006,Z2006⟩,⟨Z2671,(R (R (R Z7654 u24 24) u88 88) u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1442 90),Z5668,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2177,(R Z6850 u94 94),Z2177,Z2177⟩,Z2871⟩,⟨⟨Z610,Z4512,Z610,Z610⟩,⟨(R u87 Z1612 87),(R (R Z5748 u62 62) u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2310 45),(R Z7157 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3099⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4702 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R (R Z5837 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z7377 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3683,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1290 90),Z5262,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2047,(R (R Z6476 u24 24) u88 88),Z2047,Z2047⟩,⟨(R u113 Z2726 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4078,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1459 84),(R (R Z5691 u62 62) u126 126),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2221 43),(R Z6945 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z659 109),(R (R Z4547 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1661,Z5768,Z1661,Z1661⟩,⟨(R u109 Z2327 109),(R (R Z7233 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3211⟩,⟨⟨(R u84 Z970 84),Z4927,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1880,(R (R Z5858 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u49 Z2532 49),(R (R Z7428 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z981 87),(R (R Z4935 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1888,(R (R Z5864 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2553 113),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3708,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1335 90),Z5267,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2052,(R (R Z6486 u24 24) u88 88),Z2052,Z2052⟩,⟨Z2772,(R (R Z7679 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z498 78),Z4094,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1477,(R (R Z5696 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2226 107),(R (R Z6971 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2949⟩,⟨⟨(R u78 Z699 78),Z4560,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5773,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u45 Z2334 45),(R Z7282 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5007,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1965,(R Z6108 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2612 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3764,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨(R u8 Z2068 8),(R Z6650 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2817 87),(R Z7765 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4232,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5716,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2243 43),Z7023,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z749 u16 16),Z4601,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R (R Z5794 u62 62) u126 126),Z1755,Z1755⟩,⟨(R Z2456 u64 64),(R (R Z7331 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1114 22),Z5032,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1986,Z6334,Z1986,Z1986⟩,⟨Z2660,(R (R Z7639 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z348 u72 72),Z3830,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1412,Z5657,Z1412,Z1412⟩,⟨(R Z2100 u72 72),(R Z6792 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,(R Z7816 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z590 u16 16),Z4488,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,(R (R Z5736 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u107 Z2275 107),(R (R Z7111 u24 24) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z810,Z4662,Z810,Z810⟩,⟨(R u43 Z1802 43),(R (R Z5816 u62 62) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2496 49),(R Z7354 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5054 u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2022,(R (R (R Z6458 u24 24) u88 88) u94 94),Z2022,Z2022⟩,⟨Z2681,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1447 84),Z5675,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2201,(R Z6873 u64 64),Z2201,Z2201⟩,Z2880⟩,⟨⟨Z616,Z4520,Z616,Z616⟩,⟨Z1617,Z5754,Z1617,Z1617⟩,⟨(R u109 Z2315 109),(R Z7171 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3104⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z4716 u62 62) u126 126),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1859,(R (R Z5845 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2520 113),(R Z7385 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1019 84),Z4993,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1898 45),Z5870,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2557 113),(R Z7478 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1342 90),Z5272,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2056 8),(R Z6572 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7683 u24 24) u88 88),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4112,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1505,(R (R Z5703 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u107 Z2230 107),(R (R Z6975 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u78 Z712 78),Z4572,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5777 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R Z7297 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),Z5011,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1970,(R Z6198 u94 94),Z1970,Z1970⟩,⟨Z2626,(R (R Z7574 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1371,(R (R Z5301 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2077,(R Z6732 u16 16),Z2077,Z2077⟩,⟨Z2821,(R Z7776 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4245 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,Z5720,Z1576,Z1576⟩,⟨(R u43 Z2247 43),(R (R Z7059 u16 16) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z756,(R (R Z4614 u62 62) u126 126),Z756,Z756⟩,⟨Z1770,(R (R Z5800 u62 62) u126 126),Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7335 u16 16) u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1186 87),Z5038,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1990,(R (R Z6354 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u84 Z2664 84),(R (R Z7645 u24 24) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3847,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1423,(R (R Z5661 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7829 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z597,Z4498,Z597,Z597⟩,⟨Z1605,Z5740,Z1605,Z1605⟩,⟨(R u45 Z2299 45),(R (R Z7116 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3079⟩,⟨⟨(R u78 Z819 78),Z4672,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1819 107),Z5822,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3672,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1278 u26 26),Z5248,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2028,(R (R Z6466 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u113 Z2712 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,⟨(R u90 Z1451 90),Z5679,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2205,(R (R Z6905 u24 24) u88 88),Z2205,Z2205⟩,(R Z2889 u88 88)⟩,⟨⟨(R u45 Z633 45),Z4532,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1626,Z5760,Z1626,Z1626⟩,⟨(R u109 Z2320 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z936,(R (R Z4724 u62 62) u126 126),Z936,Z936⟩,⟨Z1866,Z5849,Z1866,Z1866⟩,⟨(R u49 Z2524 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),Z4998,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1930 109),(R (R Z5984 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1349 90),Z5279,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2060,(R Z6582 u94 94),Z2060,Z2060⟩,⟨Z2790,(R Z7697 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z512,(R (R Z4116 u62 62) u126 126),Z512,Z512⟩,⟨Z1510,(R (R Z5707 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2235 107),(R (R Z6979 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2986⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4581 u62 62) u126 126),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5784 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1100 22),Z5020,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1976,(R Z6256 u16 16),Z1976,Z1976⟩,⟨Z2645,(R Z7587 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z309 8),Z3799,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1386,(R (R Z5308 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2083,(R (R (R Z6767 u16 16) u24 24) u88 88),Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R (R Z7786 u64 64) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1584,Z5724,Z1584,Z1584⟩,⟨(R u43 Z2251 43),(R Z7065 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨Z1778,(R (R Z5805 u62 62) u126 126),Z1778,Z1778⟩,⟨Z2479,(R (R (R Z7339 u16 16) u24 24) u88 88),Z2479,Z2479⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1190 87),Z5043,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1994,(R Z6416 u94 94),Z1994,Z1994⟩,⟨Z2668,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3859,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5665,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2155,(R (R Z6827 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2867,(R Z7842 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z605,(R (R Z4506 u62 62) u126 126),Z605,Z605⟩,⟨(R u87 Z1609 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2307 45),(R (R Z7144 u64 64) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3091⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4684,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z5833 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3679,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1284 90),Z5257,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2043,(R (R Z6471 u24 24) u88 88),Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z3966 u62 62) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1455 90),Z5686,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2213 43),(R (R Z6934 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4542,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5765,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z7215 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (R Z4731 u62 62) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1875,Z5854,Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R Z7422 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5002,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1943,(R (R Z6056 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z7562,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R (R u90 Z1356 90) u94 94),Z5284,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2064 8),(R Z6590 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2809 u23 23),Z7742,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z530 43),Z4216,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1516 u94 94),Z5712,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z7008 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2993 u126 126)⟩,⟨⟨Z724,Z4586,Z724,Z724⟩,⟨Z1748,(R (R Z5788 u62 62) u126 126),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1104 22),Z5026,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨(R Z2652 u20 20),(R Z7622 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u87 Z343 87),Z3825,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,⟨Z2092,(R Z6774 u16 16),Z2092,Z2092⟩,⟨(R u87 Z2832 87),(R Z7802 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4474,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1593 u23 23),Z5732,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2271 107),(R Z7081 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3056⟩,⟨⟨(R u78 Z804 78),Z4648,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1782,(R (R Z5812 u62 62) u126 126),Z1782,Z1782⟩,⟨Z2483,(R (R Z7344 u16 16) u94 94),Z2483,Z2483⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5048,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2017,(R (R Z6450 u24 24) u88 88),Z2017,Z2017⟩,⟨(R u84 Z2672 84),(R (R (R Z7655 u24 24) u88 88) u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1443 90),Z5669,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2178,(R Z6851 u94 94),Z2178,Z2178⟩,Z2872⟩,⟨⟨Z612,Z4513,Z612,Z612⟩,⟨(R u87 Z1613 87),Z5749,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2311 45),Z7159,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3100⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4704 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z5840,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R Z7378 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3684,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1292,Z5263,Z1292,Z1292⟩,⟨Z2048,(R (R Z6478 u24 24) u88 88),Z2048,Z2048⟩,⟨Z2731,(R (R Z7675 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4080,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1466,Z5692,Z1466,Z1466⟩,⟨(R u43 Z2222 43),(R (R Z6959 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z660 109),(R (R Z4548 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1670,Z5769,Z1670,Z1670⟩,⟨(R u109 Z2328 109),(R (R Z7234 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z971 84),Z4928,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1884,Z5859,Z1884,Z1884⟩,⟨(R u113 Z2549 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z4936,Z982,Z982⟩,⟨Z1889,(R (R Z5866 u62 62) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2554 113),(R Z7453 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3712,Z194,Z194⟩,⟨(R u90 Z1336 90),Z5269,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2053 8),(R (R Z6488 u24 24) u88 88),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2781 u126 126),(R (R Z7680 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u90 Z499 90),Z4096,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1489,Z5697,Z1489,Z1489⟩,⟨(R u107 Z2227 107),(R (R Z6972 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2960⟩,⟨⟨(R u78 Z702 78),Z4564,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1676 u88 88),Z5774,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 Z2356 109),(R Z7286 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z5008,Z1042,Z1042⟩,⟨Z1966,(R (R Z6124 u24 24) u88 88),Z1966,Z1966⟩,⟨(R u113 Z2614 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3765,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1361,(R (R Z5296 u62 62) u126 126),Z1361,Z1361⟩,⟨(R u8 Z2069 8),(R Z6686 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2818,(R Z7769 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z548 107),Z4236,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1572,Z5717,Z1572,Z1572⟩,⟨(R u43 Z2244 43),(R Z7033 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z750,Z4603,Z750,Z750⟩,⟨Z1756,Z5795,Z1756,Z1756⟩,⟨(R Z2457 u16 16),(R (R (R Z7332 u16 16) u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1115 22),Z5033,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1987,Z6340,Z1987,Z1987⟩,⟨(R u84 Z2661 84),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3831,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨(R Z2101 u72 72),(R (R Z6806 u24 24) u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,Z7818,Z2843,Z2843⟩⟩,⟨⟨(R Z591 u16 16),Z4492,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1602,Z5737,Z1602,Z1602⟩,⟨(R u107 Z2276 107),(R (R Z7112 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z813,Z4664,Z813,Z813⟩,⟨Z1807,Z5818,Z1807,Z1807⟩,⟨(R u49 Z2505 49),(R Z7355 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z5055,Z1254,Z1254⟩,⟨Z2023,(R (R (R Z6460 u24 24) u88 88) u94 94),Z2023,Z2023⟩,⟨(R u49 Z2682 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R u84 Z1448 84),Z5676,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2202,(R Z6877 u64 64),Z2202,Z2202⟩,Z2883⟩,⟨⟨Z617,Z4525,Z617,Z617⟩,⟨(R u87 Z1618 87),Z5755,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4718,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1860,Z5846,Z1860,Z1860⟩,⟨(R u113 Z2521 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1023 84),Z4994,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1918 109),(R (R Z5871 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),(R Z7485 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1343 90),(R (R Z5275 u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2057,(R Z6574 u94 94),Z2057,Z2057⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4113 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1506,Z5704,Z1506,Z1506⟩,⟨(R u107 Z2232 107),(R (R Z6976 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2975⟩,⟨⟨(R u78 Z715 78),Z4574,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5778,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7298 u16 16) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1084 87),Z5013,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1972,(R Z6200 u94 94),Z1972,Z1972⟩,⟨Z2628,(R (R Z7575 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z302 8),Z3793,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1383,Z5302,Z1383,Z1383⟩,⟨Z2078,(R (R Z6736 u24 24) u88 88),Z2078,Z2078⟩,⟨(R u87 Z2822 87),(R Z7777 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4246 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,Z5721,Z1578,Z1578⟩,⟨(R u43 Z2248 43),(R Z7061 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z758,(R (R Z4615 u62 62) u126 126),Z758,Z758⟩,⟨Z1772,Z5801,Z1772,Z1772⟩,⟨Z2475,(R (R (R Z7336 u16 16) u24 24) u88 88),Z2475,Z2475⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1187 87),Z5039,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1991,(R (R Z6356 u24 24) u88 88),Z1991,Z1991⟩,⟨Z2665,(R (R Z7646 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3848,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1432,Z5662,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6824 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7836 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z602,Z4500,Z602,Z602⟩,⟨(R u87 Z1606 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2300 45),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3080⟩,⟨⟨Z822,Z4673,Z822,Z822⟩,⟨(R u107 Z1827 107),(R (R Z5826 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3674,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1279 u26 26),Z5249,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2029,(R (R Z6468 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u113 Z2713 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3884,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1452 90),Z5683,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2206,Z6910,Z2206,Z2206⟩,(R Z2890 u88 88)⟩,⟨⟨(R u45 Z634 45),Z4536,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5761,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z7190 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4728,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1867,(R (R Z5850 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2525 49),(R (R Z7411 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1031 84),Z4999,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1931 109),(R Z6026 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2578 49),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1353 90),Z5281,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2061,(R Z6584 u94 94),Z2061,Z2061⟩,⟨Z2795,(R (R Z7704 u64 64) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z519 43),Z4120,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1513 u94 94),Z5708,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z6980 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z4582 u62 62) u126 126),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1731,Z5785,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7311 u16 16) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1101 22),Z5021,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1979,(R Z6264 u16 16),Z1979,Z1979⟩,⟨Z2649,(R Z7601 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u87 Z340 87),Z3800,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1387,Z5309,Z1387,Z1387⟩,⟨Z2086,(R (R Z6770 u16 16) u94 94),Z2086,Z2086⟩,⟨(R u87 Z2829 87),(R (R Z7790 u64 64) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z567,Z4469,Z567,Z567⟩,⟨Z1585,Z5725,Z1585,Z1585⟩,⟨(R u43 Z2252 43),(R Z7066 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨Z1779,Z5807,Z1779,Z1779⟩,⟨Z2480,(R (R (R Z7340 u16 16) u24 24) u88 88),Z2480,Z2480⟩,(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1192 87),Z5044,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1995,Z6434,Z1995,Z1995⟩,⟨(R u84 Z2669 84),(R (R (R Z7652 u24 24) u88 88) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3860,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u90 Z1440 90),Z5666,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2175,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2175,Z2175⟩,⟨Z2868,(R Z7845 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z608,(R (R Z4507 u62 62) u126 126),Z608,Z608⟩,⟨Z1610,Z5746,Z1610,Z1610⟩,⟨(R u45 Z2308 45),(R Z7151 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3096⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4686 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,Z5834,Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R Z7374 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3680,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1286 90),Z5258,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2044,(R (R Z6472 u24 24) u88 88),Z2044,Z2044⟩,⟨(R u113 Z2720 113),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4056,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u84 Z1457 84),Z5689,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2214 43),(R Z6937 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2916⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4545 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5766 u62 62) u126 126),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2325 109),(R (R (R Z7229 u24 24) u88 88) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R Z4732 u62 62) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1876,(R (R Z5855 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R (R (R Z7425 u24 24) u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5003,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1955,(R Z6098 u64 64),Z1955,Z1955⟩,⟨(R u49 Z2591 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3761,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u90 Z1357 90),Z5285,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u8 Z2065 8),(R Z6592 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2810 u23 23),(R Z7747 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1517 u94 94),Z5713,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),Z7017,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨(R Z746 u16 16),Z4588,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,Z5789,Z1749,Z1749⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7323 u16 16) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1105 22),(R (R Z5027 u62 62) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1983,(R (R Z6302 u24 24) u88 88),Z1983,Z1983⟩,⟨(R Z2653 u20 20),(R Z7629 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,⟨Z1409,Z5654,Z1409,Z1409⟩,⟨(R Z2097 u72 72),(R Z6775 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2833 87),Z7805,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4476,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1594 u23 23),Z5733,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2272 107),Z7089,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3061⟩,⟨⟨(R u78 Z806 78),Z4656,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1784,Z5813,Z1784,Z1784⟩,⟨Z2484,(R Z7345 u16 16),Z2484,Z2484⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5049 u62 62) u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2018,(R (R Z6452 u24 24) u88 88),Z2018,Z2018⟩,⟨(R u84 Z2673 84),(R (R (R Z7656 u24 24) u88 88) u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1444 84),(R (R Z5670 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2195,(R (R Z6855 u64 64) u94 94),Z2195,Z2195⟩,Z2874⟩,⟨⟨Z613,Z4515,Z613,Z613⟩,⟨Z1614,(R (R Z5750 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u45 Z2312 45),Z7160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3101⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4710,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z5841 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R Z7379 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩⟩,⟨⟨⟨Z182,Z3688,Z182,Z182⟩,⟨Z1293,Z5264,Z1293,Z1293⟩,⟨Z2049,(R (R Z6480 u24 24) u88 88),Z2049,Z2049⟩,⟨Z2734,(R (R Z7676 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z492 78),Z4084,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1467,Z5693,Z1467,Z1467⟩,⟨(R u43 Z2223 43),(R Z6962 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z663 109),Z4552,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5770,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2329,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2329,Z2329⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z972 84),Z4930,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1885,(R (R Z5860 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2550 113),(R (R Z7430 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41376 ok41376)
