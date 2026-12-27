import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s31264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 1080956277062172700) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 9371900858127027437632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 12617678868) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 92919001325701) (lf 900827138461597726) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825508373) (lf 7084306415907579953182) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038938879508502) (lf 950373880517230612) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641205973) (lf 1044925280483213348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558434312338) (lf 1008916280780783688) (lf 116558434312338) (lf 116558434312338)) (node (lf 1126004373065187498) (lf 109962437656616) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 6272559592575707807752) (lf 2089183) (lf 2089183)) (node (lf 139104127525053) (lf 127557308317776) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191075032088930599054) (lf 113259898847256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 123158187999296) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 8707664920497642422284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 16107044892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465225) (lf 9371954905720602493000) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374758) (lf 1062939682751217700) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 134155385176180) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 12617826342) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 1144046257687216240) (lf 12282159251) (lf 12282159251)) (node (lf 1432213954964668446) (lf 9371846801737359360040) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (lf 1148555360443547838)) (node (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 123159530176596) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 936836692953399310) (lf 132506789388457) (lf 132506789388457)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884139) (lf 1116998268757737500) (lf 130304812884139) (lf 130304812884139)) (node (lf 16175079633) (lf 9372062998708729348180) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 104464342564920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113810124955783) (lf 16643981379) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023607) (lf 7379562407478526738462) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 1062972119015325738) (lf 1810643) (lf 1810643)) (node (lf 13872496542763149099064) (lf 936846584397103154) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 720660063086346376) (lf 1134990677302804504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624304800) (lf 138550008840236) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315726437) (lf 130851011411976) (lf 7315726437) (lf 7315726437)) (lf 3408153)) (node (node (lf 10846928731713944436742) (lf 8265096191712208519192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1925323) (lf 7600923349557583544374) (lf 1925323) (lf 1925323)) (node (lf 7449960491) (lf 801728704534691860) (lf 7449960491) (lf 7449960491)) (lf 3490133))) (node (node (node (lf 10134610055) (lf 109964249595932) (lf 10134610055) (lf 10134610055)) (node (lf 532521) (lf 1080980466318344220) (lf 532521) (lf 532521)) (node (lf 134704470204565) (lf 1044957718224109576) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1144014371850010678) (lf 10134659219) (lf 10134659219)) (node (lf 12819341483) (lf 8855392005370522796062) (lf 12819341483) (lf 12819341483)) (node (lf 6510321693) (lf 15571083368) (lf 6510321693) (lf 6510321693)) (node (lf 17114816755) (lf 15838576696) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072873654468628) (lf 8855193843688383250456) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14295834821) (lf 9298239971626505338924) (lf 14295834821) (lf 14295834821)) (node (lf 16443547813) (lf 6272631652368769122316) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 3825541159) (lf 10603446300) (lf 3825541159) (lf 3825541159)) (node (lf 15906513037) (lf 7600959383852160712768) (lf 15906513037) (lf 15906513037)) (node (lf 139104396091627) (lf 7231889370199221420052) (lf 139104396091627) (lf 139104396091627)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 92919873962120) (lf 11543085084) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858267791) (lf 9150666030031676768320) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324303) (lf 107762072190996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900812293645844612) (lf 1080971123556745246) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1387172460663029780) (lf 9150341752166807830558) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1827015) (lf 14161182740) (lf 1827015) (lf 1827015)) (node (lf 1135043461982863572) (lf 1062952877159186468) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 1126004372394033306) (lf 136350717116456) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 8707529810309797806088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548160517701820) (lf 134154378182736) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191210140077751713934) (lf 136349643374616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 139650862661696) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 936852085981970444) (lf 62129453998121) (lf 62129453998121)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 7315234859) (lf 864791188308672540) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192777) (lf 8855392031758801862734) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 103365234393126) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855784546461073558) (lf 123155906297886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 1004396186398179364) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 8707664936990316838954) (lf 17114783987) (lf 17114783987))) (node (node (lf 6715326495144419672198) (lf 711652306021744664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 9150666016837537234984) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 7231925392399170682888) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 1466531) (lf 9298023787849274884120) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 139652204838996) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 9529917454) (lf 136905372803241) (lf 136905372803241)) (lf 3375433))) (node (node (node (lf 13221666949) (lf 954870333587488792) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 954873077803057180) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 9298276037806919712880) (lf 942163) (lf 942163)) (node (lf 132507124990184) (lf 127555966599272) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 113260302033034) (lf 17046683683) (lf 113260302033034) (lf 113260302033034)) (node (lf 4362543145) (lf 8855301933377975222302) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 1062972119552196658) (lf 1827019) (lf 1827019)) (node (lf 136905708437736) (lf 12617924658) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 87971199090824) (lf 86871619387416) (lf 87971199090824) (lf 87971199090824)) (node (lf 12953551008) (lf 8264961094718503436332) (lf 12953551008) (lf 12953551008)) (node (lf 7315693637) (lf 7674485122781442850828) (lf 7315693637) (lf 7315693637)) (lf 3522841)) (node (node (lf 100616656707719) (lf 9371900836136794882072) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 9371810780636921724982) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 1071944682177413140) (lf 15906726059) (lf 15906726059)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 131954482479132) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667114024) (lf 1080987063388209180) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1098995421161226388) (lf 122608164110348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867109) (lf 765702100364902436) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7748434236364146507923) (lf 927847081589628992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685041819) (lf 9150593953745941037086) (lf 12685041819) (lf 12685041819)) (node (lf 15101305045) (lf 16376389748) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 13154877508) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 105565330604086) (lf 15369674949) (lf 15369674949)) (node (lf 7449927751) (lf 8707601870102859120652) (lf 7449927751) (lf 7449927751)) (lf 3326245)) (node (node (lf 57728185999399) (lf 927828389891653660) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611341) (lf 9150485886046581620800) (lf 15906611341) (lf 15906611341)) (node (lf 139104127639725) (lf 93468420816916) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1116987273641295900) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 9372062987713613070400) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 127553281785876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1138699) (lf 13087604776) (lf 1138699) (lf 1138699)) (node (lf 34638441930791) (lf 6715389548831227346974) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 116010423418930) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 107763145932836) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 1080980471888609364) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472877) (lf 8264961092519480180776) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709958095056) (lf 765699906710355976) (lf 123709958095056) (lf 123709958095056)) (node (lf 14093884496544902529118) (lf 134155988795496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454617) (lf 7600878297068635340824) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166948361) (lf 136352864600136) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 107761535320076) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 1008906378532012060) (lf 3020201997) (lf 3020201997)) (node (lf 14027448521) (lf 9372026966613175435342) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 882798996190953514) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3020136461) (lf 13826023502) (lf 3020136461) (lf 3020136461)) (node (lf 1107989974220062870) (lf 139648580960286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 122608164306980) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1062952877561839658) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 819738698689249304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325175) (lf 100067101294636) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1044909887320424456) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 95119098552453) (lf 8265042148516679974936) (lf 95119098552453) (lf 95119098552453)) (node (lf 936859236700815496) (lf 139653010145376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579048063144) (lf 9003056021156922195982) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539273))) (node (node (node (lf 2617319431) (lf 1144021517937393688) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1135017065582231580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 1004380791356112904) (lf 1728659) (lf 1728659)) (node (lf 132506990739664) (lf 1062977066146562152) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5435940877) (lf 878307492667850806) (lf 5435940877) (lf 5435940877)) (node (lf 8120639529) (lf 7822320294045380313118) (lf 8120639529) (lf 8120639529)) (node (lf 2056403) (lf 129757338239032) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 134152364916786) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378251) (lf 8855148807692109463576) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 9150485875051465343020) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 7231790286609372577804) (lf 15906709733) (lf 15906709733)) (lf 3490077)) (node (node (lf 1035920284480454790) (lf 9150666008041444212760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906463941) (lf 9150539923744552026166) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 6567779561946705330196) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 2751668233) (lf 878296495940796446) (lf 2751668233) (lf 2751668233)) (node (lf 16308920467) (lf 1117024657037197340) (lf 16308920467) (lf 16308920467)) (node (lf 974937) (lf 122606285078542) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 801730897383931940) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190542357) (lf 1080969471201927232) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259563) (lf 9298239963929923944478) (lf 12819259563) (lf 12819259563)) (node (lf 16980353237) (lf 6567671468958578475016) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756268) (lf 15839232108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960982613777367054) (lf 7822194189957278826520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 123157516910646) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 6567806579146423091212) (lf 16040927463) (lf 16040927463)) (lf 3260711)) (node (node (lf 7046766629) (lf 1116979577059786780) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472298791052) (lf 8855365002464456196160) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 132507057823917) (lf 9002812830075578630164) (lf 132507057823917) (lf 132507057823917)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 13422362652) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 9371873840927309676616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 134150351650836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597722763) (lf 1144021519011135528) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680279) (lf 9150359766565317345310) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 14161510560) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 129753378816036) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671562903) (lf 1135030264486920288) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 8855301938875533361192) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 8560027915313891016712) (lf 843877) (lf 843877)) (lf 115457101795695841518534718)) (node (node (lf 123158188531870) (lf 9297978751853001097240) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754491495030974873608) (lf 123159127523406) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136904835915977) (lf 134149814779916) (lf 136904835915977) (lf 136904835915977)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 107215269134371) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059301) (lf 927847081589604380) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595529) (lf 9150666041026793046100) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194665) (lf 11409817642) (lf 7584194665) (lf 7584194665))) (node (node (lf 94567463469188) (lf 16107462768) (lf 94567463469188) (lf 94567463469188)) (node (lf 3825655833) (lf 8264961087021922041886) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 14966620196) (lf 614427) (lf 614427)) (node (lf 13872496543863466164312) (lf 127554758180906) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520954929301) (lf 954846689523630104) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 12617580552) (lf 1990851) (lf 1990851)) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 7822347312344609701912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 134149948997646) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 1597468) (lf 9597689991) (lf 9597689991)) (node (lf 368681) (lf 1080977167783411740) (lf 368681) (lf 368681)) (node (lf 102762089264516544363790356) (lf 74772361183240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 15839002732) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435924489) (lf 1008913531129298998) (lf 5435924489) (lf 5435924489)) (node (lf 66524816023577) (lf 9298059819944828796958) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956932425629850) (lf 1728700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833147) (lf 13153894456) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 46734143692805) (lf 9371873825534146887724) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 738678309214519308) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 2751782949) (lf 9372062965723380514840) (lf 2751782949) (lf 2751782949)) (node (lf 15906513093) (lf 9371954895824997842998) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930605) (lf 8707601874500905631764) (lf 68727060930605) (lf 68727060930605)) (lf 3473761))) (node (node (node (lf 79791760605869319544422404) (lf 13087522846) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852204083) (lf 1144050653250650140) (lf 7852204083) (lf 7852204083)) (node (lf 778263) (lf 14966439950) (lf 778263) (lf 778263)) (node (lf 136905641320661) (lf 97867541135396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108257235091) (lf 1135014321366990912) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845889707) (lf 94569274638376) (lf 16845889707) (lf 16845889707)) (node (lf 1040479) (lf 846754804398145544) (lf 1040479) (lf 1040479)) (node (lf 139105067245757) (lf 129755526299716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014166282395) (lf 9371720692151699734552) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 139650191573046) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047)) (lf 3244331)) (node (node (lf 3825541129) (lf 819747494782369820) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806735) (lf 8265096213702441074752) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 1062930883168108564) (lf 16980484325) (lf 16980484325)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 1116985074618007580) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 927831144039825438) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852204069) (lf 7379454321087469649950) (lf 7852204069) (lf 7852204069)) (node (lf 1728711) (lf 1044957719029415956) (lf 1728711) (lf 1728711)) (node (lf 139104664461525) (lf 1062939679261130788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954846693886673028) (lf 1080973874818842696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004373065187482) (lf 116559507521576) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826975) (lf 6567707497755597504520) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703836) (lf 8781713142954398154832) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 131954281152576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 97865930522636) (lf 1908841) (lf 1908841)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 16643981340) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 9150666034429723279432) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 1098968479770247204) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 109961766567966) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 1310803) (lf 6510288921) (lf 6510288921)) (node (lf 17114800375) (lf 127554489745446) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546503) (lf 1144046259834699888) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 8855364989270316662824) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 6567806576947399835656) (lf 1925349) (lf 1925349)) (lf 1148555359906676926)) (node (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 131955623329876) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 10738581518) (lf 136904835899561) (lf 136904835899561)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 1135012667535654940) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 9372081013107238862932) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 114359947362360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86871016292486) (lf 16644595832) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772715033) (lf 7600923336363444011038) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 14161362986) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 1062947375842525234) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87971199107220) (lf 1143997876691763224) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953567420) (lf 139649520484396) (lf 12953567420) (lf 12953567420)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 10847144912192706764834) (lf 8855392002071987912728) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663115) (lf 8265006136212335362102) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 87970862792724) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 11208351879) (lf 116559171977244) (lf 11208351879) (lf 11208351879)) (node (lf 7583834153) (lf 1117009263874179100) (lf 7583834153) (lf 7583834153)) (node (lf 1098999269653364932) (lf 122606285062156) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867123) (lf 9002758795676143108132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 1144021519950659638) (lf 10403094675) (lf 10403094675)) (node (lf 12819341467) (lf 9150539910550412492830) (lf 12819341467) (lf 12819341467)) (node (lf 8389369941) (lf 1099008065611399276) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 15972810808) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468620) (lf 9150341748868272947224) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15369576645) (lf 9372026947921477763116) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 6567779557548658819084) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 2751782921) (lf 819741997224149020) (lf 2751782921) (lf 2751782921)) (node (lf 15906611397) (lf 7822320312737077985344) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 8560054943508725055508) (lf 16175177963) (lf 16175177963)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 127554691580068) (lf 819749693805658140) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405666967695) (lf 9298239982621621616704) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291535) (lf 114359142055956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7379454317793297612932) (lf 1144003926154002462) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1387172460662915092) (lf 9297915704756752678942) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 2023647) (lf 14966489108) (lf 2023647) (lf 2023647)) (node (lf 1117027414004498644) (lf 1098981674178215972) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 138549740404776) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 8781316786604770230280) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9335178535360133824700) (lf 8781713156148537688168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 1062952875548573708) (lf 66527500509225) (lf 66527500509225)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 900819985864507420) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 9150539936938691559502) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 11141382182) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 131951999451166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 116009483042852) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 97867943788586) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 756688302966538264) (lf 1253401) (lf 1253401)) (node (lf 140200686117047) (lf 9298239969427482083368) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 8560090965708674318344) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 1351717) (lf 9371810764144247308312) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 131956428636256) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 936852086116188174) (lf 132506789159081) (lf 132506789159081)) (lf 3408201))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884109) (lf 1008916274136809500) (lf 130304812884109) (lf 130304812884109)) (node (lf 1745107) (lf 9372063014101892137072) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587536) (lf 1540256) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 113260302033030) (lf 17046986878) (lf 113260302033030) (lf 113260302033030)) (node (lf 4362543129) (lf 9150449838557864919070) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 14966734898) (lf 2056415) (lf 2056415)) (node (lf 16712122600) (lf 9003074055346641010738) (lf 16712122600) (lf 16712122600))) (node (node (lf 1269787) (lf 6715326495137909162008) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8855256905078282829868) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 78074720927756) (lf 7315693605) (lf 7315693605)) (lf 3375389)) (node (node (lf 127005875314855) (lf 9150593950447406153752) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415749) (lf 7822320307239519846454) (lf 14027415749) (lf 14027415749)) (node (lf 16846282987) (lf 1098966279941685268) (lf 16846282987) (lf 16846282987)) (lf 3490135))) (node (node (node (lf 1122313) (lf 138551552344092) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1117015860944044060) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1062972117002059788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 8707628904894762926116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 954870336271843392) (lf 1220629) (lf 1220629)) (node (lf 16845873331) (lf 9298167906335885885470) (lf 16845873331) (lf 16845873331)) (node (lf 1843421) (lf 5239505895649074839560) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 1044949475376562256) (lf 2072701) (lf 2072701))) (node (node (lf 10551960965571011592206) (lf 6715389545532692463640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14295801989) (lf 109963377180726) (lf 14295801989) (lf 14295801989)) (node (lf 7449927719) (lf 9002749775282748817420) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 57727112241161) (lf 954849988058529820) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298791108) (lf 9298059838636526469184) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906726061) (lf 801722101290909716) (lf 15906726061) (lf 15906726061)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 1342096881098178570) (lf 1144008871808172060) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8781650092566125297862) (lf 9372081002112122585152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 9003074038853966594068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885787659) (lf 819747502097350696) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 7379472335485979164702) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023575) (lf 122607493185586) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 114360215797796) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691241495) (lf 1135023667417153620) (lf 3691241495) (lf 3691241495)) (node (lf 138551351550124) (lf 9297978760649094119464) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714698912) (lf 87970057486344) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544902398014) (lf 130857722298476) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105563922088088) (lf 7822239225953552613400) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 127552744914956) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 1116992771199516700) (lf 7315234853) (lf 7315234853)) (node (lf 15101206735) (lf 9298276019115222040654) (lf 15101206735) (lf 15101206735)) (node (lf 7584211049) (lf 1044928582776586282) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887652997285959254020) (lf 14228676692) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653868811560468630) (lf 7379517371482252951582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 1044957720103157796) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968363702) (lf 12617859114) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560988180) (lf 864774695634042904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 105564659515436) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1098953083654176776) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 125905692598437) (lf 8855337958876459368472) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044945627757707400) (lf 136355548954736) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855486620552901755048) (lf 127552879132686) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 107212987154460) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674252) (lf 1144024264971190300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 1004384089891045384) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 1071984265401319528) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 122889) (lf 900827140072210486) (lf 122889) (lf 122889)) (node (lf 8120639513) (lf 8265042151815214858270) (lf 8120639513) (lf 8120639513)) (node (lf 2056395) (lf 1826872) (lf 2056395) (lf 2056395)) (node (lf 8389615731) (lf 134153036005432) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671579283) (lf 9150296712871999160344) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8559955859918876213260) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 8486322021408760414342) (lf 9298239960631389061144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713357) (lf 9298113876334496874550) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 738671706507608084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457))) (node (node (node (lf 4899151881) (lf 10603487262) (lf 4899151881) (lf 4899151881)) (node (lf 1089971177395601554) (lf 1135039055815114780) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 1004392886386851854) (lf 729111) (lf 729111)) (node (lf 8389566565) (lf 7674647265562168016932) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704458261) (lf 1080971125838446656) (lf 5704458261) (lf 5704458261)) (node (lf 12819259547) (lf 9372026940224896368670) (lf 12819259547) (lf 12819259547)) (node (lf 2072797) (lf 846753704886501384) (lf 2072797) (lf 2072797)) (node (lf 1711436586065756252) (lf 15973449838) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 86441664369572064459407374) (lf 8264916047727113371672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6912811079) (lf 131953610063926) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 765688906225369100) (lf 16577798375) (lf 16577798375)) (lf 3326247)) (node (node (lf 31338833158153) (lf 1134993975837704220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970471896088716) (lf 9150512907644345892928) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980517101) (lf 97866467393556) (lf 16980517101) (lf 16980517101)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 13825064988) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 8855392028460266979400) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 765702107344224292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403029131) (lf 13087637548) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 9297933719155262193694) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 127557510103144) (lf 8120901717) (lf 8120901717)) (node (lf 7986896951) (lf 134151425392676) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893319) (lf 1144037461594194016) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 9150449844055423057960) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645)) (lf 140204578889967)) (node (node (lf 123158188531864) (lf 9371765728147973521432) (lf 123158188531864) (lf 123158188531864)) (node (lf 99135754527527676485877768) (lf 136353267253326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 8781316789903305113614) (lf 136904835915945) (lf 136904835915945)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 139651063988259) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 954868679756480540) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 9298239993616737894484) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194641) (lf 936846589766008882) (lf 7584194641) (lf 7584194641))) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 9150404802561591132190) (lf 8120639543) (lf 8120639543)) (node (lf 1007643) (lf 122606687027238) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164280) (lf 9003074050948594499626) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84122774184073) (lf 1008889885857382424) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592313) (lf 123156845821996) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 1026913085091496068) (lf 8855364980474223640600) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7181295691) (lf 139654620758136) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 738678309751390228) (lf 7449976939) (lf 7449976939)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 100066497314844) (lf 10134560903) (lf 10134560903)) (node (lf 532525) (lf 1135020364117164060) (lf 532525) (lf 532525)) (node (lf 102762974726248130400632852) (lf 122604673761288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 15973220462) (lf 16577880243) (lf 16577880243))) (node (node (lf 663565) (lf 1116992774085738550) (lf 663565) (lf 663565)) (node (lf 66524279021593) (lf 9371846796239801221150) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1540191) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 13959299128) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269899) (lf 6715371531134182948888) (lf 1269899) (lf 1269899)) (node (lf 11953940559313576148996) (lf 8265096202707324796972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 765699906978791436) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 31338833174565) (lf 9372080980121890029592) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027366541) (lf 9298276005921082507318) (lf 14027366541) (lf 14027366541)) (node (lf 13429734148749317144620) (lf 9002749779680795328532) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 819744752982736926) (lf 92919001325703) (lf 92919001325703)) (node (lf 3422855189) (lf 1144052852273938460) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 116009215361044) (lf 974919) (lf 974919)) (node (lf 139104664576213) (lf 103365099323428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 1144019869408149568) (lf 117108257235077) (lf 117108257235077)) (node (lf 12013887643) (lf 9150359772062875484200) (lf 12013887643) (lf 12013887643)) (node (lf 778271) (lf 8781289765007005958152) (lf 778271) (lf 778271)) (node (lf 139105067180221) (lf 134153572876356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357582479) (lf 100065759117336) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 109964048269376) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (lf 3326251)) (node (node (lf 7046897705) (lf 864783491727163420) (lf 7046897705) (lf 7046897705)) (node (lf 61028197556295) (lf 8855392024062220468288) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 1098959680723943444) (lf 139104127590573) (lf 139104127590573)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 1134999473395925020) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 9150593972437638709312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574827) (lf 8707745989688981749780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 756688309476966532) (lf 954870333990141982) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7852204053) (lf 8264898036627138740254) (lf 7852204053) (lf 7852204053)) (node (lf 2023635) (lf 1062965520469164052) (lf 2023635) (lf 2023635)) (node (lf 9298276040563618513108) (lf 1098968476816965668) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116558232961156) (lf 1135017070347386952) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126004373065121946) (lf 123156577386536) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1843297) (lf 666607515399782408) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 129756331606096) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140627843104910) (lf 123155503644696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1062926485121597452) (lf 66528037642313) (lf 66528037642313)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 16912449564) (lf 3020251173) (lf 3020251173)) (node (lf 6510223439) (lf 9372026963314640552008) (lf 6510223439) (lf 6510223439)) (node (lf 1144046262788374734) (lf 11007164452) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 113260301500446) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 1826976) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 129753513033766) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 1135043456478969976) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 846770197561163784) (lf 1990885) (lf 1990885)) (lf 1148553160883421374)) (node (node (lf 1368227) (lf 8855301930079440338968) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 136353669906516) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 846770197963816974) (lf 128108474212521) (lf 128108474212521)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 900809545872900120) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1144019866924613660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670280) (lf 9298276029010826690656) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 134151156957240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927828394254614662) (lf 16912769148) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136297) (lf 7822284265248361283614) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 14966669354) (lf 2056413) (lf 2056413)) (node (lf 136905708437736) (lf 1098976173398360114) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 84122707067016) (lf 6198817661073102192664) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115624304800) (lf 7379517379178834346028) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 720654015100207116) (lf 7047258149) (lf 7047258149)) (lf 3473689)) (node (node (lf 10847144904496058220550) (lf 9150539907251877609496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 9150449851752004452406) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1044923084413141012) (lf 16846266603) (lf 16846266603)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 116561319460892) (lf 13355835527) (lf 13355835527)) (node (lf 925737) (lf 1135023662652096540) (lf 925737) (lf 925737)) (node (lf 990909030104334484) (lf 1004392886252634124) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415253) (lf 91270471270436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 16845889725) (lf 9298113863140357341214) (lf 16845889725) (lf 16845889725)) (node (lf 6241820701) (lf 15839518828) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 16375513144) (lf 2089211) (lf 2089211))) (node (node (lf 10478164980977407000588) (lf 9297915701458217795608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495621) (lf 9298276000423524368428) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 738667308461096972) (lf 7449944167) (lf 7449944167)) (lf 3227941)) (node (node (lf 7046766631) (lf 864777994168942620) (lf 7046766631) (lf 7046766631)) (node (lf 14832672909) (lf 8265042170506912530496) (lf 14832672909) (lf 14832672909)) (node (lf 132507057873069) (lf 8707628896098669903892) (lf 132507057873069) (lf 132507057873069)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 127554691580040) (lf 900814488306286620) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717255) (lf 9372026958916594040896) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503584177088541573222) (lf 8707908119275567382548) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 900812294652502150) (lf 1144021518340046878) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1499191) (lf 9371702681051725103134) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 116009483894820) (lf 1826967) (lf 1826967)) (node (lf 1135041812513980628) (lf 12617809956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677910023) (lf 1080980466318344227) (lf 1677910023) (lf 1677910023)) (node (lf 16980123837) (lf 139649252048936) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 9002677715489687502856) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139544861982818492) (lf 129757942218856) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 1071960074803331084) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277113))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 927841584031383580) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965257) (lf 9298113889528636407886) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 93469226237994) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946263563) (lf 13087801408) (lf 1946263563) (lf 1946263563)) (node (lf 1107989974220161174) (lf 136350046027806) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 122606552809508) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 1062942977796014122) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 774702701744455704) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117023) (lf 9298275998224501112872) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 8781451894593591590920) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 3020234789) (lf 7600959361861928157208) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035209) (lf 136354475212896) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 1062952875682791438) (lf 136904835670185) (lf 136904835670185)) (lf 3424585))) (node (node (node (lf 1105927) (lf 1080971123154092056) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 1080973869248479260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 132507124990160) (lf 13154648132) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1006739465) (lf 17046683715) (lf 1006739465) (lf 1006739465)) (node (lf 8120705081) (lf 9298023791147809767454) (lf 8120705081) (lf 8120705081)) (node (lf 1826971) (lf 14966816824) (lf 1826971) (lf 1826971)) (node (lf 16712106216) (lf 129754318340146) (lf 16712106216) (lf 16712106216))) (node (node (lf 2080612379) (lf 7822131139562495524888) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 9150404810258172526636) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 6051198665889813790732) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 819747502366670982) (lf 9298167903037351002136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15906513099) (lf 7822347328837284118582) (lf 15906513099) (lf 15906513099)) (node (lf 16040943819) (lf 10738630676) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 1677795335) (lf 139651063988252) (lf 1677795335) (lf 1677795335)) (node (lf 12282388627) (lf 1135030259721961500) (lf 12282388627) (lf 12282388627)) (node (lf 729171) (lf 14161117196) (lf 729171) (lf 729171)) (node (lf 8389599349) (lf 9002776810074652622884) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 1008913531800387648) (lf 1946329107) (lf 1946329107)) (node (lf 12684976283) (lf 9371954882630858309662) (lf 12684976283) (lf 12684976283)) (node (lf 16980386013) (lf 5460866824533992112136) (lf 16980386013) (lf 16980386013)) (node (lf 68727732084845) (lf 13960183888) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960982613777399830) (lf 7379472332187444281368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 113261912113206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631)) (lf 3211559)) (node (node (lf 3825541157) (lf 1008893184392282140) (lf 3825541157) (lf 3825541157)) (node (lf 990906280788394124) (lf 9371846814931498893376) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104396091621) (lf 7674647256766074994708) (lf 139104396091621) (lf 139104396091621)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 1342130966025822242) (lf 12214255644) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8191291231262545068174) (lf 9150512912042392404040) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 129752305074196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2885804043) (lf 1080956277062393896) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508519) (lf 7600833264370896437278) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568218308758) (lf 14161281080) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8121147495) (lf 127554355527716) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175943) (lf 1144030866671910996) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 7822284270745919422504) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 10738532360) (lf 123709958095008) (lf 123709958095008)) (node (lf 14093884496544365527102) (lf 134156257230956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123156108132504) (lf 8264961083723387158552) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 139651399532616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 129751768203276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 1135007169977434140) (lf 7315234829) (lf 7315234829)) (node (lf 16174948559) (lf 9150593983432754987092) (lf 16174948559) (lf 16174948559)) (node (lf 7584211025) (lf 1062942981286101034) (lf 7584211025) (lf 7584211025))) (node (node (lf 11610988683) (lf 15033720928) (lf 11610988683) (lf 11610988683)) (node (lf 4362543159) (lf 7600878300367170224158) (lf 4362543159) (lf 4362543159)) (node (lf 679963) (lf 1062972118612672548) (lf 679963) (lf 679963)) (node (lf 2039929) (lf 107763548586026) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988168) (lf 900803493189877784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551833759) (lf 109962706092076) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 9127264264) (lf 1925315) (lf 1925315)) (lf 3326217)) (node (node (lf 774711505958748292) (lf 9150485864056349065240) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1044949476249747592) (lf 138554572243056) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150634525732254580904) (lf 129751902421006) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440975))) (node (node (node (lf 2617434119) (lf 107213658325020) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 954876376337989660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 116009215262728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 15570567272) (lf 16577896691) (lf 16577896691))) (node (node (lf 663567) (lf 954870335600754742) (lf 663567) (lf 663567)) (node (lf 35737953443865) (lf 8855337962174994251806) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 127558315638888) (lf 1663131) (lf 1663131)) (node (lf 8389615723) (lf 1540152) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671579275) (lf 9297870665461944008728) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 8707529812508821061644) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 1035927981061849222) (lf 9372026936926361485336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463885) (lf 9150593966940080570422) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 846766899831537684) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 4899282953) (lf 10940039198) (lf 4899282953) (lf 4899282953)) (node (lf 3825623077) (lf 1144046255204073500) (lf 3825623077) (lf 3825623077)) (node (lf 680007) (lf 122605076414478) (lf 680007) (lf 680007)) (node (lf 8389566549) (lf 8707664933691781955620) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946329093) (lf 1116999922857476160) (lf 1946329093) (lf 1946329093)) (node (lf 16845889715) (lf 9298275992726942973982) (lf 16845889715) (lf 16845889715)) (node (lf 794719) (lf 76974940848136) (lf 794719) (lf 794719)) (node (lf 1711436586065690716) (lf 16376103028) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88521357615255) (lf 9150359763266782461976) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528711) (lf 136351656640566) (lf 4899528711) (lf 4899528711)) (node (lf 15638257863) (lf 846770197829599244) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 57728185999397) (lf 1144001175226662940) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472298741900) (lf 9298086860234290741312) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104396091565) (lf 103364025581588) (lf 139104396091565) (lf 139104396091565)) (lf 3195245)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 14227767324) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 9150539933640156676168) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 90170691354660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476770955) (lf 1008913530458210348) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 9371720695450234617886) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 129756533358700) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 1044926379994841126) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 1144037463741677664) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672799) (lf 9298023796645367906344) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 747672308692598792) (lf 876647) (lf 876647)) (lf 140204310388927)) (node (node (lf 303139) (lf 7379562404179991855128) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 138552290541646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 81373390077966) (lf 128108608430249) (lf 128108608430249)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 107212584484888) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 1008911876090232860) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206729) (lf 9372026969911710318676) (lf 15101206729) (lf 15101206729)) (node (lf 7584161873) (lf 11946688562) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301854223) (lf 16643981347) (lf 5301854223) (lf 5301854223)) (node (lf 35737953558569) (lf 9297978755151535980574) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 122608164323366) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466033208) (lf 129753781469226) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88520954929289) (lf 1080947480969052184) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028280) (lf 131952938975276) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 114358336749576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453)) (node (node (lf 1026915284114751620) (lf 9150512885654113337368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214667) (lf 139654889193596) (lf 5302214667) (lf 5302214667)) (node (lf 7315742795) (lf 747685509006147604) (lf 7315742795) (lf 7315742795)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 107214597963804) (lf 11208302727) (lf 11208302727)) (node (lf 7583834157) (lf 1144027563506122780) (lf 7583834157) (lf 7583834157)) (node (lf 121510330671253) (lf 122608164077576) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 16375873652) (lf 16846315699) (lf 16846315699))) (node (node (lf 663561) (lf 1135007172595253302) (lf 663561) (lf 663561)) (node (lf 94300641436780481776779288) (lf 9150512888952648220702) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6510321749) (lf 1827004) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 15570108472) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279038238836817932) (lf 7084306412609045069848) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 8855392013067104190508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1062937482385784844) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 22542605918217) (lf 756691601501437980) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611409) (lf 9372062982216054931510) (lf 15906611409) (lf 15906611409)) (node (lf 13429788191944845590572) (lf 90169885884436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 878301993499017246) (lf 110511187370119) (lf 110511187370119)) (node (lf 7852154917) (lf 92369580261406) (lf 7852154917) (lf 7852154917)) (node (lf 581655) (lf 122606285127700) (lf 581655) (lf 581655)) (node (lf 139104933028069) (lf 855774093315080228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83572884127876) (lf 1144021520621748288) (lf 83572884127876) (lf 83572884127876)) (node (lf 16845791403) (lf 100066832859176) (lf 16845791403) (lf 16845791403)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 8707908152260916215888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014166282391) (lf 105563317338136) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 113262583201856) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 7231925394598193938444) (lf 16577781927) (lf 16577781927)) (lf 3178801)) (node (node (lf 7046766601) (lf 954855485616750620) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465414) (lf 9150539929242110165056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 9932570644) (lf 15906676909) (lf 15906676909)) (lf 3162479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 1144006672784883740) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967755) (lf 9298167925027583557696) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 9002893894868871446548) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 900803497552822404) (lf 1008895937332641822) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852040213) (lf 8855193846986918133790) (lf 7852040213) (lf 7852040213)) (node (lf 1728663) (lf 1062972117538930708) (lf 1728663) (lf 1728663)) (node (lf 1135043461982863588) (lf 11006312484) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 116558434312324) (lf 1144024267454660680) (lf 116558434312324) (lf 116558434312324)) (node (lf 1126003272882405530) (lf 131952670539816) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 12986944728738600517712) (lf 7674512142180183867400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 130855843250256) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140627843072142) (lf 131951596797976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 138551351017536) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 9395699724) (lf 66528037642281) (lf 66528037642281)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 3020251149) (lf 17046683676) (lf 3020251149) (lf 3020251149)) (node (lf 7583965263) (lf 9298276015816687157320) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788341966) (lf 765703206855852070) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13624500363) (lf 12885426211) (lf 13624500363) (lf 13624500363)) (node (lf 135802505322663) (lf 116558836432926) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 1004393987374891044) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 134151559610406) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 1144052856904466556) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 801715504221143048) (lf 1876163) (lf 1876163)) (lf 9408965512754617893054)) (node (node (lf 1400995) (lf 9150449835259330035736) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 138552693194836) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 93468018163726) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 927851479636181020) (lf 130304812884133) (lf 130304812884133)) (node (lf 696403) (lf 9372081019704308629600) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 1310776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113259295359110) (lf 16913031292) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136281) (lf 8265006123018195828766) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 1062965522482430002) (lf 1810587) (lf 1810587)) (node (lf 16712122612) (lf 11945836594) (lf 16712122612) (lf 16712122612))) (node (node (lf 87971199107208) (lf 6346391613663047041048) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953567392) (lf 7600878308063751618604) (lf 12953567392) (lf 12953567392)) (node (lf 7852630117) (lf 846754804666581004) (lf 7852630117) (lf 7852630117)) (lf 3490073)) (node (node (lf 88859811120682653817520134) (lf 9298113859841822457880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 9298023804341949300790) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1062937482922655764) (lf 15906726091) (lf 15906726091)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 123158389325852) (lf 11208417415) (lf 11208417415)) (node (lf 925761) (lf 1144030862041055260) (lf 925761) (lf 925761)) (node (lf 1098999269653364884) (lf 1004396184787566604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566579) (lf 6567806592340562624548) (lf 8389566579) (lf 8389566579))) (node (node (lf 10403111059) (lf 927847081589604387) (lf 10403111059) (lf 10403111059)) (node (lf 12685041835) (lf 9371900839435329765406) (lf 12685041835) (lf 12685041835)) (node (lf 8389369885) (lf 16376291444) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 12752224318) (lf 2056435) (lf 2056435))) (node (node (lf 1279072873654419468) (lf 9371702677753190219800) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377215173) (lf 9372062976718496792620) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 846766899294666764) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 31338833174537) (lf 900806791724777500) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 8855337980866691924032) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 9002776801278559600660) (lf 16980484331) (lf 16980484331)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 127554691563656) (lf 1080958476085461020) (lf 127554691563656) (lf 127554691563656)) (node (lf 113813078204559) (lf 9298276011418640646208) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666995278) (lf 9003056024455457079316) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 900812294652502148) (lf 11275624488) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772796967) (lf 94568603549726) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 122606553661476) (lf 2023623) (lf 2023623)) (node (lf 1135043461982748884) (lf 104464611000356) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3691192343) (lf 1080980466318344259) (lf 3691192343) (lf 3691192343)) (node (lf 16980091053) (lf 7084369471799921393704) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 81372987424776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 130857453863016) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 7084369463003828371480) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745221) (lf 131954818023496) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820840) (lf 12617613324) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244351))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 954863182198259740) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096337) (lf 9371900865823608832078) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 103365502828586) (lf 7584211053) (lf 7584211053))) (node (node (lf 1946263557) (lf 13423370312) (lf 1946263557) (lf 1946263557)) (node (lf 1107986125593821334) (lf 138549069316126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 116011094540324) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 11408965674) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428896601853558792) (lf 10200776728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819292319) (lf 9372062974519473537064) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 9002812823478508863496) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 7822320290746845429784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747652) (lf 138553498501216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579048063176) (lf 12617629710) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 1135014318682636312) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674276) (lf 1117002666804314140) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1990867) (lf 9372081032898448162936) (lf 1990867) (lf 1990867)) (node (lf 132507124957392) (lf 13959954512) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 122893) (lf 17047249022) (lf 122893) (lf 122893)) (node (lf 3825541145) (lf 9371810767442782191646) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 127558314950712) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 130853829984306) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 8264852997332330070040) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 8855337969871575646252) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 6272559594774731063308) (lf 6778560549) (lf 6778560549)) (lf 3440925)) (node (node (lf 1035927981128999074) (lf 9371954879332323426328) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14027415693) (lf 9371873831031705026614) (lf 14027415693) (lf 14027415693)) (node (lf 16040943787) (lf 6272631656766815633428) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 1677795333) (lf 774708756708950046) (lf 1677795333) (lf 1677795333)) (node (lf 16308953267) (lf 1144037459110920220) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 14966423564) (lf 729159) (lf 729159)) (node (lf 8121131093) (lf 93469494558756) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946361877) (lf 1080969471201902627) (lf 1946361877) (lf 1946361877)) (node (lf 16845873323) (lf 9150666011339979096094) (lf 16845873323) (lf 16845873323)) (node (lf 1810645) (lf 720652915320127496) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347548) (lf 15570796648) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 7600833261072361553944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 116560447045686) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663)) (lf 3227943)) (node (node (lf 2751766537) (lf 1080950779503951900) (lf 2751766537) (lf 2751766537)) (node (lf 1062963874826322060) (lf 8265069192104676802624) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177957) (lf 8707664924895688933396) (lf 16175177957) (lf 16175177957)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 10994736873683535806474) (lf 12885426204) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 9298086864632337252424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 130851816718356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5033517067) (lf 1080971124227833896) (lf 5033517067) (lf 5033517067)) (node (lf 34638307680295) (lf 8855211861385427648542) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 14966587448) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 9003074047650059616292) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 1080987068958376032) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211743) (lf 8265006128515753967656) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709957996704) (lf 6125057697579801018376) (lf 123709957996704) (lf 123709957996704)) (node (lf 14093884494345342271550) (lf 134156391448686) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1008911880453079192) (lf 9150404799263056248856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135164195684672269221896) (lf 116562057658446) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 130851279847436) (lf 136905372803303) (lf 136905372803303)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 107214597963811) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 900825483422728220) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 9298167936022699835476) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 1098971778305130538) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988677) (lf 15033983072) (lf 11610988677) (lf 11610988677)) (node (lf 3825655849) (lf 7822239229252087496734) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 14161313828) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 114360618450986) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560971784) (lf 927825091356753944) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1144019871287656606) (lf 113261241024556) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 936852085713534984) (lf 1925283) (lf 1925283)) (lf 3178765)) (node (node (lf 1026915284316102818) (lf 9371846792941266337816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1044949476249731208) (lf 139654083887216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579047833768) (lf 130851414065166) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 1335324) (lf 4765048839) (lf 4765048839)) (node (lf 4362444841) (lf 1008919572671741980) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632900) (lf 1004392885984198664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 1071986464424575084) (lf 16846332147) (lf 16846332147))) (node (node (lf 106505) (lf 1008906383028650038) (lf 106505) (lf 106505)) (node (lf 66524816023593) (lf 9150485867354883948574) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056347) (lf 1540179) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 12751192120) (lf 8523833459) (lf 8523833459))) (node (node (lf 1302683) (lf 9371657641756916432920) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 9150512896649229615148) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241445) (lf 81373255860236) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 1384489) (lf 9298275989428408090648) (lf 1384489) (lf 1384489)) (node (lf 14832771269) (lf 9298167919530025418806) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930661) (lf 7674584206371291693076) (lf 68727060930661) (lf 68727060930661)) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 10603749406) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825623061) (lf 1135043453861691420) (lf 3825623061) (lf 3825623061)) (node (lf 974931) (lf 1044957718626762766) (lf 974931) (lf 974931)) (node (lf 139104933028083) (lf 9002812838871671652388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704491029) (lf 1135012670153392192) (lf 5704491029) (lf 5704491029)) (node (lf 12819194011) (lf 9372080983420424912926) (lf 12819194011) (lf 12819194011)) (node (lf 778319) (lf 720654014831771656) (lf 778319) (lf 778319)) (node (lf 1711436585663037532) (lf 127556503011396) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88521357615247) (lf 9297933715856727310360) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912860231) (lf 138550679928886) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 8707628891700623392780) (lf 15638257831) (lf 15638257831)) (lf 3195179)) (node (node (lf 57727112224777) (lf 11274616860) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9371873836529263165504) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 936830091722686484) (lf 16175177901) (lf 16175177901)) (lf 3244397)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 15033171996) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434569) (lf 9298113886230101524552) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 936838893184614436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 134154579869812) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 11140530214) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 1135039060579942512) (lf 10671546515) (lf 10671546515)) (node (lf 1432179870104207390) (lf 9371810772940340330536) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 106994141370981130044981282) (lf 8560036922513145774088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555360443678942)) (node (node (lf 319523) (lf 7600923333064909127704) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 139651802185806) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 765699907113009166) (lf 136905372803301) (lf 136905372803301)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 1080969471201902620) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948553) (lf 9298276022413756923988) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 12617777208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955787) (lf 16644333688) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558553) (lf 9371765731446508404766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 122608164356138) (lf 1827037) (lf 1827037)) (node (lf 13872496543862660726840) (lf 134151828045866) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88520954912905) (lf 1116976278524887064) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691421857) (lf 136350985551916) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 127552476479496) (lf 1876069) (lf 1876069)) (lf 3375385)) (node (node (lf 1368103) (lf 9371873814539030609944) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 7379562420672666271798) (lf 1695947) (lf 1695947)) (node (lf 7315742763) (lf 765699907515662356) (lf 7315742763) (lf 7315742763)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 107215269134364) (lf 13355786375) (lf 13355786375)) (node (lf 925741) (lf 1008922871206674460) (lf 925741) (lf 925741)) (node (lf 134705007206549) (lf 855758701561626632) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 747687701855387684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 1135014320695902262) (lf 1204243) (lf 1204243)) (node (lf 12819341491) (lf 9298086841542593069086) (lf 12819341491) (lf 12819341491)) (node (lf 8389402717) (lf 1062965523690389572) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1099008059235991608) (lf 2072827) (lf 2072827))) (node (node (lf 10478164980977407000588) (lf 8264898033328603856920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 9150666019036560490540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 10738565132) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 57727112241189) (lf 774706000279355420) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832771213) (lf 9372080996614564446262) (lf 14832771213) (lf 14832771213)) (node (lf 13429788193594314358828) (lf 765693304271880212) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539297))) (node (node (node (lf 110512261111943) (lf 900809546275553310) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852154901) (lf 6715371534432717832222) (lf 7852154901) (lf 7852154901)) (node (lf 974871) (lf 1004410478975811604) (lf 974871) (lf 974871)) (node (lf 139104933028053) (lf 936838887815708708) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954846693886673028) (lf 954873085252239432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295240175770) (lf 105564391079976) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827023) (lf 720657313366704136) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 8781695128555888640080) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282383) (lf 109961363914776) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 116561118134336) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 8560090967907697573900) (lf 15503777959) (lf 15503777959)) (lf 3211569)) (node (node (lf 57728185999369) (lf 1008898681950502940) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 9298113881832055013440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484269) (lf 1098981673104474132) (lf 16980484269) (lf 16980484269)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a84cc6d12071425e27584410a2142562cf908d0a7941fe186907ea12703bc0b0509188fa04c2847c073026142362f086dd0e05404e2ab81b69fcb05847f29012905305847f28828a06b140c81a50818da24204791505f893e10ac2845035864a3cb2233c4f108cd1f6e27090348eab1e4c3cc882b0fba1d543ed905f02d93f062258fc0a11740d408587df02da1d7e3ce875e8f1720443c5508989c2128c81a8133210f1f5c842c8110e85420e35286a10a79420679a90389fe33fc40b6507f8dbe1c1a83ec4810e7e20ac3e2507b8f261e6441587dd0eaa1f6c0b684af0a1540be18c902f207d416682c8754a0f31b8c370853ca0ef113c370865ea0eb140437283330e4d41ce22584ef08cd41c62258466a0df0d84231506d89be13d43e9881d0a1a18ec37a506b8aa21802834c44b08c5419e3ee87daa0cb0584831c74d0e8141860a6810b1fd205b2047cf39026502360468009011d40162cf9004a0bf11cc285505d81e2402e223900aa0b7184430a853ca0ab13e482a505990561f4a809c4f92025415e34886caa0ab142c3e9882b20271d544149012a02b139c80a503389fa40ca829c7dd0ea2058280cc49d088e4062828cf27209f0cf4826c7db0fba1e6281ec4dd2079412e2d386caa0931f4c823c82b10514116066815ea0871b7c820c4f30be61c2281fc4f90d3e0c64389503d81e6407281dc0f7203d40e627c869f063a1c4a81bc32f024a3cb280ac31b202940868108750a06b128c285503389d21452818c713205f20a44158793067940b618d84fb09be3fb480d881f08e220843ea850aa0571a7c18c901a9ff313f47fc502986f20ed27a3cf470de5409e410881ea04b208c3df845aa0471f04810c7dd104a1bca3dfc8110f7d407e272901d888e125c22d8f4d1e4d406e27c86d11fda1c4c40f88211059406622d8133202f1ef44108740a02b13e43688fed103e20843ab882d202705b423f8712a0231b94351900f8a020c9c390500d8f7a20843ab500b88b61efc408874f02c140262b8871ea00f1bcc2858f479e8e207a802c6a30a02165c29e86e30c221c7a801c11d0285400622586810b9614f27ffc6610de53ff633b867d0a791d763ee875c9ff73d240b0474d90421d327fcc4ed0a293fde35e8ff58fb61f7440a4ff3862e17ec7f8c33d0eaa20ac3c94fef823a1abc1564fed8da21bca7f5c14d0bf63fa60b08fe78eaa3f96415874a9fc704647964fe1879213620d7c037035d3f7e277836108c93f7616c84a9026915fe04e8f688afb15fc2be84949fb7173c3104fd98dca3f5e35787209fab20543a3c7dd0e8d3f4e04e80b89fa3157c230868e9f9f15442d84fcd8aa616c27d0c5771f413f2e07889689f93157c3434fc78b82085a7e2c06109293f0e2b88620842f025410b4fc189d2119a7dfc5ad0d913ef6051822086bf0d341af4fbb87ea1d823d2c7d10f493ee63b587609f6f0f541f484d89f6b1bf41894fb381ca3ec602080fc9f5f0f9426c4fad86fa00927d5c34d08aa0d723fdc7630ff609a27d4c5530b653e9e024846102093e963be863904d11fb640487ec9f47056c0ac80249f43018c0ea473990361ce27cfc4f30e0d3e76415880a9f3714cc3104f998aba18027cbc8090fed15361a6854d08aa0d7a78ec1a31e390f8e1f183d109b13e5609a87338e661d22386c51f0fe620643f047058e0a13143864f9380d212527c8c5710b653e3e0d18043048a06d27c5c5bf03423e2a7c6c06303a11fee40d877e8e631cc43fd476b90321daa7c5c0931ece08627c4c1a30096158c0dd476f8fe6176a395c72b0edd1f9e28f87310fcd10461a88065082215e41c14f878b7e08522e3c5c50b8e13627c2c2691f071dac40c877c9f03049c1584f7f8346158432c81bd001a09ca7bec6590d0d1dde3b6881b0eed3dee2e482208e6f0fd439b4775869e012c2b1836c87eb20643ba43ef87ea130c1f74f7987860fc27bbc0b31eeb1fe439ec7d10e793dce39d8f7190121e8a7b7c1a30096158c0dc4f6d8fee1d9640487649ed71cdc3cf80b301ee0d7a3f1c72b0fc6147a7b4c5cf04413d9e2ed8f658eea20643f94f638342014c0e240cb90561d52064c0c90026032a7b0c6590d153c5e78b8f1095f701442b381c48b132bec2c48b509e2f3c543168f169ebf083410485570b5d1ebe32c85530d0916e640287ae8b6f16e429085b69ebb099c4c34f5b89fa3d6622584949eaf13f428a4f5589fa10cc1df84149ea7173c311471d8e3a18927a8c5cb0c3d3d3e37486e70a791736798818902ab055401245cb8b9a172c26c4f4d8faa165641087bc8b27165428c85929e97057c3df88110e9d3d263a68f4790421f527a1c4fd086e3d0c261851088f311fc23c87129e8b13fc1bc83bf086210527a1c37909fa10dc20a4f418dca1c8a79fc4fd087a13ac2884f3d8dbe1c2a313c3bf07d51896313852b0c493cee09a8f398eaa20ac39f4f378e263cd63ae87dd10653cce24a86b10a790c062e884d885ff0c0426b82fe9e63047c0a981889e5f154c2d74f29859a0cf22fcc5e70bf214f22fdc4fb029a3ca22f4c5e90bf614f2796c15703053cae25482c70d793ca618b8f229e4f13d424b84dd0a153c9679282cb05722f12792c9a7056a265a791c11302d93c8604d809f09b13c7e29b85231e3b011c0de4f1b81ca09ca78cc19d035d) (ReplayFast.packedGroup 6 0x202626e901c900f0b04826480189ce424a3ffc22f1f151ff627a905e8feb095c87841af8a9e06ba3f8c4e71fd91f7627a90a8842f067c10b41eb83d62bea3cec1a11f0d05be27d816e8383067c0e0450f89ea143a0e2c19f0389070e0cf81c28427068410942198342086210ac1a104290d6e1a6835a86bb0d341ae43ff89ee0ffa22dc44708b5115e22384568a1b13d4286471389f21c4a0b9c4fb02e505ae27d816a82e313ec0b8471589f21c52388c4f90e211c6627c8718880b13dc202440389ee100a1fec4f707f9100627b84008f0f1e743c3472f8fba1cba3a8c7dd0ea11ca640487288f43206c3d0476390361d8a3f2c81b0fe9194e40886528f8f20443e347e19022203a3e4c8210f9112f641584bc8f231e4440047cf8f221fc23d3c7910f4d1e363ff878c8a3f206428f47cd90321ff2329c8070ca5147e3f0851e8f971f9428f44bd8f9a12f23e4c7cf097912063e484808f8f1f1c240472f8f961202003c72f000d1ca63948006838f159c0cf81c68a0f13d42835159822605b627d816c8a1313d4284506f89de41ba8abc11903051c5e27c87169e571a5c795436789e20d9a804c5012011153601a854c9f4306947d04fc783423f1a7dec1a71f793e360d28f8c8aff069c2bf4f618ac23d827a0c5011e8106f60d181bc8377068c0dd436d869e0db232fc44f0cbd03a622880e8836f068c0db41b9834606e20dac1a30369074e0d281d283ab06940ea451389fa144a288c4fd0a2107460d281d0839f06940e741cd834a0732235c44b08d51196225846488d3112c234441589fe105228bc4fd0a2d0e0e1a883828443069c110441789fe105a209c4ff0825106627f84188e4f1404393471f8a021c7a391c5010e4509ce0d482729e3706a478d5155823a051a0c3c503030d060628181809e5b140c79641838a06060a0c2c50303091c8628087208e4b140439250e5865e43928a9c6d921e9433e19590cea0ef1aa483b4f318a063cc28a8c11702810d961b283eca12b1b1c36690f90d4242520c4c5030311453e1bd8494a29b05ac25c83fe9f2b3e543ef46c58b4e1b128a5d0bf0d7944ce26f86d10d2644ca1b3c44b0d060d9a804c6ad20113f5e36c8fd6a29313fc1bc84949cf70a141438e7aa28f0e9424a5145865e049415650258cea409287bc4fd09d610f42894f9789ea0b0c87b47a38bb63e5c3d1513b8cea44ea8a1c14d2101409622384e7204945063e08824a12f13f484b513f8aae16ca89ec11d0289409637980f720491f6e27a87daa19b12a427390cca277139c80550a582324292285c4f50a1544ce250913285570aac3795139a0ca04ba89bc18d206d3f8e27e818d1fc544d634986d109ce19b4899c81f0de544c640686b8a02713ec085816c9f3b068c80947b381d641c236ecf9d0f651b6e36e86db0a791eb640887aca25f421c097512d8bda44b23a1c74310221e5c19e47498e920e5c3ce87b08ea71e743a9512d8bc214f285cc4ed217144ae3a79085025d415682a8473225311c479b51278d4e1b2a0aac15302a9449616291238d2e1afa7ebc503066a3f5a22cc44708b1145627e81930a292d3e07890188b17161c2c58b4ea2430dc41cd511fa1962cc2805c0f72015447635186c68fa303dc0b0472d800e1f44396508b89c2053427d908a9ed3069c7b4511b8aa214f288cc10b0265445e341853c88cf112c233511582b60f0c26c511386362012888c0eb02c13c8e27d831d1e45432e28090ca8f831f743e0510f90561eca886caf904c22cca885c039017144262768f7b89fa063428a4137834e3dea097c13708e604ba883c6c520ee4012882c4bb095a0582881c133210a1e5a879c44b21e50a86239847105414406223849b01ee19bc272845aa0df112c8374fdf88963f7a87fc0450171413618c833c900b13d4854904d1e51200e4028802a1fb124c36350fb89e617cc38150f98d4a165c36250f7821e4222231c4f30e050d9e1b38462a1eb14043518720a1e719fc23350f184c62cf2856c49d215943be07881609fe313ec7f8481f8d7a0aae155881ea1db139c077909320c604ca79bc4f91e6d43ae16980ef0cda435e25490d6a1d312a4273844701e219ac22d90c5a18a1af2818c4f92061439e36890e2a19b111c07890cca1cb140c09281570311438e3369006a1c316141cd50df877e136286ec67b0a79436e35882b0a1b31284793866f1fed429e27a84df0da2429a3dec4e30f79435e0998fd50d79435607b84e50cde402a7ecc32309fa3f62155c82110190aa615484930555434e3a887dd10491ef63688693088e126c33587bca1a319b4379509da13a1ae279bcf3702d9433e35790b38a0242ca866c66b08b540de2819036a1970cc47ec50c989ce12a4335905ca18f102c06447bd88b61ef43e088210fba203441688250d721c4431686eea18b165440650c38d26406a803c4f50942137c803478990561e22860c80d0d7942fe823880a8f8b20ac3e28480a17b1aa4356853ca17712ec81c50b989fa110c288479b8f3a1e6a85bc8310f6f20143db50b581e219ac80c50b38db21c82858c073026942be24783b2a15b03c4099508189f60c7484050ab8cda1af2854c4a109c2142a853c7132092142a852c50306663cb2851c4a50b0a1afa283c49f0852141a850c44f09b1427e7908024a13b11ec1cd509b8d4e)) (q (ReplayFast.packedGroup 6 0x2a7433e8a99058e1a5c93390c48cfb13b433e496d92da053424e80f1168a03c4272906523e525b6085849d01e213b4272896d1e7e2d440399267202d25b6085814d093a03c42728b5522a625cc18a866102da403422d45d1831e17444b58947029a25dc84089791e7e25b44b7901112e925be21684fb0226111c24d866b0d2e161435c880b0196443c3e2816b23ae0dbc05d8f5512dd2d1e81386f28ba303c40c785d1168e2d6279ccf391e452d6654d927b15212d1e5a0872f821605347a590cd22c203348c545d1831e2d6424e84470ba22a6c54886d109d63cfc2888a9308662a5430383710e5d174624e80f1029a042c5a290811e461d6479f90850ba12d162758f3f0a222d1420d843300e64a545a34b59893a03c40c78b5796b22a642758f3f0a222d4420d843300e64a545ab4b59a0222a745aac4eb1e7e14445aa841b086601cc5ac929586e247a2949c97116714a4607782d310354a3e077928d8572206a302c72d0c094a2e02180b8a4ff028c0124f9f86460d0a4b9d153067e1b647cf4971966649fc504897112e63f2c0ca528581ee116a7e5c32916930c341a1497389ca3f2c4b98b4901e2043c94292758cc249d2944c5510d993f2e2728f270faa16549438fcb08b54a1e330928589e641fa003c7e700da001a93fcb3912d225c4504927f16754a0e2058444a5031b44812527f96821f6c3ea859523bd49f62ca91df1535181630287ca9f3317247cc527b858e430293cc0f109ca05347fdcffb0fb549de8e48402a4eb0ae480c41bf837e0832939c2b9026549c604e8220a4df42ec3e9526d86a61362935c4dd0a1149a630c8412a0b3416479352678cc241fa932cf350e2d19f636c86a322a61c7c19f911d0d961c2433e86770ae24952931c3bf07e549862b890789fab01cc2c28fd48dc71c84392911d0d961b8c370925f8ae2154c29e45d1826201cc5a940a78ba2029c110525d808606f292dc6930d79496629182208b3b16742d2853ca4af156492ac5c30a79494e3e587a506b549463728302a49f16b43654b5b817a05aa4b8d24f12e2128c5ad524f893a125c4b9524d8f4e1da2925c61d0c3614f2921c71f0e42180c18a924308053c8e0a68f22a49305340b6524787061252922c0f71c01490e3dc875f02dd4906344867501ee37fa91fc7c7105d47ee8fd816aa47b154c797923b8a5a1a1a91cc3151e5948de9108f490a1548d6833850aa467195c34352318236022284ac4f10cfe4252917c099017148b615d86bca4570de420952298bf2489e36d8702a44b01ec08d8140a4471f548bdc74d204e45ea910c14d02c1487e833850ca43b01ec08d8144a437485490cc4930285485e26a83f0a42b16a436552138b521b328c4d18908b5484603181d4a3af0dc48eb4627886a189a3b7c51f0edd483e35186caa41b4164284520b8db24826351871e8cbf09bc32f520789220512902c69f22fd480e2d1853ca13b1eb43f0909ca403124c0a351ff8f6e1f628fec119028d47ee23e83fea3f3181c8fbc403080211f425c816aa3eb017410551b989e217cc21f8fdf06c246e28f9c10f058e42b28f8c335030547be1b09088a3db15c431150c5a18a116a397c4f9021e1a7c39788330e2147ae1fe90b70e2147a608580bd0262479e842919aa3cb124c0c151e386e202f48f1919aa02f405c22d51e38f5a0e6a8f0c7ad072d42461ce839b08aa42428efc4e301e619d422d51dd89a60fca01fc03f010d476e35783350e4d476602c8086a3af02f441551d58666473a8e9c08723a3005407e51cf8dca1c828e6c6610d8d472e390871f062a180c0b8840123931edc3ad51c78db613628e2c6d10e21470e1698133238311fc35e51bf876646f624786caa37700fc01c83eea1ff026487f51b987d60fbc1e191b7808202e28dad1010cde43128d9c4b70e2146c625d8712a177032c82390bb1e4546be169866f01e6435a8d6c3c50c26104a8d5c4a905a644d28d4c5bb0a8216442ed87e50fd5469e36891a58d261c4285fd039217e3caa7ead1951faa448a8d1c1570311468601d8086a33f006c07e519d81463da28cdc7590f6a20aa8c7c31d231e40e28ccc47d072d465e34987128f6719843d95123858e448a8cac10f058e04d28c9c37107fd42763358585213946462ac86009f0f0f0426c4127824e3e1a8c7c8330eba05c28c5d18b0f753d2e27380f11e9643328c6c7d32317032c0b551898b2a1f542855187817610028c2c4590b2a1f5428450e186e243828c1c11f00494606349917f8da21c4a8bec157030145ee88286f2a29b16b48a683b2a2f3208c37951778b061b228bac6030d1f0efc20946898d1e149434450c1893a19ac271845b2032165423f90c0a2e712e41ff51718a123d3422d516f823e03a28b6c57b03a945ae2e58622a2d315143b28f18a2cf1b6439151658e5a1f2a8b1c6af0e41458625480f1219a405e80b81309f0307247c0515f809645762b181bca2b71d34400514d891e1b221cac6c906aa160c1ca50f18b5a0eda854c6a70d9142261bc83aea0f700ec01f8464a0c3049c82fc05f092941761b49068a09b0de41d8501d81d611a2805c4e90a21400602384689f0f04840124f6b8cf2400257dc34d1ed520ae27b914c90431394805481b89ea422240cc4f520f5204627d9060901f139482e475589ea1d522e6c5030b99) (ReplayFast.packedGroup 6 0x4d7e2b28590a6bb014c9aa535b80a607129acc5bf0ec24d5e1fa8214a6ab15ac0e2535389fe14043208624a6a317ac29e534f80a6159c0e2534d8b9e4d32935c49724d54d362bd8628a6971f3c3b953498af63e32667d349199e07c46564e8b85023a2a9a4c1ed03f632ca9a3c13b25654d160158f18a687152c9a08f6d9eda176a9a0c02f1e314cfe27984d88a33146428e85da9d83024c10c4e7f86e210741ff4e738322050a611c4a1093e308a6fbc4930e3e1c842bd82a503a937b632c82729baf375c6fb8e7f04f63b026ebcdd71bda0a047394dd784ea09dc6eb533d9b9a38941408e469c17382c74982811db54cee02d813b01154ce6278867f20d14cde30b837f08254cd627783bf086a17bc1b483eaa38f13cc8e35333893e107428440a181c6028401252fb893e4bea998c49f0a1d47fe03192fe9caf108c3038e570e2211c423d850923fe0ff272bc83110661edc83383fd08de1422729ce570c72394a997c2b917a934669978e811cc2079c68c532fa65e076c0f98d1ea65f34c40ee8e9c9a2f0e142d74b5f83e207940fe8d168b173a341188d8e8b132be42c5858916bd022e01d808aa65b002400a80fea65705dc05080c2a65315740dc5171892e45c2993c18b03054c962198510a64706447fc53218ac206da145c66f05154c7e02181b49e933c848db47879e92058a145d10101ee1f0c3c3828a9d2f39b41148e96a63b35b411a8e989d8b09d47124e7789e2068c98281bd0a46149c27886d9217a1a0c98e87029be337c411482251ce9399e00d81049be33aa41198e669bd73c8497380b89ba337ac6f88e77050a37426f8c283050237c26f5cec51bd60a1c738531da5d241a42ad8021004642f298dc55d036d4846020810482cf15ec908415d82ba12bc0b353198942142a98bc4f10bda1a0c381531588024c4e2558508a62303ac7ef530f81824c3605f8024a617198483753098ca2102c3245307808e11aa982c04700961192981c52f0a6a188a980c529001e14ec07e868720e14bfe0ea86ad0af61c9a97ec3150c063d02939c1130d2e128418e927324df49bc2854b45887e2d1297dc4df0a111d663ad87b70eb213ec05e83710f8e4be625883fea5ef12a40994fd589523f5297ac4b707f94bb627492eb0cb23c6c97652f38cb24bc62ac8686a5df13a4974d06925d241c2976c6870abe1192975d07120d20394974c04901f9499618e92651e4541f62be81d498bf13dc087869709520dc403992b718be41f21e3cf31078e06242e684d5070210521e3c491024610541e38024a5cf01040228464a5cb161478752e38f6e120294dc04325354b8604c80c6a5bf128c285500f8dca403a0c2c1570309416682c9158a5bb3cac7fa87daa5b714cc34552d98d3e429a8c4c4dd231145be926835a82a7054c8b752d7864a061296ac4f325a717fc38452d1821e365a40dc10f10354b3e0778e00a59b03dc6e652cb8cc2435a8dac49b23694b262fa8708a1ab126c86a527b821e49ea8c1c12323054b1e078849d029a023a962c49b094a26ba961c10f0216278a8f2cf57098e131419691e525830cb439052bf81de37328ebc4eb23ad4af60788dcc969f13940878b4ea57717d438252b98886145a95bc4a900e6465295ad27702e5023e089808f22b147a61b891e8a047408c22d4d79844a08c46bc52b381c204a2958c047255f15840de52a589424a92956c10b011e404a8f4c07323d14aae256850aa5531c5c953d0490a114a9624d84a913810e8e1d18494a54715d42b98494a543137422d49b1892e127424c89b0986b27142518c34a53f068411281aea53b3bd4764827d1d194a6e2ae824903794a660878132a52f2f4c572831d188545068a08feca52b0c745b750bf8da219b485f514b8cda1b448a58712a5271a4c34b899aa4fb002c110527b82162aea93ac0950425090e1218136a4b3027492c5273895e12b479b5221843a14f28ebc4410a25462e337866d138d35166a280d719ed4116217850ca0831384910500d862e044c40c833c92db13844b687dc9ecb020c8aa45d18ba22ce27a5c2b921d9365e077881a96c71cc42ed4b618bb62d2e7b2821892e303bc93945d18ba225a2397c5f30c4d174659989711412174484b818f152e21bc330872f16c213b483f472f90de19840a6872f16be426c88e8b4b21022d8a5b2c6a720952d66038812e96a71b7c5a9410789e617cc1f54101820e00340804b5788b61f0c3c3828896ab0c941a14b53861a41025a2c5f30ca12a6e33090fa952319ac35e49798b4e0eba4bbcf270faa165488049738aee07524b7c4e51e4e25b63ea874d244117462e88b388cfb09bc34645d196664a4c504867d0f7a1742438c6071b2d1ef61868f9e8cfb25a45998a09252617440c780f1093a19f427c887115361ef454c86a724fa1b2c3d5858309d63cfc2888a93083610cc0399121152921c608588710d2646ba438c14d093a17444378661213644ec5b2486f8216053424e80f109ca405c22d87bb0f86032c3a9904502d519f6599867d1fb22a7233ec10b029a127407884e50cfa1cbc79f8b5300e604c439f874101961d340b580cf02bd19f624e80f116ae2cca2e8c5d112d2063c33e886f152203c427684e5021e49d483f486f893a03c45a280f109ca0c74408467d893a03c427684e5031e25b443788711522))) (q (q (ReplayFast.packedGroup 6 0x50f2720c3371c81520e9559196a90302f45ce436986d211aa4feca6104c627f2a3fc0b102c551f62ec86f0a8f7018c061547984420c22a3bc4a128c951d61288f8907dd51ce24184d8a8e30d841db546f89d610cc289546d86d24f0a8f0d1e10fad51ae34484d3098a48cc1b4855907d551a61668e46a8cf12dc25590d0a8cb137c28553e18cda0b3419e87970fc247049f084af1fe1470623991c09f9311947e49070a8c7434c0b154619a2a07bc712545f84c227daa2dc49b0cde516aa2ec6d12061516e0a68820a8b31284160900ca8af1864a28514f8d62453aa2ac2671755514e1308b04a0f741ec0a254518d5e0cc4392544f823a020c0a24c378cda19bc61b544d886e1442a25cf4f09b151262c29122a88f19b45da4fad86a23eb2a22c25b1685510e1338bb4a07340e4406505ba0b61c7aa20c6612785408e0799022a87f0894746543d8d2e0b0435e543b8aa216baa1cc31b062e2f62a1bcbab04ba2ceaa1ac31b176150ce34190708bdb1a0c2f6870aa863010c9fd523b8a4248eaa17c5270a721a1aa16c5270a5e16c2359c52f0a721acc9ee542b8a4e14bc2d75429a54616baa13c2091f42083a9dec52f06a214d41a993bca84b4dd40a350c589364312a11c09928430164061541f808e06eaa0ec04727f9506e04c80c2a83347d403f820ea82f195434385210d6507360e681cf00ce15f2a0ac1d100ce0ab2a09c31d16e150460728302a81f0df403f83b2a81b148c2998686a81702f41ff54098216435e169869321ad1bbe36886eea2c70cac8b153e784164f9c10754078d5e1c92a02cee30c663b72377c6ef2301500e32c93e8a80319b49f753ff8cc245c28a5c2bb22954ff62ae81bc811f0c7404753fb8ac206ea8a5c69322954fe636c8708a7ef13fc1bc8f58a7eb0c9c7a04ff78cda3fda8fad1f5041d3fde3498ff6a7e71a246fd45e58bca14f28fad1f5010d4fc61938342a7df128428587d70fc242148e153ed817a490a916c69724594fae02e8088a7d3158434353e780ba075296dc52325b54f96337845aa7c741ec0a053e1867a3fc43ca84bb2073409c86847f58fea096c57c413386363fc425d9030811f043c099808f0e7e12ec8239038a7bf19b43378bfea7bb0d442268494a2a303e48a84e979d2e08cc1128eba81d3045c07453db83520694157486380b200e4044485b90c6219401246c190ba216c01246bb8d7611c436053d98d5e1aa41394ccf834a333a9a1c23726854656270926e92e3043c4b8518f8226463a760c2271d8145c626e91709d170a147454c35a54a30d2891c4a92245194e2549194889311243295015829a40529e3c501278d480e2af9202a68f1b4481f532589d64c92993c119264d37de0338df6a58b016c9a351f189524b128efc12523e106be24e91de833b06740d747278cb614cc29686230cba1c9a8c2c49709ba461281ac119206947960c791e4a7af13b428850b589ce42d2739c11d1ce54f561608ff2a7a7126c81253d18c0e4bd438a496f81ee25ba9e7c6d10636415281ac18b20694f3635686a920f2416c39153cb883a0dc41fe440d881a188a9e4c693103e3fb21d0c05f07420e0a812d13b0976409299fc1570a061b7c99f53c7889a0d443518494a78b19bc3368912a04719d481146ef905a409c37753c389d241a29e0c4eb1ead4efe1a785390a4e1a1c8344eff8276125277ecefd0c5e3bfa6edcdd11bf609d46ed53bd8c4210629ddc8bb1a33181c4674b5f96be34629dcc713276f11fc0b653b58b5208329d9c011003e02e29d8c2f709b14ebe13a93ad844a08cc75653ab8cc24ea624c8820a74f1b7c38453a58a0211341a893978d5e4e5a9d1c6df09b14e8621a8107869e0d4c083539f869e0d4c27985f307e54e766c282291ae549a61a9835124d125e61a7835112f14e6e26e878724d54e6622683510d4e4e5e08e8494a72b04941585393823212529c8c0f709ca3faa97bc2d925ed4e3e21c9088a71b13a4232520388c20db2407c59b24051bde24e880e8dc71a8c37146f18de212b437b538b89fe140c5479389817a2cda9c3c14d20a932fe270814d26d132c66588cbe98af333462b5385899212fc1d683ab07d9231646288c70a794e0e0d481a7060d090e04e8242a703174c29e41eb833e07aa658c22519614ca60219328a6ff155c660c043037131ae65c82251989319e6608c67045a31aa660c22b046e33029becc65195208bc65a537b998a08ac6374fb9846a3342666c577039d31a66348231196132f66378227198932ee7dc81c09967155c103803d037131de1028c7698c329dc4f98a6d14f649cc51a4c5798ae31840f78cb298af07c462b41d38af6074a656c3ad0111329e6568ca703da32ea656c1e103b232b23ffc5490ffd31de2bb805d03a531d62df821898af07f462b4c738c0e2e72628c57b039d07d60eb8c7518e607d40f98c7726e6314262ecc5d197a33329bccaa1017a2df29bbc5bb0bb54dae01d8088999f15dc9b54c5b999e316c66781d7195a07840fc8ca726e6315a62dc1d703b207b40f78cbb26e6316a9bac05d03a1335602e81cc997b078465e4c5d83ae33340fc81fb18ba33549b9c05d26e315dc0e8536f893e2f8a9b6c4fd0a0606629b5c1d1003214f29b4c6d120a94d9e0289354a6cb01742bd81d0a6c70a440e14095812a08629b0c5c10431) (ReplayFast.packedGroup 6 0x2a3c0ab82d90f2e0cf4403831516861b948ff80ef29ca2cc434b810f166604ac97b8733102e448c2c191af21d6082c59c8b411cee42ca8ffd2ff23fe048c0c450d7aaf62cfc5998191141225a48d58b4120fe042c33080ef21ad55ee599909b141219840a684eb2af63d5aabec753104e3fb2abdc1910ba225a4a9b8b4120431b44273902110014d8e0f09362a23f2cec59f911f151d55e68879047080155de271954aa94b03aca52557589de3f22a7fc6a50d4214f47fe94feaae71864905557188ca1a32ab7c1f126813a0674081e51cbd374e6e9827f1d093a2611982311b15359e6b38e88aadb15f4923556b86720b34792556981de2042999d10f01964cca844c4312111559e27886d90e05559670c8ee505023a6aab1c0e301f9558697380b70ba154be225952eaa6345249fb952f889e1a328d9c18d023245f223ac3310dc50fee23a83fb0f911006201840108f646ca38cc4b502e5101621291f70fa654bca98417182e205bc23e847f097212ec20290b70e3153663e994d88e3f1b9438f555f8eda1e841ad4afb8a922beaaaec39306b5556e11e93fca9ef53dc5f2842d18055566278867f20fd555e3519214a03711c480d55558b923ef2a64c0f12559447e25094c9168251dc33690e30fae1b443f08b43245a447aa64d4c912d255545a454c9a9922822aaad035151e0c8c1938b3124e62d0aaa9c4e10a1555462838b34aa9f0cac35791ceaa9b19ac8035415855214b43559414aa9703c44085525863654929edc11d0d4e4f6aa92d04701965492a6cc17102de11cca6c51f7a21e032c8fb53158eb64c543db846f080554c6286850f095654c2aa4c4df0a19551e18d9545884a47268b987d323914176340905caa8706a40d282a911414a8624b92a0a9e30564a78465f8d56197a848c4a7212137ae2258deaa6030084980509d893242728e1c4a923852bee0188afaa79f137c9e7475988421d627a5c10f1e95405e24e9016aa833dac8375313893e10ac05e9312aa7f0f042e9553d8cfe41baa9dc06b0b5a0ecaa9cc6590d1954de33f909aaa6b0c6c303951e8c3b140430e5533817a2e6a313c3bf0dbe4e0c2f984352a06189c385855f28953cde0898f36aa470c6c5d451c9817a1094a91850f095e12ac237816f2392502aa3dc0a328f554c62399494aa5f12bc2865495817a525420054738c3251caa96c31716e954aea32849f16a14c4e1b89312aa53167c3645527884a45caa92c16f02e212ec23c533188564cc2a91c4250a1a45cc3e9482b884a02f424f87fd06e21f4c989910f105554862128c30a01b0ad48064b479fe20cf425d8b470f29547e06590470e2a1c5c25d93b6a5571584346481986361e4c3cc8819208e419c9558478aa3b1b44a8dc2b5205d359e11a8d66aa3319d4a3e40d181a21432a8bc7d30a194b4e36f92d2aa2b155c78e45998b321b2a843d0870261544e2ac868c86d34abc1b481bcaa2309b4156550f8dce1ba44078f4f0d4a1b22a86c6d10de9352606b8d48aa1719847f6550988a2113c13953d18e2e11ec9e85507a0ce51928a6c06b2299541603895049e6f1a7c79b521f89be4264217921f1065541616181348f97199433887caaa071ba43099472aa03006400f835101861052a7fc59f0d9945ce88780cb017a05c40b7847d22e551ce27f83bf086a51cc34753e589424f92a7ec2d30576263aa41c4a1290549b6226926ca9f704fc10654f9884a2f82a7bc42b085e2f9aa7ac3f307de0efc22254f389be3fb2a78c26d01d153be1df8416a9db17fc38553e589ba4f92a75c5d90de942ae16690aaa9d30efc21a83f0a9cf096ca72c26115f1538e0358144a2670b4c3369132a9c316ac1d751ad889613fc1df8435266e46b286fc4ff21bd47ee21280bd221e032c25d84b723f50dae1b584648c4f13fc1df8435266e189c2f785e3214147e605e91f8a59703ac96554df8f421faa8fbc0bd23ed53763f1878e8fcf198c3f354db8cd61ae2915c3bf086248aa30ec3bf0c3a4282989c75b01961edc3e9931307fd512e27f9337214130be60c8fdf185d46b699a944a86c710d41df933709fe0de48d690a10bde0d8c31350a18a7a3d3c85054d9895e1422999c0bd23f54c563ad80cb0f6e1f4c98a4dd7883a375a8f0c41d23c24cca91bc4e1246d427e243811b213d535e15d8bc0a9ab0dfc24a54d38d7e1ae41428160a9a303c422d54cf81560572a66c00f004203f2a65c6d9262e4f32a64c10b2521531e330925aa79b4f3439053ef89ba03cc33793eea98b0b4c168895ca98738940ec8e2aa9834894232836b004952fe81894a7a94e0cf2a5ec0e5008e0412a5dc31b176d480e0249202a97310a428754b7841a08242d081bca907202ca418814a96b158c1b647918f221dcaa59c31b067952c691a8798a95f011c0da54ad82260c5c0b85111a22241c2a41d04720ce520aa55c69321b152a60d481a50565529e3ca874d220952963308fc0a947053407792aca94319ec32f536783c64d9aa4fc0f314390bfe0d481a705fd527625094650fae19b4a4dc7e1245952663ea874d2081156e2ad855920d1525e336922ca92b1ee43af816aa927418c88c549189de1362a47c7db22b61f52a46c52b0c01522e2ea823527393cee0858f3b02d5408e27190229f8b01947e2548980b20092548c49b1521521e24d94858cd6)) (q (ReplayFast.packedGroup 6 0x13c3d287ef1ab6164a027c02d2ab900a6111962f1c361754b1196210086367c6888dbf005238c4a5a83e506d100a601481d7044658bc70d85d52c465884021854d0f4e1cd4716812d009e0e4c7198e278aae49722a6c2232c5e386c2ea96232c42010c957854d1c6d367eb178e1b0baa088c01e8cb31c661504b1196210c724abc71b963503ae08047138e2d0ace1adc2c787e90ed64d6c6cf5635844658ce01e81b48027004c05c56318072566405c534b8ace014c9a5404f80f2013c6cfd22f1b3d58be1168e38ac5b088c2b0925d2c465882b15c567269558a6299868c9ab71adc7164d59ac52356c1128d58ac5308c41138e1aac4f537c2c9562584020522b11c235044e38d2b10cd5d0452356ab0fc0b11b0d205e40b90b0a18303c48604d978596365aa8fcf6f08d14c1e18d951e8eb702c43c3850c88031d7c41a875b0f6e02f4303840086bb153c1ae924da49a0672037c063018d001e0378006a593012c98351df86224b228edd1df09ae476ab0ec19b033204648d152c7862e0afc963561ba3061252b0cc6af056105ce089869f063a05ca201c3710842100a8d8d1b124d5585e1dc8e7ea20f1a8c88356158032007c06355f589e657d2b09c0f108b15846278844b0cfe4ce41f18702a1170c6c845560f8d46473aa00c4e701de5002a68c4e529a1583616c91c125ed45e63df84bb22f1582e07782cb01b605743a7908501ba04ba895c0ef22560572b04c67b0dbe3c6c18156078b5a0ed2b02c30f0e0d580e0c78ff8ac0310848c955ff8d464752afec4f109b14f3e0a693ceabf7434c3f855f989ce0c6c0a690d7202a57cc06782851fd205ba913c4ed0a2219fc99c86c70d9a1a942aa83d9244d57de0659248abeb17fcad355f3829a0c6c0b1874b0196411c924847f22fd518ea318fecabe31984a7955ef822e050aaf6c40b0c49507e2b0941eabd706a40d282a8aabb150caae559382ae1b9419983049ec715ac2e09592842f1dac1fa8f630a3a085a9a5c1c52696163aaf4c5f52b4d454e1999152abcf13bc1b083eaaa13542478d865d09b157960418146a25f44bc28555e38cde0b4c862502f858240baaefc017003a031aaeec1a9034e0c229b5c11d0562051c0a1805d26d5502e08c8180896313dc34b8113245a202c88787c50962502a0b9c75902e51fd63fa8b3304b2097c58c40a5814a031aa46d48d15ea19d4571548d8cda19bc5724f739ee602ca9cbc501272d417e08d905ea7bf19d459653898a4252328bbd3df181e19d45fe509f8cda19bc5d34b3b822e427a403cb3b100e25a49e08191212e577286bc31b029a1b44818905788fe3fc2403cb3b100e2cde2758510900f11044034b3581d60572403c8072bb91d161b884f7094e111c07884e5202e04c4330873f0e8a1f142dc869122ee4482403c12b27820ce42e8900b166a201c59f812b27820ce42e8900b083628240c78a8f029a10cc03984a702162cdc5ad91e30eb23cee2c19056900f04ac9e08807067217448058f3b166b10f459a4f3b82564f0440383390ba2402c0c78a8f09d23cec59890d71fb22d0a79dd3c100e628240c78a8f029a12a41638f3b271210ec7ea8b3c900f577c5a18a092196201aaefca092bba2ccc16c86932bbe2ce4af0c4412015577e07884e50cde4312aeecb3304ce2cf22d8c5b10d4e1252aedd081175d576676a8e8d03b63a82aebc4f31e413b4e77a86b71ddd39ee6fa8e7b1da52d261938b48a56b0dc421080bd2569575615a8ff28fa313943e855d3884e47daae8c6a30232140c0c68f57098213142638495241210440c04517831a145a7f5c4e11fd5573e32286e0ab9b05fc06453418a9608dc9a052d7831e4b5aae5c6a70559572608e82aca9d7139ca7555c7a0064554ae2c03b0209570e35383232b83047415695bfa136449c2a9867cab7b14842bb955f8d1a1b220c3d55f030d56ee0828144ab730c441a14ffb81de3feaadbc2b5067948d623892348f7319843f8471989f61ed43dc87c70ebe1c62adac6d12b5956ce7c3853cab6310cca7755af8d3e0c64a5f500580d20742370d0050dc248228d8d5790fa520663c988190eaa411c23891b080fb046c03e8146ab5b0afc81755ab9de23a34ad4c22d1d65569e36f830f0e1156962f7853ca3c3127c1b891e0ab4702d405b8024a4a70d3492955a184d21e04395935c8e4b1a8c392446b87ce11aa9c0c5771f191346226844f099e13449c0559f8aaa0db204ac5bf012956761d59590ab3718bc72d4be597ca10845f755998026002c04455978026002c04255958c5e4dda3b9c7730ef6564e0e2800504314a6615f9298ab2315542da50b1894e42c27d6cfad004a01f41d8558f865a2d22ac6c1911ead48c60a19231029137ce6f9828104f63b1a6f9cdfd04ea37caac5cdcd04f638f2ac4cd3907263ba2ac3c5530d861a1aac2c0150036031aac1c6330c723c4a8c6c14d231a1432ac0c74d0faa143262bcc5703993ffe7ff8fc0aaff0ccc0ab91cf1e82124c8ce8188aaf7084c3bb81c2aabf051c0a1805900760282a72c03d27c7155c0dd531788a2112c08252ff8c6a18cc78051af81f64f8a86ec4f1262e437438151238a86557c0f550eb884a5522859d10101ee1f0c744c75302b939de00580c69acf3a246b3481788e611f41cd4807966212a4403908512e1201e5988b3327aa) (q (ReplayFast.packedGroup 6 0x8c07f8019010e007c44088d30d8223540398dda9103128c212850509ba14243eb90850fa613dc0088023003e006408794b510b6218422383712bfe1f1434f886c826b230c09484a311621094282834f06a25a94b3184dd0a121f5c842813510d22dcc077810f2a0a04c4a9d8896826b128c4588425118614140949663026a137428487d7210a1f542ca87d3208e066c80883392d460d4c226933f02d222049e8888510d652d492448858c0e128c1a580110046007c00c86d1238a5a9c72b869d0d321b0441b88d5063e0eeca68867129b92206251834f122a21b447180f129a2043c7cb86610262453444c485596e6248c81f88f2826b04a4b3196a506a6113499f84a311621094282834f0022008c1a8801f00321374b51850901fe1f4c3eb9047210a214c077886910d61b0408793e510aa16b41d9806b026a0afc42f901110da181c34f91c490a722c4aff930327763722094c50511620044011801f0032031426e96a3032a03fc44096a52cfa214c44280f1111231f43519669025159f605e8da29103128c21285090fa6032c008802301fe14140ca8019010e22040858b5b1056053443048819102214c44280732cf95a9e303869f0e215a9621f8978acfb03c467f4889911a22c429a852f0c3e59f444456a3869e004401180fd2d4313bc232569f81e24a62b4ec7d50e9a03bc0ae531582ae4b5a930c4e1029a109405e931523ee4982b4dc01f003259aaa16c34f06a20ebc1d8808328595a6633581911cb95a5e424866b109d5a5648a866b124d5a4e488866b123d538633589049a3334644914085869e00441a8801929c2110c04256918cd622ca6dcc0bd1b715a3e1168cc4ad1b3acc1148ef0ad1713bc9df4085810a0ec2b44c43f0bee579ab43d38d25624f0a898c6f3204e44c2a70c34f06a2110ca70567b818e06223c3c0b10f0d4926b3188de9bb703c46874dd3acc623626e8cddb1ba209e413e8dd2a41b483492444dd89ba219c27384e52cf5137626f84dcad0b06349e04fab9f5623929d9c07319f94e7e9d9939ea05719d48155679a12e248a26ec4e109ba59e2b41c119278d5a0622189789207425c79f8902acff13b428a567b869e59eab3ec6071b9159ee48c9339121559e61a780110046007c00c885b267221aab3bc34f0022008c07e938ca233419488c56758d4e5992b39c6df24d9408e24e9022ace31a9c9ee566f832e51a2b36c441020d4b6618c92d8acd7031c872526d8a06055c9365669a6065142739c01100460414739566789d24efa742c18f1ead376e6e88ddb04ee09ec742566589fa4f72a72c20729c9598e3538503024a4f72b30c0eb2005597e24c913aacbb2bcc05e8c30acb708140a34e3789520b4c71b5493a9260572b17c4f120d117c6085962e8bcb17c42f2506b8b8e41aa911c7db01de488ab2cc5612a71595e1a183492cab05fca1056538b7e3b02b28c0cf1b5d536e24c858529b533be0678cee9cef04140048e769ae70164acc80c6960335941128d7280eb01d44ac8073160101d6038807512fd593e1a79338ac9b5194238917eac97129489a47278e4e09ca4b9c20912e6083aabdc1d51ebd4bd627990dea51f043c94751b18846181c8d851a58ace55ea851c1011bf9205e1b8841f0c0e4bd48d2481580e6161421690a3102620542dc8747102d578e07784e52bc5592634982cd297d591e3539214ac8b1aac13782acac8709b4ae5563d884e58f29e8d047221e181c21393d0ac8305347f8563f81764392b1ec31b02e3181c20080bd02e158ee16c90c0a4ef0dc430380bd24ee2d6a3e3c7590f8e12d45ad5639859603cc88c508f894e423aa03c335280d479e05e842106e2042c8f390b0ac6f13acac65635a60a4abab17c4a723c701cc8f1562d8a0a201ab11c1a50346082a877c4e521dd55b67c9956c969f0afc5a7416d829a41047f3816cac431a843635533891612147c3430186020c22a93c20526e51cbe279872ea9b3138ca9954258cb23c6a989c11d2849495e05e93132a4e53622cbc6a50b2e1b2a70dc6a50d42194492b864e809313c422593390cfe43cc36686c7069e155402494cd09161a9435095630a7a1b6c70d53ff88564ffa8e9c03b23a555a6186834586460d12aaec4930db255fc0ab833323461c8c18486192b0a4f62094c019004604a49ee554b83e23a72a99c49908b549860b587d308e61422392c6a30e4a498439046e18d461b8436554c9829a1274a6454b5894625c29f2c4a3021e54128d6c4ef23594b262739568a56b053489d45b58a5a16d2956c0f327c945760c79036a2471394aa550ed829a4ad27d5c0730e8938de0a6810b21d938ce0a692ac9c63064c8194e2d894a1d6270dc5c70e05367e2a886410c0118c617182e51f6d16362a1838b0c620d6ca6f858c9ab7088c7134029845200a2688d2190d951fbea998aac8d6f00e49174593872600b489140299c5a58bc70d85d5044600a4b168e37036a011c1428dbe805358bc70d87ef1c621524014838503ae175411196232c42010c9578e3724ba155c71986390d6e164c3f587a11ab636fc0278d11010641bc0804d5b806a3eaa3f7d62f1c361536025822322b90f9627792c8805358bc70d85d50446588cb108043036a088cb178e1b0baa588cb108043255e38dc6cf8d1103ae00a478e85570ac638cc71883930c72) (ReplayFast.packedGroup 6 0x5f606392d682e722c4088887907f6136c042817d02ae199419c86b5069e004429c80230a4e393481980ff0e8a1a146e68e5d08aa231c0b9884882fb21e426d849323a90216249810902ae19940c7817d0cc6473c042884f1082214494982c106325172042c34f05b202140b9874511c64e349e18697259505ce16c84a9069e0044011801f00325474360963b02e6510446a40858022006446f892704ce0c6448f8085010e317c4824663831e055c332834f108623e4468885f0d2e0b1c85a88eb271a4b2c9e144db90f2007c00c84db0666031c8d144dd85b20b0442044db90f2140c08886b50d650fee43c850302221ad408c83fb000e44dc3594007800e22da1fdc4dd10f104d63da882f102d001e43c8007206a04d21a5c697021e1f1209ac34b064a055c08886b50a72008c00f801907f64f1436f830d0269100622a8d568697044435a834b07f70ef41bbc34f0022008c07e942f08d10d2e088883f06ee5a6c1a543778222128401a8f270fae5a6c3f08f2b10b90d2e46a92dd10c900d60789188800f21e44568401119e00d41de84010222140c35a88b1003e006426d80070fa651dc3ee886a800f411c34985050d6a128428184f7033640dc65186b302121f14003886b2522213a003c377094213dc1a580110046007c00c84df0da251948d393470faa1f5c30486c1106e210481383fb210a1fc47ee814f02a2198c334800689b70464b3586b2877b13c4b394035806a49b43679673118e22ccaa68110806b136c200811111620ef401a88c70da25a448034035907624544939695006a21b23a2c8fd122a249c436963b10a11c4ea7088fe830b58740c2470d8fa61422200c70d0dca49b426d81110942142c86584010fae1f841de80110046007c00c885f10d62174a43885a88031004459870d8dca13bc93644018dca49b426d81110942142c3eb90850faa16541de90cb080247cc86688de88030ccc0ab801f00321c3420088428e1b1b9493684db0222128428587d70fc20ef426e884f290a210226ec33302ae007c00c8401823259ea1dec353089a4cfa0b9c693103e1fc2088c11110f2230c1de88b1080205cc38688fd0d46583c38f84dd2cca0c5430196810212217c87688e48e1b230c8088173077a21b408888b10022008c00f801909d6563406288512cee02f407780ff1b3905ce1de84eb02e622c420080bd0032044400f80c5077a425c38788b10a6a14bc479861f0c0e36da0b9c3bd116256342889677083605cc4328849029a042c84b8f3f122249dc47f4173877a56344588173017a20f400c8111003e031438783bd1162004429a852f212e3cfc30f886910c2021c303807319f505ce00883bd2b1a008cb3b80ff0a22106c00c8111003e031445880bd029a1c3c1de88c30a6a14bc84b8f3f0c3e1c34426884724ee12640b981092cea2102386c0bd093a03c48f48d9b0c0e240a200c70d11860ef427e840127320ce408888b1003e0064389862b09ba031405e842710a2004400c8745087a242404393b28e8b064c6d04713a19659e2386c70d077a425c45d470dac7a22c2332c4fd06a6113427693a28803100445244dd918614d429786a30893188c38f416f829a05ba200c8c30802233c224885888af138c8154449869e14d429c852f0a4e17ec3af8835268e231499c93911165100646183bd0a6a14bc351871f212e188a08ac4270801044608888b7022a230c9e084570892425caff892288930634224909710991126224909710d11126b318449212e2dca224d677057e043c84b8911215a1cfc82393470892247a22bc267022911262769672822b230c224845709ba045442190970022008c42f967711d603fc078885289bb22c484b88f3084e598c468818d108659dc42f810f11d63cfc7d5884288af007c00c80c72629112608888ed064a04a408888671186404448e8325206a22c40088535003e14bc44e80b9016258548d18449122e187c43844498926042408888671096230c458904b1202108403987452d46242a1dec111116d0d66abc951686af1a8c38f4135860659ac13941158232007c00c811482530c2c1a141119162230c2828129022204d41ab835909ba0ef443692611a32109429780192d4a242492b882b062a042408988e30d4e0ac490a81d0877b04441ac8019003e031445880bd084a472463c831d273222921acc11110f10d5e8088198826b22c408881350032007c0628da285335a944844135817a21e2088c8b1003e006408c8111022b031c8be411186a6113499f88c72d0604444674035892e109428687d5204e16543e9910f08ae45c437986f1006a12ec25b86d50da615249cd80cf1cfe0ffc1bb925282235a0c81a84250a0a137428687d5204e1f4c823850302324f743489663069e1b443898711062a181cb0e885501765a940888115207e23ac27795f120d104561a780110046007c00c86c111aa13bc3dc906882231b44212850509ba14343e990470e22182c30486070faa409c1a580110046007c00c81110d8220dc468950d0fe2096c2a385db0cca1c32088c497088e1b4428284dd0a1a1f4c82387110c161824389910f0fae13dc1a5903f107223941b88e7f0f8a0ef414c8111022a04d48c291e101d6538a09ac35706b21cb48b287cb089104a641f88c3026a0064094801f2cd622c4b5181290022))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac2898007004610cc1a984eb06a2104c7aa863f09fe113400c8847265605ec26c871b2cc918fe011800706a20d4c29a852f0c4210cc2094023912e234c2978535117622c431f8621116e22bc42188590fae42143d687d50b2a10bc0088023003240d441f80872d4601cc45980ff01e221846858633212118fe44b863f2022230a31fc8d3112e14bc29388bb116e10bc45888af10861f5c34286b50b5e097c44d8859115e161445b958f118e0c9429788430fb2200c21788990c7e180c132889111a2062c1a0840523b6091c9f34899ab1e231c0038899081618bc97288ae9133175444c468590ba563c80888c3115e22ec29785270d6a1a12469c52f0a4e22ec45b8897116222bc42187d7085e007c00c80c310ba2d2480886858b5e5a2c4618585118e14e429388b30d0a19ac84e80d31b6122c6003801f003222c40618f449163225c45d8265112222dc2978535000e10c4915862110b2563c46388b1118650b4468d401107d22c6003834f0b5a422244ec4972049226645b834f06a6214c45d83eb10b2131c2778847116610bc19995490faa225c2ca9011264e230c866883e912f22b413388ba80df0264205806e90330c6c40c488989c24632313c4f30c4d1d1601b8744806b125c01a488589ce5432440c0a32ca905ce253817290e3108492b435d806e0d72435c11d2c3121a624e9612909308c4ab7454f89e621221afc54f06bd0256114809490cf08f47cc48658b86367a430c49d29a1217e32a9586908f0d4c42348418dce210242ed3bd000d216e124932890ab13bc82e4853a4d2001a428d3a1000d18767c6852b1f79186e30d861c909f13bca604627a742189a426c42723f1212e004941886d313bc1b44849861a4b4a423d501000d210e24f94b890831aaca50483d859a53122f6c4f10bd920ee02380fc86bf00dc1af48398e2242dc2014837840a4dd241ac6a50aee1b2a40fc6a50b361b2a40bc4e124191f2e0a6947e8cbf1b9c32f47b580723f4a3afd3212a3d1d162a7916f03391c4e002800319763c62385c54b1e310dae277836a8d834f04222468b9d0608d46b246698cd21a2c0fd81f91a3d1a2e3348d1d03fa3a72334c1e103c6079469846658cca07640f08e808ccb19940f6954a8ccb397c0fd8e6083bb34d40ee8e86852f0a5c73841838a06136424381828cc7148cb14450f9a66343413b8d2e89bb152c9a2441f890e1362202ce530c5e18cc7284111852202161348f830385001e293852f0a7214d404288c50222001c42c8405083e22b49e784dd2196233a26ec8ad27aa229220fc0850a6a14e42978527118a107c20288ac883f0444003808510b2101420f93d50a1e1374865874521ae405416c969689bb137442090c111a9143e088800710b24f542738405083e143c0a6834f271a4f0c075866102c240543a787e1210a583442090cb10a1143e0b4966f11d9107e0888007010a2164202841f11da24649ea88d9274a247418d93e0883f22c40888007010a216420281690d6a14e400f85270032599c34280c5083e23e4475866b1b71107e20f93d50d6a599c84b826716e65a4c9d290151245107e84b8267123d101642c80850222107c20285350a7214bc29388c50a1e1ad4a1787dd0faa1d341a7897721c61b44882901d1229143e35a891927a65a2c48544058a1e001c45893f50c061012287c41f116d136e2709222883f14e4042852702221ad420f96670d09107e79f834f2786001c42c814d010a044445880110046107c0c88e7309b6244c46a9081122a403c082921889b70d3c9e18859116204440038085083e39cc27b84470936136c1b8850f11be1a5c08987c50f764402287c111000e021442c88b12d32107a26dc49b029a44ec482441f869e4f0c20f88470e2621bc47f441f869e4f0c26d909723e25a4c2c2841f0a1e212408591e28a1f19ac42780f102e5136e008834f2786008c07f86b50a1e425ca1584db109e247c07885851c1d136e008834f2786008c07f86b52856136c426810b01e2458470383931c1d143e1a793c30d6a425c488942b09b716147884173884247a2042c111010a05cc26d88ad11360c3436f86b50a72149c2fa91df0e0a13c434544db810a088c9cf417d89da57a20b9c0852cda0214003811102e622dc1a7817d10da25dc4b6891501d613c4232417d8be605f4187939e82fb0c6ca41869309421b7c0088023003e00640be84f1059a201486c885a82fb1a4c3858661059a1af20b9d0cb116e001c0be8110810b05cc04288b707f7096c163d5f52c5902160b98085000e044445885350a5e23cc47682c711fa187c30388f30d6a3cfc472942b25c90b1e332814b2196234434b811316b63cfc71688e482e705cc04280070222233c86588ad02fb51644524173810a001c08884a1116205cc211850f0fa654d445641738e1e23cc43487dd0fa64eec9834085800e04444588173094205f4212850f0fa6032c887808482fb2d2446741738a6a14bc5a4861f061a1b7c003817d02e62474276932310da1c1cb3b88510cc221bc48a417d922e13b499187072cee2134434866110de24420b9c00702d222c400f80190c0e031405e8db6810b10948fc88ba800f001c43c801f003259ac43c8157003e00640be81731162044443c83fb09b602140ab8665108623e4468885f0d2e0b1c874903311d5) (ReplayFast.packedGroup 6 0x3b92668cdd904ee33428bdc52704ea09e46b546db90aa1b6a8b0ce591abe38e43ff8e4c9b17362c7594c77a2f6458463b81ed03b23a7a8bdce8703f2078468d8c771cc945be8b08e8703f2346a8b0c1ef03da34d28a6d43f1d653e6618693a69d6319342b886509b17089c6c74d759aea3ac41138d8a9d633ac46bac235045235d2668cf99044a3342711c2851c45401e8038e96a277112cafe511b84663af2876ce6d1cdd43a60078021020943062cb8ffd29fe1b1a77fd3171dfd38d600a8009020938860148e21005238d2710c2251c4142de08092bca16b0efc99b50ad807a32cc95786cca13b03bc6fe509189e2457cb1a962ea11303dc07789c89f870a146c34d55844e08a46aa4fb9a7fa1f62741d63520d139b611282291d3139a611282311af537ce2e186411f8537669d68dd89ad735ac1138e6c9bb339a41148e8299a33e641148dd89133024c44c934098cb3ee46688c649a1737cc6858ddc99a308cc664827519a13ee67dc9089046a32d2844c275046e3322832c0830b5a083a82ec0d702b9412600d800d017140fe330909a9ccf002c733502b9ada089c7375029827e407601d80fca01f55947eecfdd200f0a0c1428ddc9fbb37f41438e869f7b158492e4fab9d5e089411482271d0e3b8494d8d869f37080c7ce4f999bca08cc6e74045808a567a7cbc0b121653e0e16980ef0952524a6a4c0dd01a635227aad31d046608c46ca40e7802a039c9234f2b85da3eda74ec577262521ae195886a9d170b0c5ba4e438afa4dd271dc52d1f351c4e38991a49c3f1b7c27994ec91bf20943a8815c919f387c72182751c751f262788f3c8edf233c57e45bd89de41a22a3c5470edd11de18d917f0d321a7423b86d109f2139c0a6901511be57cc3ab90270f9222142de8547046a1dba46fc14d11bd3a060c581878232061c8ab4e7b857644d273bc6e5279939ceac28e769ce3441437a4e6b828a052408c81989cc3139c83292f69ca71b9418442ab89c61b4416c86930cd60aac5484e51a08e419cb264e2daada0aba115cd831cf208ac7554e0f84ea09e474d4e078442029c0ad84d885af27e416b8a329bff13c4a194dfb8d461b126edc66f1011375624285cb2105372640786cc9b73139c8bd44138666104a6dbc059081636726d8c62d26ed36862a4803106b5367e31691a89b3b028c0634cf799ee34f40698da099ef035406e8cf69b372e5418d8aa283ef15140fb8f189aef2e045548ba116e24e4450f4d5d8052357471a822b1c4135a6080871a9acb13bc86f4d619a2a3934712838d0e89353e10193489a6715741238f1c986b1384ac0815c95a33f5456849cb986a4a9424b849d139534c61698bac9a3f0e4c1ae4d1da45e00249704d198e9611ccafb47598eb22d6a686c00923a1235e9ed88d699f710bc67d4d0b9d0e09dc73c4cfb89ce14343d987d491e7507c4794ce383960ac266fc1011c01268607b80ef134132ee005919e856715f41594ca384f2391a63ed1771209317e087928c88330d4400380190c3210625e8c0f314752c0616980f30cde37ea488c911213515562aa855320d125e69ed88dc924f128424b8c3e92470034044491f89c21ff248cc2cd1da9245e0cb8e4a922b0cec76a49138d464474488c5530d95242e13b8e008e8f19b4868882510461d1c3f091c2920b1a2477a49038d920514a72863e920319b433a8bd091ff0e141ae47b389ce1b3c262874d204e05843d986f291e73e242b0957091db011c9f148eb84c22c2a472d56d0561237e18d93b722fd2366317888491ab0cf481892350f31234e080924491a305fc0cc48cf961a0c7453e48c78dfa464245dcc8519c6115466f444d834e113c22688ba918b133c22584c10eea0e9c1f848bb8b92446a45bc1e5269d22ce1478afc9163113c226925e915f082c3328af8913322643b048ad84024dd2452c56b0385226e3b083f5042522661fa8c74912f112c22884872b7522462a281df0ace164243cc571089e11342a8925490b3170c311485380824c5a00fc6fd003d211e22584512b8920fe01c844d08a20264a4447918ad64d743c8860e9007088c1148f1d1a9d1f66a45939d044e3ab23bbc777046208d41138e6a8eef1ce46b482251aed1ce611482331ac1071e3f487eb0ed61ce40e380010165007e2ac952e8033006400f80c28e3718fc16f8dd08d0b020c814440f89fe120c20784d88c7f39ec7458dd5050637fa29cc1c10eee1e7229ac2f9276114be1c587448a4f2c0411882271cd1104e0ab92508023001c01184350021041e30c8356802318fc45b80230022041c4618979085622ba083c0230a6a14e429785270d0a041a008c0230a6a14e42978527020e008c42988cf0c7e22dc00888ad000e0d441a984130c06105405d84ff0e36230c4bc88af25f61f4c8239525268e21e445281252ce11c6e26f84a1254e469a342c63f116e008c42988cf000e0d4c1a884130c0612848d3883320ce554c42c40118046214c467800706a20d4c20986030c7e22dc00888af12f2230c2508851118e519482491a6802318fc45b80110856393a008c847031620fc42c863f116e008c42988cf000e0d441a984130c0614d429c852f0a4e1f6c3e99047002222bc4bc88c3234e041e08388c4802318fc45b883f002200641c2842b00e6021c69e463fa12e008e00380230866)) (q (ReplayFast.packedGroup 6 0x114c08092cc97a71f5c8429299153d2f360a680f1093a13940b0874f210a58e25e5c675175d1d0e15f874325312e8e4e2909715c90d2e27b84a9256e10841b8873f221e4be41a5474789ce03bc3a34b97831a42925c5c25f16652b8e199818495c3189470b49c59746099c4e24ad1885a04d43d689c6956f103c24a4a2f82d2064ca3449c7895201cc87049c582e22dfa1e2c3c50ba5270604189729373046c0a349afa7323a024c9c21d199d260e1858e4a929b0b3c5ac468d8d9a1a843464913817a0dc421092428963139c336913082e32b949e08ae5212e05c2022ceb10c9a01141df924c864f139c3e5866d2af905c6572819102e20c3479f8431122612c48d3832714c1244e0809265259e2702258cae5067206440b895f504be17420b8cae5032213ac21884b102e224e49328a6114ca298c8088f3f264a14445338a4914aa106c3688607017a17c479d883882e32b940c7819102e2270c5708f3f064f4c9460d8c2901de05ca0b8cae5031e2a9c2588ae5029a244c4a6818f032213ac4e38327264a14446219297185a106c0b8494d832225344e289932022450c4e4494d829a13ac08583271e7e4c94288841b1752450c5e5927717990c9e0859011064e1b943908f3f0d22307499284a70eb230aa489cae50322260c0a684eb0216253479f93250a222e2c4898b96929b3f645d444b195ca06444a684b1127229845178fd51e7e2922258cae5031e06442588ae115c630ea258cae50322253435a818f086212c479f8ab689631ad40c88f3f23e22b4459b93251c6e106c4dc8993135e0dc433684b095a32b4461d494d943a2b947ec86b5031e06444a68ba7032238dc4c14ae39c6e270a489c41b24ed1b8e1948342808b19441f5804507e1005e37186a31226005c29881a5001e068c36585b3010e0822568c9c7187e307c7ea8bd2956f270455b8ad115c549a6303883895cf139ca7590d328fd2b962188ba0929b27ac4a68ae715ca46ac57149c19382063c4a6526594be063c4f5525f8d920514a9382b0a4af036c2865255884a1432867c2af219e00540e8525389c24112928c0831cd538b6adf8e2ca49b0f043145235ab2219428f1c60b0b76151a218c4311439410e282816920823f2e0cc96609883182c2a34b6f89ae1c822c3c32b2c1d10c67e584311882161a35ec5e32b49161e5b791e320861af4865858717511af68658b7f17522e9425087dd0d261f5c16687e104b61af459c91f98cc230e2821d1f92086432c353811d09c22a9c5d48ba721ca0cbc8a282b104de018cade81d10b521b24330867d0abe3fb44129067266243ac5c5938f172d410e91a9042a3f31a9c08e8ac5065e4514158826d219f165c90a91f896df433c5b74ff59fea50f25b7cb6f23c5387e1338b7298730c3c70f4b6fa49a30e45b7524d96fe4934afa9249154d49365d48ba520aa2012924d55d23a9444e247843f0106581a867d0cf16fe444c5d48b6f2a3a2e9a889d5ff154d433e8f1885116fe57d427994e7242a1b7c55381572a6643040d4800f0042068c0828d0aa0ab0c645b74c4188623102481c74d204e240a620d05518822dfc8658ba522262ea282acc4116fe2dbc2fd80cb0fa61f745d24c419882432c867924916fe49341879054a49b2e8c12e8b38a493433c6208b7f20aa48d6353830f242a096c88651f983a24dd400495baa19f310486791e396fe47461338ba2a19f432c8218b7f20ab2ea49e78ba698832dfc5a4d5d516dd249e0cc8e4a8eb7162c342c2432299153e217875a88633f2c81a8aa7029a249c2a784e108621a145a4830b174a1f743ea874d02c602c459c4b49a1961a246208c430cda3bd2342c431219e2ea2218c4310b0f2e9c36890e3174910c60a684e116a62e8c217850d0fa61f543eb80cb221e1d343f0884d174a2e5c250869329a6160c2c2858717162c0c2188684924f249c2a7490382c23fb407586611205249e08e83232b961ef4adf454f8a9e249c2a78b6f17522d2461ccba7293a2e92493d035154e13840a68c3916de49bc840892698732d4c5b784e10d3e49bc9399265093e30e43018607183a48ac615454f8a9e478a7ccce1b0d99153e81a8aa70a9e13840a6929520aa1b445d3454f89e6153c7cc85e7061a41fc36f8b390162337466c8d8f1c0e3ef48a64fcb943a3f2c8e88505248a47444c18fcb246a47e2922c19b206d48d65bf908b154d48362119578a3e71f54aa94fcb9f96260c8e891f3206e0ce42518f9f061617440588ba72d3a51928fcd0cb175147ce4c18fcb154e1f6c3ea874d029a20045d34fcb93063f2c8e8509385b63b527e5cfcb0fb61f543a684e1154e053484951e9a8fe12eca7551e3a0222ea28edc3db04a9469615f91a4a3a3474450e51a58632128c19e91a52b5947464c1928f16dd4726185957ea35302c40ae51a796a6270a8d2c4ad29613ce679c86529e6b3cd423b42a7aa22571a152c2a5054e55b2639cc731779467e0c681190281464627590de881f019424184d9081e02921afd24d06bd46369c683db20153b1e0e882b097a3010c9f149a193422f444994e799cf20b2c15a895a9cf32c3c15c895c9ceb31dc3324963907a0b2c1648962902f127c40b4e0f9c1e3b1c73c82831da1358e6b182351ce916d629285b499a333446f8518998ee2be2485c90b1d91383e7078e8704fa) (ReplayFast.packedGroup 6 0x2c9c57689cf05aa0534078849d223130ee84b8aec98534f3c845898a887710ec79387d50e9a45040368c3a972f4f3c8458998887706dc011843b2c8e2e5a5e5c31b15512e5e011806d156f425c28b8743157230a44ca4743836e2e5c3a1451786320c6c55c443ba12e2ec220bc49709ca14248b891850faa19841aa874d082d01b6011806d08760ce428b8ab704b6443461f9246956f4424a294869856a0b2458846ed86322dc228bd2130cc240ec12d8457abea201a21dc06d0046114c22b8119031a3dec26381810a2e10ec95c8e73233e486c6b9445780da1bb422b47df81024c32376c453065e307222bc1b708ad19c6210919308060eec620445980220092036c023212e01b220bc4f30be6105c87d44378f8602ac744441789a6533c1f9406d804601b420b898501ee1b7c21b4417804601b436f80f1082e10de54d901e882f0ce4922806d00461b7c87d8661169e2dc2098c3b9082d01b601181b7026201b419c924516ed01b6036889d130901b621b84e5067203c424e810d0ce22f2ca3287d30faa1f7c887874d0b2a409c0b0815d10d2221425c834d06aa066c81b806c886f2ef4947889d139d04c60db92770262276c62382cb25a104c644e89cf0dda408a036c5d5015618ac44f806d01620fbc3fc8435087e176c5b68b6b0c124f2a011c1b70262008c9eb826708b210dc8028aaa88b3099c0988023221203dc229810109da13f436f8ab716e611644c34ab782ae1a9c09290e5081e322424a48b9956e439222cc6df09da2d3c71686612c09008e1338131036e13942298bb7175622e401184971e4e1f543a6859501ee49dc404845912de05745b9866106aa2aac05586a7024a40dc19790e50cbe45e492f86c9056239cc2bb84f30bf2498a8bcc3390335418e35395c8a0b31a9c08e925ea04b0ce49228b709ea313cc91448218af23d4221bcaf3029a4e443e88b730e96426c0658661104211cc24c816b184a10dcb2e500586364e449498d189c5b03c471690630e593d76576939117b12366368874b0ea62362098c13128853a0612d962c983710cc34741318262306c0db8267176e3a04afc8aaa9d033f8c18a901a91bf12542be9004826306dc09888df1316114c0788101059637f246fd29111be261c621c6d12045237e46f9025188611c424c882d12fe471430186072456260246fc6a709ca03c424e91cd08b50436272810c826304c4a21472da35258b2098c1b704ce2dcc0988bb68def02c446f94ea826356d47ae410d8dee45e4430406d8e661d4c0b0815d02a2053c057872d021a01b40984c4381ee490a60dc4530672306c62186a7224e426c2a9811d0cfa451415781991d01310e0db9443139a099c5b993471066419c7939454939b099c5db474386321d0c0a692c720b227325cbd5b52286310c5cb4c1b8672066c60d5293a07e2dca46cd047104e236438a4fa98d8e3ea4365501b89ca19d480d9280a28305343e842a7823a1a9c153445ba282116a948c98d251f1274812528d8396082a93bc0f7231138b624e969e8e870c643a189549aef255416a8a8a88af03dc71691891aee03dc8c4845717ad462615a95ae88af115c5b84e2d976222745de4c1d8d4e57025cbc94f12ae255496c894a8e8703c424e87428ddb1b444e78c1d0dda2d3a0dbc1b721962e5c9c88b74972f06dc7168b972311491e18792baa31303dc92381b723123c9c40487d50cc21d340ae92658162493661c8b3ea48f06dc5d6889d1771490e33a8db8a46302ec0b751f18bfa4d425cbcb97155946f65ba85fb1559469e1338bb2a31306dc5d651318a4216849f34915922a3b9a874c2611611438612d8b3e9c5b432c0db80f72ad6114c8514b6f88a61bac33a93f2866b501c09283350d5e38b42bd8f8d16de06227a0cf3104e538b635783352729375e1998f4097a74754199849323452f461998157061106de5e99097036d26c616482b514fd22c60a68912836f2f4c0db89b091070f3c1ef84d890ff093c5e88252836f1b9490486110c32583c18a86a30a02114c363866110fe34640db487fa0961b2c3638007023a4f6c86088b11c5906de37292090d461b2c322904b0c321854308960f2aae14048ea81b70352068c44390e910fe375c44141b78d961914320859f20961b1c0038339218222c40db81991c960b847f79475016e48449184fef802a045c92341b7862606dc7f791890afe359a7f7c24f2b56462243ac8750a7926c65e99097136116362b2858c93632f4c7f790cb08a6040419c8169032e4af407b93911b860b244ad86a3209626c40a6921321a719844104fefa19657fc7a3c45302020ce40cb8f3b129603dc15a8dc29e7703c41658dc288330d4c20c4ccf9e8e5192621c497093a253a5e9cbd31886099c79d8b7321361984667960f062a346279dd391199f333c5554e9d874655b268cc14d0fa234644104c1f8a5a307a740d65b1d39333e35185010232574428b8f7b098212541d191bc98872f4c13383392bfe06642298ccf18862dca738d079241135de44e8b76999f571c80180e506623fba621d391155530fe330903a987722745574c2d8672114c6bb4c2ba1a61bc25e9cbd3067257fc0c993c097a73d7486594552bfe03c424e87db24f22f4a614d57717ad107620e89b2983f14cc3114c1d81e2127427292990e821d348138e709837))) (q (q (ReplayFast.packedGroup 6 0x139c0a690d7202a11dc1428828857f042c6cb410980462b92052c0a507f6008c052874909d23dec3a48109103659dc274844b0a061f7c4c580ef16ee1a7c18c82bf297d206e84b881a91435614798481b82121d24b3b84e90896140c3ef82672a3a2dca3efc6a7024a0cbca5481b72b964bac3408f4f0afa0ac23a4d09723a10426aff8109175211e60c69032821357fc4c6881b212e57fc08482671899042628195ff02ae042427496771e7e03bc22588550596139c0ab850304ce2dcc4908c25024a4394039960b0c3602ec097913918621cfc25c910f23250dee197861b11c9042679f80ef021e04243308db90e82099c8478c248213215408782bf09d259dc2258fc127864ba4a66835501c22ae424a836f04ce309403984a72162582c3a440a580460424052426d8cfe43ea0dbc1570a0606da084c59f15c902960ab80a50a06008c19c8ae5089622e4084811908f20dec4bc8b770d4e0cbc8729671055a1254032826c86f711e41bd93db11410dee23c84ef0022215408c844b02ae140c55c837b092a0cbc48390e486f713bc42a844b02ae140c30d8ab9092a0dbc48e8b6b20de0dec3ef491d89de140c215891f0faa1d3481387f10cc22db48398ab701d6033c0ae49078562103c2be8f4e88f3055ca8e831909c2112c8c4951b2b6e03ac367879920ce1ff4286842509de437c7ef8c1682130ce40cd9037120e2ddc4838339033640dc052802311721b444bd87db0fa6411c6cb8109247211e2483c023014a22e448391a51315241ea8e80a491732b9445c89071ba6241c46b81190896055c281891d16e1241ea8e8bae917340945d795b513091d0e251960b01de0b2c61a80d7225d0296011881b0b3e02920dbc6a711710296011881b014a06dc3a148e3a546145a0dbd5ff036e2b4c05d81190896055c28188e30d4e0cbcb3894a9120d238e22588e317be238442a84ef0c362ae45e78495084a2baa569d0e516f12476353832f120f4514158826f119715f428b47df8cf2145a0dbc339033640dc0db4743903657fc22581570a060ce448e891b17b21a9c0929037065e439424a819b00ca4514136c2b104da15f446f909b0d023d3c207845f24a205143ef956c8a2f112c42a84ef05333d3cad940a58046029440d874315a60464aff81570a06145c05d88cb083610ac2128299173e46b448385a723dd232e277885508962ef400888cb235a2ae45cf849515d70dbc55b4517903613bc42a811909c257fc0ab8339030a45f418a95b70f32419c3fe850d0836109428b83bf1e8a540c48389092895145e6178c19027e145a569c28d036f57fc0db4ab789c214343e98ab70fa92ae635290831e9e3e1a55bd10f0f660ffa052c023103602944e647b3889612e41dc87b309b1186e86f86e91e9e420ca6a412386c2020c2d691be814b112c0ab850306721a8c57183330dca41d4aee861b06722b8c0cd83331e5a048c0ab86e52bba1a8c83a96a30149186e08c9683092a060e2bc841109de5502052c85509de060c30d80a49537127c5c949cf862a0ac24bfc4c7029644424a7c0ef05961bb44a5d4a720620cf423f84712205206eaff8ba881d303e40744743abfe2ec22f0c415000d171e8af90008b3f140c0ab86df2c21145e2d39470836f06dc077898c836f2de44c682bf103505f633f911c8117127c4bf406d8b8e1802011c06d02fa0c6c04580232036145c740417d836e022c0118267176605f487041b780da167c01181b68b3f1784036808b00463f8c18a92772036167a2f0c023177201b401186d12046262228bc517234d167e57a913717b506de57a81b72035145e0be8bb88117022c79387d50e9a008c07b889d203e05745dc866124c910ee0588b40882f0c6418d8aba836f0c6c556408b80462eb2036c023036e2eea011c023212e105c0db802300da022c21d896f08a60ce461686a7242a145c13681992b8d145e2cb811d0d4e433a21dc26108761a9c84d92150cc240ec542443b887649dc53f443b86724854909866103324864075901f0a2e2ae415a8e40882f022c0368023036e425c20b443785c20b9c1564417886e1a9c84d904b0cc2105c0a6843b092e434c84d443ba752308220bc41715d910de7ae841727222de220bc43b0dbe222c44690c101ee1784279841721f60f0420d866107e210dc950443b88a610ec353811d0e8613f4b239127213656fc2cf82af2a5e237a3a1cab10e8625bc62347439562227433a94351a3110ee5589097087622747ae443ba7222f7a16ac8df0561022e011806d036e022c36f82d508762a6c18d8d1888770ce4b3f86df1536114c0808339032e3cec81d894e85ab1b7c3a186a720960b540a68bcd136e4eac87d42d58876114c19c8957151a03c416a90970202065c6e147438e8630ec2828f46887716a49098661224e10ec3a1cbcd2722266a21dc957169e2afa045c02300da06dc21d89cf01161d0c61489490d4e3c9c3eb908501e200d433086c5113a35dc56c8a8b00ee04ba3a1cf270fae42142828743172e252c53f80f105aa2d62045c1b7004601b421d89cf156e425c353808b06362614abb94c905aa2c92045c339032e114c575894f150a03c408682d51b86198499686c515a6022c03b8d12956f06dc011806d08762adc4e74c3fa28625ea4e7d097139e30fc93c898c987f227457b49cf89ca) (ReplayFast.packedGroup 6 0x13f4274844b09b2437c1e088a125d248ec3118dd68e8f008c16c866d0e8e03bc25d8db91cc220348e04829a12e271238bc66112fd1ace2aa85ae8cf74b9c8c6904901f91826273814d0636405436886611f8203ac7f2454781f253c223bc74d204e0584a5286f088eb139c3a69027166a3ffa011c023212e20a220bc5f3021310fc47095e68047029423b8829082e1824084867b0d66096c2a393cf0672066423a8023117e230c5dc8b3f235a1cbc61c815b02b2118442790e88d6702945dd9457173519ee05292612a8e180ca288bba878b184c10e83c48c1713fc35894d48c1302945568477804613bc23b8157089620a4052854721be0efc99a84352a061b7c37393372d1622fc29e4547814a2e6a23bc10909c211dc20b90e5017611d408e8023105218ac1fb8425000e577c286825b06b21f54304860b204e029446088bd21ca055c281844b09de151c5dc86df10824cfc926840f07821a0c7994547910a151c7f6450ba5ce4c141284477882e02948658bba882f029423b850b004621f45ba80a5082e57548c495b701d61e648338fdf123e2b5a285c0a50a162dd22a3c6670a8d142e23b870f08ea008c28180a502321acc0ab844b10521a7c18c810909c2221c27886df056a4624adb80eb0f261e646ff90710f12411c833867b0e2e14342858603083611cc24f829f04d6096c45c85f5061e4e0c183821d0a7a4a8c3254887814a221ca8e89252359221e2708319014a56dca8e87991866419c92a447788ee2354052888691ab21f423bc8d508ed23861e18fdf06c210fc07c8fac91ab008c41488d511b3055c37283332bba0ef4a6548d5814a0ce4571802308ea20a40ab83330dca47fcaee81190a06112c19c84ef2d1651cc20784d9114212541e083c327b242f4063841317a2155402c8313047219a4a138b0891733f7c5a84023814a008c5d248b395ba0dc456b488b89722002443c4e1110e0534a9687552b6e2dd243ec0a515d257545ea4829814a469a23ac82910fa04240528475155a422c5dd4887814a2ab243ec0a51312042441490cb0fb61f4c06580a5237921ee3418f3c9053029419c819b206e3c947234477814a2eea23ac0a51311098e1b083ee821302945d640cd8d462d6433c8108814b033484b80a482131a8c372905a814b0334052810908ee2f3c131882908ea19fc3309015288511d623a89cc90eb13f4421482988ee1a9c08480cd04c604747ad84e9089613f47e093c30d9203ec2aa839f254620a42d94869a1962eda23ac4fd27324f6c23a48438a2e24747d14829a7324f6c08e86a70cbe145c7d18f8103920bcc15745fb9e9e0c0429e4477814a2f345e744199f46145a131c0a5019a042419c8e3082130424011826704b657d45ae410980462e9c01180cd021202941318aa709fa4e649ed847504ce243c48684771879098e55390cb2a462e9c131814d121e24344e18c3d1e6a404a131c4e7029a2bb44e490d711b24052084c0a500462d2455340cd814a033413181090cfe426c87980eb083220a40be85fb1fd6238436d4829a1e603ac33f921302fa26c436d888b2b5e21ea36dd339069e425220cd0f301d619fc909817d10d220a4a1c841926720d3c33f90f909e2423448d85f30db64372414d339069e221c84a47fd84ee38f2131c0cd014a008c60b8ae521e603ac0be88290ffa098ca5d874884c743cc075867f0d4e1b2482087490e9a0c6c3ea8263108621d4a9e8b2090eb16b45ca47fd95561ff412e8a8e90532b94a1b87fd8cfe30e22fdc31b0e9110660a69057297d033605283390332033420c90cb0bf61ff4414900301d6138419c90430e9a1f54285847302da0c6c5de47fd829a432c19c87fd20861d2c3a680cb0faa5194aa4847301aa05aa3fed3cf0e8626322fdc0a5155e029401180cd083217ec865844b09c21a9c19c819910ea04743fe887d0da229f41648c9711aa237c4e7487d951a0b2472347fd90ea400c07584e121363d943308db90faa20b4a3287fd08e22b6c6cd917e8e8713843a14875a13619845698aea8bf710c420ccaa921962ebc472909a819b02940118c170832033419c819910ea17ec55b93cf16f121d6270814d2aae0d5cb078c51062a392c715875505be0cf471e81e11165106606688b9083257e45cb4419aaae21a455c40cd955210c42708419184221f455e887b157e21d43e987d5221e1d348138fed0cc241cc83785bd12fe03ac4bc8355235a05840ae842b156a12e48c980cd23c121d63fe90eb156621d455a4c2189c210646108af706324624adb80eb0f323f7c83387fd15b1308627084192a3a2ac243ac5a706c24e3a20cd55706ae583c3088615062a106443a4c17814a2f3ca2a85fb1c3d2f3e1338aaa979b575470f45fb89c205342fd87570e9a058c06587d324ad2f2ea728d14972f57545ec4b93800e13fcb384b598d0254a25a7cf8908d12bb608582cb1fe12b4ea79882520ce2b4a575c4e112ae488c57b494b95da03bc1658bcb12952b4e3ed894895733fcc5b8487593620cf43cc90670a16127c5518dfb0cf21a0443a4ab7abaa2dda4bccadb2a3a2aca490d3111b71247607d836a920f13bca9f91f12c69239633090151761236614288d902c122e6aea8bd690530afc4c5481b89de1f7e83992e925d60384ae54749a08205b43a6847323e50a9615282ae88ef)) (q (ReplayFast.packedGroup 6 0x409c7f686610cbe25fc47186c88f2f1a9c08e8f5b089613f415682b104de15f4034887486b31e5c1ac8985206a2aa23cbc3590f23008c5c047438cda1d0a3c7c8d302e11d1e33a8bfa8e87139c86146ed80462e221acc35906161afc4a481911c951afe0c78e4a86b30294b42832180462a82052c97d00470294011832102560ce40b4819706b1183e3588ce2857f029c89d402380461d0c19041ab90760da2011c60f014a008c15f8aa880470c840d58022857f1afc15f80a511b250da307c321014a252c3a386ec857f57d415f4457820203c470041ab974619bc0d542bf88ae1afc3078321057e2abc3a3c0a506720c8409592448c1f1afc19094010045115e190845700460b6430746ed864202944a78bb08d2b06cc89844578d7e115c34a46bf864202943a38bae8d2b2ddc3a3832088af246c3eb90850642008c25489708643008c19080a506720664a344359a8d2008a190c79b0642115c01182cd1236008c25091350d2646d434a832f21ca1bb4af587d70fc2496c330865f206e1afc2c184e10672096c13383590c1e2ce427890910f9241c21acc01101761e44a238ed50f1e1944984864908362e7430183588f1f091c94685e48ddb008c48d87d70fc2128492d86610d2646d489a826104ce23aca738b0310462c1a34ac023059a096c011891b0fae1f84250925b0cc21a4c34a8319166246d489a826720aa2ddc4118b728d2b413c48d445784b60c843cd8023059a115c37686950c1e201a34ac023014a2ebc34a9135104a12943a88b8d0106513c69a80eb20b91bb605294528d2b02940118baf0cda1fc222bc4570046029416686ed067a008c05286ed0f26411c8c08bae8beb1adc04c928b04110c8612d83208bdb13bc6f543218f2e1e6c2fa90cb139a5114872832f02ae0c8436f830f060a17b403186271b3917b619086df065e055c1878305043a0c0c13795dd12361f542ca8023023200448808ba90bda436c29e4321851a246c3eb87e10faa409c01184e1094205a440288cd11922ef419082cd21a242ac336878f0daa1b4c34a86bb0fc61bc22fac7970f3617d444f88691c3e246c3eb87e100461284a1e82670cc230e459e48698dca0ccc0ab91ff214a21a470f489f8666227c9249167061e18648ea841311424f6244fc1570dca0ccc8ff90a512361f5c3f087d5204e008c27084a102d221a44518b77113e43441668805215619b436a86d306421a5435d86f10f1e1f8e2a087e290d3246c3eb87e10046128434b82c1287a1afc330909f0b0621a4a7d907290d3527447545f58f2e17d44e647c9827e083a2fac023123621a43eb87e109422014a22833b061e17d45bc8697287a436433087c9175121a648d87d70fc2008c2508b79292e2ef23cbc797219621a245ac619114237b2434c0a517611e5e05294550f36008c3cb82cd014a2dc408c833d062a468c05d8023014a514c0ab869717621b948ff80a5116a00440ab8023236a2e8446c8baf0cda21a4405880d221e409c4909467171a46b4b008b9890d3008c33680a521561aec2528583171a020c106479780460b340528b71014a008c34b8bb10f2e2ebc46c91b517411e5e05280230d2e1e5c3f08a9117421e5c3f08795014a008c3369497124212945c6479b8f36096c4b448298c0e4832411c30f0bea1f223cdc79b0046029419c81692cdd1e6e3cd830f1232008a3cdc0a50672066c011879b206e25223cdc97b130a52744c5472d88824f5a2ffd12d0e0506ae27281ab004515e624d866b08b50cc62ec8c2b0f950a2e0bb916a835703c416c901908fe4312052c331014a25e45d140a584ce008c1668331014a06ac414849b09ca03dc337910121aa2d5c3e187bf029612ec135879b0ea6208c868872d05161b7c1878303062a270a145c6890516425c578428b831a46cca378e731b9506ae01182cd066202940808ba30936139407b866f22020a2c86a90b316ae1f0c3df802f097602c413587531046434439681ab0bfe37e42a585df0fee1d94130870a835706ac08086891ba10cc61338869212e0cc42bc8aaa90d3425c4e7886916e5273e01182c1212e0cc47f98bce93934884182460f861e3b52198c023059a13a4288833108964cfcafa83cf2c3e58b22b5c56b0c1d270e794802292c70ce44b149b38a8236c244cc22d11311ce611a873892231a9c488475fa95e1d7a4d8c6e517a107de01581f6909315144244979a8b6008a402c805004524960b88a3a92371f7401140a58d6a0292487d20b0c221854ab980071ff9243629695bc91cb028cb2b48d5891a2cea461c5651b3d17c621085f08f97139c3e548879a8a034c6774331866240ca43ec4e909fa112c97592e90cbe51b40ac812105651e461898ed48c130fe43c842b38bf61ac41594449819e33f2198d5e110fa063413383310892313457885798636008c16696491e525904075879708e63f043f094c688930cc4133887d031a2aac3048bb68663008c133833116e64f5443e818d15550cc6011887d0d6a0cc2206c6a908910cc6372966709d213f4225945106621abc9cb811d0af252a4ae4826f1f9203ec15880691f4613642e5840c90fb21f44438bb5110e008c992898b05b218946398ee2910f099c0118f3f0e8e275444389b2917318e47774887859a592a442d15f2d0d21f619c80230d6a064c19986e502ae) (q (ReplayFast.packedGroup 6 0x88c27482c70cc24f0c975915f1c1d0cc6376833108ff11fc186878e88ff13b4111830d016219ec6c7433193b2276c33682c70d1242240808e18858f578419889d482f71bb44c69035156102be05788068187209c3dc40af82f602bc1638811105a030c095847f113e2eba23fc17b015e0b1c408882d01862ebc5d680ef23f250220bdc0af058e204441680c30256053494792c9100238dc0b88753104e1fc43308bad062a206ca0940c39116030c185817a818703bc095847f113e0c2c0958e011a1a32ec0b480c31b5e4c94a40447fabea13a4095930106ee2ee407787d102560b4ca04847f0cc20c5443e8b76911704ac0a6928f100205c43a984e9104e1fc433092eb06163b2413c8ed4905b02bc1638811176220b4afa8bbc909b0b4c15c8bdc905b03bc0a6928f100205c43a5874f09d2032c842810b211e2d6c5ca944d173d204605782c70f222044416812b02d259fc0a7482d80464a3c5bf4811825605a4718447f821605344088e33095a44a2163c80708fe0d94163482386b205c2163c47f10460b1c0578bb1106255644164831829a576c5b8482d82e203dc3e88b709047201c1638bad08fe02bc411945b02e1208e23f80af058e208c41683232b7220b45d88bad09f305345d784ef09f120b61858ed5175a0aec5b84823858e26123e8c14d0f6642ec3a5910488ff1e44163c2c708fd1ece18e8f368f2f43545c2474780462df238ad64f244d15e66f6890a88ff02bc23f87150af211fcb16898b06163e7c8a1814d264a425c4c8811516e51c56057847f131a15e6b168191130511fe23f86ed0af202940a79097054a0534011835916fd0c860118bfb0e8e0c82152c4fd27324f6c3cb8315054a139c08e86a7029a008c38a89030c061d043ab92312b611d0e0a68169004604540c9946f133d15e623f86ed014a053c2738023212e1d0c4e280f7250215e424c8f3f17d11d0e0a68023264a1d0c5f9811518111d0e27484f989ce1d0c33683150fe2201441280eb20a50a9627586a7023a13f4225879710aa0b8c16f8f3f0c360a9223fc6ed0623008c1888b8686b319d4190d5fb0fa1045608a860716b6213423f87b710624712188c14d004642045b440af86b202bc19084f915520d64057832109f2201c18883292b710c46188812b10ea0c44077812b0d1e1ecc0808df48f6713c418880ef064a055c700960920fd1a3e169932e82f704ac0bd44f9ac5a0c4409580ef09f258b4347960315591a3e18882d31da90c861ac80af06421e422b4c12b2cfd0c860118b330ad20c3c190812b0d1e040409580ef09f237d4169879a8d1f04ac011868f16651d065c1860716f91a3eb3b812509da13f436f815710820cbc87293831045181633f81008ad303bc095830f09f23b54298c12b05a63c9227cc04919bd05467a789c8815f0d640578151155211d440344b586de0ac223ac3250251115e16782b9162110ce8cc908e86df112c465417b88ae05c20a8c0bf02a23cfc84b8af115ee03bc0958ad900e64c944718ade82a302fc0a8817a86cb0c2c7cf4151a12e0d9454b8f3f264a2a4c0a88a9486cb0c2c76a834305720c8c54f417b953a03bc0958f3f15b601cc18588d2817f063c09580bf216e05c2060c6932bc502fe0c79032815f0d6445187910642008c59980af08ea1bb45ff8447093a0dbc5e386a7024a23dc47c812b020203bc27584b508660efca37817b22923d1422880bf01820094ab0836482f710cc0119097181613ac353812511ee23e427e812b17d601cc2168d07190241840bd44b5a12e008c6058bf50c0e2b821b7c4f901de008c087869f12e21cfc3a090470f8a1d341b791050e22180c60d909717ea181c605447588ea1bb20bdc08702f617f48dd415186e2054223ac6d120460dee0118b7e815f02bc0a7c023170d02be0578023166604940959677089613f442a814f229e10f48378fdf0cf253348f8853d0782579a0bdc4fd02ae186a0a8c42d01de181c0a8847f211e1cfc3a0910f0e9a222c1fe41518da247ac38884b922b620b20a7c6a7024a04acb3b832f29520dea057c6ed212e232442a812b2cee13a422580ef09fa008c0ab8f3f015e464437486e7029e054428b8621299a385a0a8d46f077e10cc0ab84fd0a620dfc30d817b0829053e21984fd0c061a3c45484910c3502be0ab86d109d213f401180af177e2f8434f96a70c0e109c416882f0f6642148f5846f12e102be36884f901de008c25388eb1782239c474810f0d3e25c47a5873f0e8212d40a78151208e1f146dc84750e2215a41ba86670ce602bc30248eb80e604ac471c6070c4a385c8e98d409193425c36884f901de008c47888ef16e6043c34f8f3f17ce129c8478f4b0e7e232425a90470f8a2fc4388836f086645d21bdc8550d4e0494274844b09fa055c1bd48a391460d62469ce0123a634e2451c8a311a51aae355826f2289234e0118c131822233633680ef1b7220343a091c29193139c39f8741208e409c6dc87110dea199c8f148a380462e148d58b86913f0c4443ad5590f1d04d62c284a5085a1a4c934813506e21eb4069839a90d3008c5c14823881e0c141818f5b043a4bac358911686b30d644034805823a3f2483886ab0cb20ab23f1c6750fe11f2619495eb0a0626ba3cdc02317091c5635386d109ce047427e844b0f2e0c5438a882d0e9a) (ReplayFast.packedGroup 6 0x112c0578165018202fc14480ef025606dc16782bf0d4e1b1c3308327069e591c35386c70896088c19195eb0186049c159845f1eaa231c37485c9078232f481584d904ea08c41748d82869f2c945428b27029a4082061c2230186457cb5043278d4e1b1c33c83232bd6140c092966302ae12d215fc0af02ca04ac07780c1017e112c0db82891a6205920dbc2231bfa32ec0db8e871e3e08847d5412799760c8c02096a301fa049cb214289844603bc095828902e204046fe82d3064e1a2470c8675057d0c9e19186a721361b2c488867d1a163e6c15442bf84461a2421d900f1aae097c92e929b1892155c22086508513088c27e80ef0256112c274888505120b3c169900b018632ec8db82bf0d4e1b2c4888f550c8e180483585c905d208ac13a902a857f088c442915d064657ac1bb90971e7e21f491e91d30cc2083c5448b2d08f22cba061cddd1a1608941738de880db156c03640bf81820c340b280c1018605c424e80af017e0afc15c8bd925022f5a15fc1650256030c080909c8187030418680c28567545495886cc836f334c1198231044a3b846c38eaf05de3caa061c2b3015e059406080bf01de06dc15c845717b22f5c36886f701622dcc0ae92130ea6030a0dbc0af02ca04ac07782b3044606dc6fe823110aa3c7474342b382ca02bc06080bf0d1e02bc111816501de04ac05881b79bfa361c65d91b6817f04ac05f8743036e05c408082b301de4a3c6fe82cf05722af4589886f04be19849098b728567063c95f41b785120ae484b834e817f02fc1598171061a1274095810101de1a2458081b725022bd43e88bda85670c341118885017e04ac976828905a60ae44268bdb157611e43308e0e8513088c44284fd1d0e3eac11882ef0bda361a0dbc84d16de313a060c165015e0afc3c8822306261b7c077812b09da03047fc8049020232240c9812f824a06da060c3270182088c2b483128183088c18984ed0dbe03bc095802324da0cbc0ab81252bba030416782d30d562c6c30780b102ba1d3c3df812f17462184330825f0bfe3022097c1570dbe0cbcaee84ed24da13f4111844b22760d643418298818303bc011828917460304058815d0e9e4214097807317d242e412f8c088513055c36f832f2bba0494276926d09fa03bc09582230896210489d83590cc21a0c159826b05121e141b3c75123510d660ab832f25d6029c184432784460c4c0118c1105a6008c47e88fb09da13f4077812b01623e0c0ae90b3159e1d3c600832f02ae04943f09085089621048e1812f0cc201cc9758bed06ce0aca15fc0af02ca1e44111831309da13f436f80ef02560afc7fc93d70326055c2cf8101191213641e780b11aad0afe077812b0a62428c111888506261b7c27e85ed0a4e0bb415f41b5ac6606d402381488623171c0da42a5a84a38020bdcc5b11bd059619382a502ca02bc111955902e203dc18680b108fd05960b284f9064e1e5c152817b015e0c44191814d06b205c486a8bac86b31b7c1868223123a363c05c809d01360c12188c0b1015d059627c8327054a05940578b5306220d3e12f8b72864f05ec5d784f9029a05943688797064e0d640bd80af044602c423c908115ce19ec33088d70896247427788550b7a0d3c3c78baa89f313e43cb432782f62ebc057879702f6059419384f982f62aa481a82a486b30d64057816502f60a943cb87b3029a02c427c817109ca058c3a590bb0cf6570c5eb467b82ca053441182a489f305ec5d7835910aa1e5c48e80af01620a940b2817b0f66053436884790f96420457386610ea6235c2de8827069e19ec5d54359815e05940bd82a50f2e1ecc0a680b109f205c41ac90b3188913e6057816502f60a943cb87b30f72311418884f917ad1f8e8af8e828f7302bc0bd8165064f0c9c5d647b383162aa23cbc17b130911fe6c783311c010a963c8817b82ca02bc0bd847f05491d0e99182c688ff4c8c23f472d8162363a152c2a52c6e1cb412f909713a60c4494984788e5b425c12f89d3064e2742152c2a504be4c8cb01909712a10a96b1b82a502e24f0484b818f12aa254407b86d10ded1c5633a918b13ad0a962748e85129105ee0b280af02f60a9439693d70446425c21e871504be05340118be717f60c4494993a88e2b221438a867f0352383a396c2a50e861cb44e2814d00461e5a3a1c2a501621d0c11184fd1b1e1b7c2f64743844622143a186fd27860f649eb474389fa088c36f85ed1ea90c460a690bb0f661d2c256947e854b1ee484b8743054a05340118311170d0c86072921086231b445738320854b053c84b82a506211d0e01189a90e8626923dcc2230626008c63e80a5166e088c1898885123a3a340588d8f07c202e4778809d2b5111e6afd87ca82f705940578023014a05ec7fc818d212e097c564417b88f2008c0bd8acd158a1b4494087e308e2126440e8ac1208e1c4430190971592181c9158ac282f7425c0c6946f02f511e60118479154105ee11183130162008c8d98d1d0e8218946c64165815e05ec0b28bb08f1f165c6af8ca501723d3c790467b8b2e088c0de8f4f0cf602e404e8c6b0bd919ee6b68d87050608cc3784109923a04220b2c6ed2c6e0592198d04924210596376833102ca276c163c30d10e9059637680b1029a139c1638171211219d40b2874f0f7e536479f89b6858f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf741e68cd919ba07f4759823d0a6a025a0fec093056602ca02bc02f07c20f64774858b0f72015c779802f07c2162c6c783d91dd200c401580cf016636bc0498db71d65015e01783e10b163a346c783d91dd200c401580571dde07c431988490ece1d8c39e877f019e02cc6d780930f65015e01783e10b163a346c783d91dd200c401585690ec21d9c3b5873d019e02cc6d78005009a3a840ec9354809b08149c0402f809a3bb4017803781b6363a017c04d1dda3bc40fe8eef0a8218e4017802b006e147475081e50ace0a6c06a81c11b5e3acc11d919c806f07f402686511dda3bc47778639005e00ac77985bb00ae088cb4680371d42079414ec60905231adc6d740379de63bb4100861d006d015e7788ef30b7601340fe86511dda3bbc31c802b005e015c4d987f30f9a0a4475081e50ad61084461429180b23bcc01e820101120e14148404d9de207f477785410c7200bc01580551b1e08d40268ef30a3a3a840f2856703823acc14acdb72ca10136778802b005e07f402a8d8f052a08d477786390b7615944d987f30ed60fd43e6829d1d42079445b8f630ad607146d78eb307ee01346ce429d807a01741008088852b00ac2ff84b480ab3bc477783db00aa0a5414dc2230afe5a3214ac5410c72147475081e50ace07047598293847615fa02acee91de23bbc66b8cdb1de60a54750829303ca067c2b285bb069a150431c88c313660e3c1c387f30fee1cc43b587cd0a3e1fb43c188a5038a183434d86d70b1e09a418c8055247e465a14ac03d1de201741008089070a0a44149c2230f6a5a32148c6f711850a2e02c808883fb00ac017820726e63a8407e802b005e081c4fb41e1875a13e207ec1e11da900be07e802f0ca23bc4776863b144107062df8b630ee506862bd85cf03aa432c31040fd9de200bc776863b1d1a08cc2a581a11d42076407e8eb3000716fc2ed87f30fee0fd43b28c7500061c2a07ec02b01233b540ec823301221c2c0ce80331dd20a0c70083ab24063bd2048c2330ec21da43b587310a324d8c77382f101f9015e7798eed006f36bca7783f8805f3bc47468233006e363c12a802f00ae3a840d08eef0c7207c442493430ece16ec2df873d1de63acc05980911ed1015e01782330a9600ac0ec870b0ec21da41fa87312ca6015a0d0d5270055015e067959508fe3aca01bcef11d1a08cc2a5802b07b63ba401b80531dde18e40f8870b06be1da422987310f9e14642ef858f0dd61ad4335890480a73a3401b8ef10466152c2c180df1d420764385874506be1d843b484990ed61cc4aca8ef300a64d647594053883601ac66b8cdb1b6e36bc029935b00ae07042b6839b0f521f1414e829b0f223b9a06fc05d040a1a3a015c02b1a721e9403cc3e10f7d00ae69c802b0f7d01862bd85cf0816059c865862880573bc4015806104465a342bf8ef322be3ba42a48d391c4e3bbc0fe9589009e537c33e40619a721e94778802b1a7201840218078812f24541a18b3280f3034c9178dae80c30f6c7748549005634e411d8eb30b7e018477786390f46013a030c02b04763acc05a8d390ade3bcc1ed8ee907be010c2b88645005634e4016854919b233740698e4b1b5e353c2058ea100a2078c03083851e7e0d6c3d3873500f204ac145819480c300ac69c80d31b5e353c75081e300a2102c2b886450aae16fc016834d034616bc20886b51daa018404b8a1903c60144069854907220e2403980df03821db43b887e50f1a176c13382dc81bf335c66d8295052612043db96011435018600381a119b2337463a87790e561ca40e080df0522009477380610e3a12522b7c3db1dd21524aca87f30fee1dac1fa8f7126ce013c7508eef0aee080c9bf823b1d6602542b7402b9a7200ac3df8e8d03de0f841f38eed1dd20e343a28223229a034c39b402b9a7200ac3dfc0d71b1d00ae69c802b0f4b0374776402b9de23a342a582331a7200ac0f7870b0ed21cc4aca8ef30ece1e943b083f507b63ba41ad804f070a3bbc3df87f9100236bc04a857f1d6520067468233081658b422247f99de23a342a58233005607bc38587690e62565477987670f4a0f6c774804f1dde15c43df824f08761f460698dae8f7f18ac32285db0b763bca3dcc73b0eca15a23d9ceb31c96220448a82688f2f55546c544f98c8a13e23c8c2f11d911e3e2a2856711221fa43f5876b0ec607140008f188f0b4d840018f188e874a7c3b0876b07ea3d8c7e38ea11b5e08144314737aaaa36ba396ceef0def07ec76a468f807232b2341c5670b221f3c3b9467d8c5a4d7a2ffc3850a92368411a87a501b619ec06787f91dda024c6d785ff1d6519ee0188f7306b517fe1d68db71dde26cc779456f9f1a36ba2b4ce8d033a14c60f68ed48a3b08049b244f98ae2081c89f43f987f22962274d0cb142912d61d48ee888ff3bcc6db8dae88af1dac1fa9275042608546d780050a3a17040e28ef326923a8202bc56f00ae0712099c69f026510ee2058f5288675624777435984ce285a1a7c0bd14350c9e0ce8e8c857f02f451c42b38e6e4d82144c6390a8258aa0dbc5250a6618020b2c073094e1eb48428432824f139ca3140fd84ea3b22061c0fd2ac65042057c0af02ca04ac05f80ef1c0232ec11191b70e59030627792e6817f030418680af017e03040b28289018605c49478bae8187) (ReplayFast.packedGroup 6 0x1dfc39583f50fca086400281c4805b3a84778802f03ae00b477785670c720e9c6c78235019e36bc76a80010046392c46881111dcd0e9e0168eef1d4200bc0eb83a703723bc431c85410ace3accb4681c0874f00b4105802e87273bc431c800100465a3428f402d8002008c778802f005a16a42cd83a70c5e18ec7798eed0726363c11a8b3304aa094c103843b03390e4e77883a70c763bb43178ef3005e00b42d685a90726081c69c80d3250636ba1d3c02f005a16a404b402d8002008c778802f005a363c11a8b3304aa0d6e103809181ae34e2016cef1005e0244315862f0c763bcc776857107b63ba42a48393040e34e47af802d070a034c6d7843b1d665a342df835b26ae1e7a1c9c3db1dd215c400080231de23a341198b33049e10ec6d7805381a6014c69c40919d4202441c7c2071a72075c0dc80510002008c778968d04d21e043bf872b0fca071628c81c481233bc4750828b1b5e000401181d71d1a08cc599824f01ba024469c40dd8466000401180571de6037477680fd8c8a03f2145c1d705163a34103829581a634e2145c001004608cc13487810efe1cac3f2851926b507ae6d682291b4906ae0219049035506e604e823b2515013e1c99627009d067e36c92d481fb15c421d409790d22882017cef11d4200bc07e8eef03ca067c0f5803d03722be404b8d8f04a60a540678daf1b6e0a2c779838511850a566c780db1dd9025e77781e515f200bc7788639033e07ac2a0805504763bb475980970b7e0e1434141b99d4200bc07e8eef033e3bc40f5803d04465a3411a81b924b2363a0f5c1e51de218e400080231d1a08cc57c82550f1e09a41c2878110c61cac45b8dae833f07942b38d3903d60a543df81e515f201447788639112a15042b3819f008608ec9fd8eb30e0a3bd42df877316561f9cb1542959de2088cb46823503ef363c92c8cc083d734e4778863903ee1e9207ecea1005e3bc407e81eb1a720a54583863b0c5e3bb40f08ef2852b07ac69c8ef10aba03f457c8e8d04aa0a5477683db00a63ba214ac55d012e0e141d587451dd107ae01780011de207ac3df80dd1dda008c2ae80fd00ae3bcc1c783a71dd200b42a4838515f208ec759835b08ae1e7a0f5cef10aba03f40f58af880af18bc02b41eb9de23a3412784dd0ec21dac9b380d31de603746d7857108763bb2017cef10c5600bc35a82951dde194432485670a8207949a5858f1b5e1fa43b583f503d615b46db80551d66594c6c741eb83d634e214acef10002008c2d3855d01fa2be414a8d39075a19142b294e504a91596776809790c6025a14ac0fd0ac900be3158ef10ad23bbc328864903ca00bc2b680551b1e08d457c829504a515b60f28ef10002008c746823315f2093c6db8daf0ad73e1445b402f8ad234e43df8651005e3bba0fbcd391de21504746823303ee2be43b482550f9e16441ed95888ad33bc4000802301fa159469c83ad0c8a3bb406a8daf1de215742b8959d1dd2539457c8e8d04aa1d141c28862875b3bc42ae8af90c560004011864d1de60eb4ad08daf0516218c01e82548acb157431580571de619143d2455d844608d41198d8f26fe3a322a1c113102d14be01e93fa8a3f3e140f540b38d86451c059451d844602e227cd4e51ddd12d626291dc8903131c90b447f9632008c50043f99806008c53443d387a63eba1fbcb810737008c50f439180ce16c21c7c5571f210e2e41e8963059e269a1c4c5cf23d90e1e2b3858e86b304f424a434d86b2288218cc6790d8d08f6a2f8a1683fb08f40fe42dd89de1552159c501041225cc6fb8f92853b539c12c8afe8537140cb0d423d81ba035c6c44037806e34dc06a8cf8845f0d3c4f041fd99e6036c69e419d833a33cc0678cf8833b034c06b8d468167022482f808c80af3e149b3404d8a963db426e403781ba034c6d5402b8bb63dd4015402f87b6164c774402b812608bc059400180ae3bb40ce8eef009a00bc01580370c7a0f9c42d8ee903ae08042a1838b1d42159c2c887e90fd61dac3d081c500020d6a0cec29b009b00bc3ad8e8d009a3bbc0f880571dda07f4017404d9d1a00bc02685c300ae15c4320819d0446162c8a68865233a0f541f481a70dbe188c3838f45082a3cbc1a88ffc833b00ac017804d00ae3bb411e8eb3006e0a7475081d90c8215c466c8cdd07ce00e4774819d0e8a1d841c28217287636bc20891d91be6508c3519392847b015c776823d005d0a762b88836809b015c776802f00563bcc31a804d04461d6c01e855d0372075c1008ea1047a3acc6c585c1053908f61218036809b015c7768ef30c6a00bc015804d05363bbc11e8eb30b8200dc1f3885b1dd2075c100838b0a861a0c750423d80ae3bcc026829b0c9e00bc7768635047a283a14dc0571dda00bc0158cb3049200da026c0571dda00bc746804d1dde07c40fec0db1b1e0f9c2978ee8809b3a3402b8eed009a025e06a8dae809b015c7768ef3005e00ac0268ea103b2036c6c783e704863ba47598745070a1d0a026c04d0055015e01783e11b1e5944017805704460f843cb4057805e015c015803d07c2363c1ec8ee900620f7404b8ef30c860784777854303fa3acc04980b30cf61cec1c2872b0a3a3a8445b8daf081647642228f7b218d07f601580971de600bc1f082951b1d025e017805707c2363c1ec8ee90062)) (q (ReplayFast.packedGroup 6 0x2e8c04889a5134e26744d4899f29b61b748c94091888e12740488be917e62f1427b83712326043c971409181222fd45f5834b178d068651b8933148228fc7ea8a2880d34c9484b806904ce0182034c05f212e28bc011806904ce24f2034d443004601a413389ee80d30b64865802309d63cfc5e98dd723aa02ec30186910d5a144421d89b100d24bb422d406985b2008c548880b04ce443c52c84031499017e992805f0a0a01a40578a4480d301a402f8505034202bc52041a19e7e14140578a37126628e45688a3e80d3017c220900b1746475c0c98f3f00d229146098c1113562fb45fb84e50cd6432486680f100e610841b8901709721eec087910f179258fc1ff406980be11048058069026b14140574069974624cc6218a4280bf4c9484b89cd1e7e008c84b805f00d2288c36880231e7e068449e8935026a24da0d0c6d1206640bc0c98f3f0952099c349802314b229345b990ab0342439440584ab0176443cb0040699e7e008c84b805f00d20d6c531406980461a4c03482ab05b2116e53088151491017e5398a7714f629444a08ad114b5016e02d805f1eb5115e7dc852680d3008c49c82cd00d1109e273847687430e841ac43ad958a008c4f5439385a60e4a1d5c4ab1fd90e9e16989a487270aec4cc435b86b629da1c8d4fd1e490e3e2c285f086b724fc6218a7886a31d045c4406d889601b2195c4272666202c8e086bb0c5a5252193c757101a1aec8e0858515822f840a68b5a852b029c26c429180e62b5a145d45121ca180c8c34217862e4f820fbc02306720d320c6c18d23f907be1388308838b0c748a541a18da21a4c81c90aa833b138c22d41678046289a086c0d501b633aa06fc023144502560118a14812319ac0864079804627da037c023143101a6271866b09364f22000cd390f4a34e403c800080c330240118a7080af140429a405586a20d4c2f040538b921b7c703402d8b52169c04440058ab24a22000c005005a014c02a82011a72000414987be8003014c0028055005a080469c800106920d0c06980571b5d0006029800500aa080c7778ef10c9218e4434800080ab0014016805300d201547cf8c5080ab00140298ef11de618bc02a8b07000a01846d793810e590186029802d000a018430e8daf019e07da02ac6492702539402a406980d215ec9a488ad05260672034c00100463bc4779862f17063bc400080230c924e042ae8daf1666018611d80cf1b1d014e016800500de014c034857b00c24fc47ed406980de075c7468ef100023bcc31782330a96008c134877f0fca5652029c06f005a0014048857b00c23f6c0d0805300ba0152030c1670ca201846d782950af601740ea90cb00d1024600080231de23bcc3178b831de23bcc317806f03ae3a3411980010046001432482051a721fec26e406f9d1a3bc4119800501222be412a809500de3bcc3178b06812b01bc06f40918a623a32037c57b269236bc9ba829480ab0a546d7402d9de2337466c800500aa18ac03786391dde080c016406f80aa18ac759800100463bc40028e8d045a093c31d86390c5e2ccc7768eef1de601bc10283431a72034c6d78fa1065657b2037c53115f10156002806f00aa02541008d3906920d0c0698daf01221efa04ac05503ae01bc7788eb30002008c0028e8d045a152c0e28ef3012a083c02e834303c30c8c8b640959d66075c778822d0b7e081404a41c584d21e043be876507ea1e120b3c2050c8a1e9469c4095809a34e202aceb32d1a000401180551dde1bdc13484570ef90156002816700aa337466c802c80ab5a340b38eb3000a025412981c5269236bc06a80d31dda34e43228054838b094c06fc6490c9a15dc06f8d391f1a1f4204acef10b7e3dbc7748549038a4d246d78f67012907167b78ee91de219249bf87ff1b1d00b62ab802d1999059e7788eb3000a3a34116824f15f207bc0f88d392a4e3bba037c001004600140e2816704060804b468d391666034c1298daf03c201bc3d241e18c92025a0e2c001004600140b3968d1666094c0e293491b5e034c06a8d391dda078402a41c582ce0004011968d1666094c76a8001004600140e28b1903f607e477793731a7107167798ef1000a192432680df0ade34e20b3cef11d6600040118e8d045a093c59941118caa4fa2048c06302fe506a034c4352699015e0bf947a80a7432c0b3402f9c6a4872016c57726e201a41c840138012004a002c02f03ae00047788ea1004600b400280531b1e08d402b8eef0c7215ac6d788e50121015e6c781d7019e36bc1ad8ef11b1e08d400080231d1a09549a0919d0ec63bcc3bf862f04d1014e75080530372082a029cef100ae18ac317863b1de63bb42b8843b1b5e0a4c1ed80531dd10376111822080af075c1458daf03723a3406e88e51a71001600080231de200bc0eb8eb32d1a16fc0028d8f1d8222641fa8e8d01ae1df469c8269040e22e2002d68d1d663a84778802f03ae001477785670a8218e40e04005800a093c750968d005a00040118ef1005e075c1038d390686034c02b83251b5e3bcc8638eed0c760e3a002d68d0002008c7508ef1005e075c0028eef0c720e4c2b582911a710016b468eb31d423bc401780050c763bb41ed8ee9022217d46d74111ad1a3acc0eb80d3042e34e43b08207064d00162df80010046075c13487810efa) (ReplayFast.packedGroup 6 0x133407343c7846a109a02ac055078d0e46ab58390853b088c14e43c58dd20f12253c01706910eb60b883ac86331a8418c449d8a56241a23ec4ff0c35077e0ef871288ef1b0c70d445b923a238220bc91d082d11262288fee888f00ec77f43018dd20c02073c45101cd10ee2458dd4884f200c39c440f8d4a2432201c489081d0ffe6bc8d6a87fb207c91d43fb89ce51fa0b0c02302c10eae04b8b8916fe46c45be435b86360d6a1d3cbc3004628c203ac08d00ea34521cdc9f500462b3a1cac3732a190e3e734902a86e72074728882486e32b1c01189ec86b71e4c40c80cb208e12bc25693b8869729e40b98b668657125c9b743278352069c4d842d9834e49fc2e642d789be333a169c44b11bd0aae3d682aa8583004440742bd802241e2155c3950b790a4600b839a82e7139c0b941f789ce1e1ca3b41d3805239620d0ce6d1d7905ce92987d50e9a409c8f4416f9b0e08d4770416580462da20b1cfe702dd058616b82bd0582280a078d0e51e8102b62248cf481230d540b2401781e2008c00b93252c6e2df479f80172c6e13ac7bd9097264a02b407880910dca058c0118511083613f40b086a32c1e4de417181f7029a097c48993ed166611f423795f523962fac1dc92b509b2112c5f141619e7e005cb1b84eb1ef6425c99280ad01e2024437281632196008c288841b17d22b2c5e2814d04be0684089891316661d2c34886a92bea1d64607849909ce2e8c0b080eb2ae9058e0118c0915922f9c5f886a3116103d635380ed823a0aba056c091015a03c40fb84eb002e144420d9325212e58dc79f802305b205ca056c0f103ee024427580170a22106c99290971ef658dc79f82910dca432c0a684fb0046074c5fa8be111ce23a4a6b8bc109ce4f4c33684a50b0a0c9c0898697138a1aec258874d084e36e440584b30da61b540b185d701da03d43e280ad06e60dd48b241d3a1960684405881d017a053401182ab094a161448981d30d222f1c33686b8855705340118beb177e139c33682bb0de61bc425b832a852303c40fb8091004613ac00b851108364c9484b96371e7e05ce5f38bf1017a074c0b941f781e2008c00b84eb1ef658dc5504091812203c20e9c371094a13ec08986970f8e466a078c0f1002e58dc50b41a1a2e64bf4ae94173a1962dca078d09703ed01ce53b8023181d01a6605802314e5017e566802313e5005e2758f3f00be425c28893251eae01a40c7830d067e01cc20d8007002e04d44948943126e24d449e89410c0e1b4405e91f71072045440e8691095e542c363407380be01a42758f57067e425c79f9325000e005c04884eb00be3d5c034833f212e3cfc9928007002e0c340c78511083603c4039829102e6297451689e905720c7476b417386164b0c0e985830d961a4415581a102e627d20d0c371094e181c0d080bd063a1c6420142ab84be282a148ca5913de2dcc0b9c2b923cd01ce078909b0d4e1984365858302e6286c03984a706e217c489089f513e61ea43d58607221e409c1d583fc83a717c40d0c25f13bd05ce52c85f113dd03c65288a4714a6279c52686d10c0e02f48fb8115231e20742578a2b207e3fb2034c4eb00be3d5c0c995ff0122068450b405fa64a017c2758f3f00d203c40b989bd136a024418691e512a605344eb84e70dca458c489965f132e1aa40b881131f922d6c0758fe882e703c4034805f09d63cfc0b9900b20661104186833f01221b948b187210e461ab435486b31f9234348e9830b110a083c0e98b5f115e097c4b0417380d2017c0b8833909d60c2c7ab8f970ba103c61a5805f0556479403484eb1e7e03c4805903308360c3419f8bb909ce1b948b187210e4649ec34886a90c063f2407591d302e605340b0874b0e9e47dc842908f182905ce93d8ad715ba0a444598abb094e423c27b82b90e7e31643e240f18696017c15591e500d23cfc0b8849d01e21bac16992b515b903c6034805f02e203c41a582ab23ca3cfc1868c27186605cc57a434b80be0d2c819833f061a402c22082ab09d63cfc1ad86e50e421c8c8b186ad0d521acc7e48d0d23a60c2c442820f03a62d7c457825f16450d6e02f834b20660cfc186900b0882106c15591e500d213ac79f86e50e421c8c8b186ad0d521acc7e480eb1a1a474c1858603110a083c0e98b5f115e02c40ae874b0e9e47dc3d68a83138e2a1a1a5c05f061a05c4080868916010b4e07882d30f861d4c877815d029a02c41858a9885a703c443081af291a05cc61342ab80d2024628280be80d324bc511909700be01a40488a1b23ca108415589ef138e16e440994492a9e278a048c05f212e01a42758e850122296452e869305a62052048c09113de0aae16991e68123161456885f113e901a679f8a1880bf4c9402f967f00d202940348023170a01a4011909700be0aac7eb834b01222df42168023138e1ec439992b716d1024601183a701210d2e03480231e7e2dea16cd5f517150aae09a8068812301cc01195f5166602c48954069a12e017c79f8091147228dc4998a41147e01a421089c700e62b443d88a450e663f5c3298a288343425c087c267012d02461fd805fa64a017a034ca371266290451c8a3f071e279202fc4eb0a2a017c37290cb212e01a42758f3f09fa47540ab8bd31bae121434886ad09b202ec288843b0772106c4d881a125da))) (q (q (ReplayFast.packedGroup 6 0x59433f90f301d6494c3ea874d1872047a1bdc351058e454c201435184da0d420aac51f070205521b1c5a7168909b6010815704da0d8c25c84b30dbe105c8dc830f27050d8e13684310a620dec279967302ae0b1c01188a906c60ef21bdc4311e4e1f542ca82c700461574163802316fa10c479387d50a6213cc3a6826d0e1e13841d58b690d3e0dec5c195e9166603dc8d443ab858e008c8728b6501760eaa136c26d09661b7c0ab84f3077e437c24184b90e5e189c2f98435061e53a487f8414897312cc1dec2c72bea008c599825f170509b60ab82c70046116c25986df0a06152489d83b909e2008425c84e10a1a1f5c3f087d50e9a1f4c887811904da0b4c5bd8b85093e39fc05d83bd21ca03ac5b491a9245a47e45994549858e008c5bf84b90a9212ca2aed101170915262f986df058e008c22d84630cc203dc8b844b98a0a1114163802308b61c3c31287411e0d12ce38782c7004622a400343bd88ca0d54259437b892e14148d88607084602ec95483150309001e16386ed058e008c5c3800721ce0ef2097d113249d001e163802317120594003812f06f6055c1fdc01123590dee163837a825f0b1c2a4400782ca0b1c01080230a922dfc0978b87004613841638b7f000e18ac01085050da20b4c212850d114e22ac5b487d30faa443c823874d204e481437a86f3062a1754333818501760fec0848b7a87f739fc33884b907f50b4e1638746825f112c00381190a061a9c1978b5905620b4c2be956d21363d3c097944e8a93114c2014531858e008c5c3849725010d4616386ec82cb0b1c0118b89058e025c163802302ca100c225869f0042055c08c92530fa600445c39047238a0d44277885508f9100e0118b7f113a2e1a0b2c02300420b1c0b286b50232140c20186a72136449c19782b10aa630741698205106a54bc0a28f4f025f117c09744e3882e10fc277836120de0d4c1f6946b2d1217b2259d4e323c1116e21594f888074e6447a43bd858e1e6a0b2c2c702c90cb67628e3c858f40d401040a18022028208fd1a9166500860118021023e1f6c16384a309c50b1e28280212489047e01080a4806b345406b8d5e8043047c010958f09461f6c3eb908512e200d45bb811f0fb61f543a680ef00420cb4b0784a30fae42144b8803523521b94163815709b650044808b4d061614c2163c32d25821c8c30c88a127b2116a01ad54f0043047c3ed87d7210a128c4b880ef0fc2008401a82c7077a13c45ba926723850ef63ed87d7210a128c4b8817127de2dd201ac32900420c340ab86df060609bc18282ff023e04942598549043a100c30783bd02e2040401a86610c7e06cc008815088070ca40ab8021061a1b7c182811f0966152410e830304de439417f81250a0615740b884f1077a100c3588f588abb1f6c3eb908501de25343ea8595255a2c222a4c329061a055c36f830521ca028c2a443bd877a13c42f4887b0a79152628180a7026e088489d92db0e0912cea9b8171207e00d2255d2130b524f9c2b081bd215a00240ea93b4812306cc29e40218042047c3ed87d50e9a03bc8d48b4106161f5c84284a312e21b8c5bb4021823e0244a0084db251e19840b88bbb064a0082048c11f0fb61f5c84287d5204e1d343e9910f0946138425580ef12e2500426d928f235254340ae866702e202ac2598090896f16fc5b044b38c5619840ab8011118222fc45e8b7520de46b48728b91173602ec33840918baa19842828bb309de41bc2178b91012253d2255c325023e136c9478661004205c222dc9b12392104a08fc4b3064a047cac786e508b612ac25b84132b261524960872317a64f6430c80151b3915265b9949d13a512de08f84b309561f743ea874d2b1e138418584b728fe12ec871898a8957047c192960f1311116e0ab84b3023e1b94192960f2b1e18ac217845b095614c620985150a3f112c6b2451591421c9a255c30b095612dc0b9898a896f2d04a4e896a8967432c08fc4b3023e0c9425b830d02ae1b7c18183050a0614544c487dd0faa1654880817109e244ec05391df130d145692987d50fae16543f08989220205c427884a112f648b433092ea896726341928157096e0c3436f8305023e140c4c487dd0faa1654880817109e244ec05391df130e12dc0ab811f21ca02ec4c487dd0faa1654880817109e21b7c22584e121be12ca25bc11f096e14544ed899b293a276225bc11f02ae439405d851513b6276444e87dd21c619b40b887d30faa12dc3678db90896443c07584ef1fbe437c4db9601137d14564c5811f21ce262208fc2c7131622740b88515130e11d44c6889d02e20c944b486d102ae02c4b5180210cc21fc416b8825093e419c3a8954902ba10940758fdf108a46b44d6402189de047c01092e88a2b494c3ea902702e6263419287f10cc225a418582ff023f112c0ab84ef10aa5a8c974811f08fa228227fc1250652140c353964709f70b4c15844f789421f74330949b0fad107627b8423083913de4dd84291359116e0b8845b1e9a49aa271c7d7210a138a272c4a11cf5116e270850502e2272c22d928489c725c45b444b393022624211882909421c32207c1cd039e112c20744b19da63b52256c5970632145a255c97502e6275a1a8c62b06a10e2e0eb838a88b7114c38a435386a6116a213c0171ddd105e428841681cf) (ReplayFast.packedGroup 6 0x65400c81c5036202f40c1814d22862dcc929811504c603420c1c0071556494c3ea81d9204e57c483740bda022001c00c831505fe0c0c5db8ab116f2494c217814d02261f5467d88890e9a02f40c141c5800e006418a82ff09ce41940e286d103b205348a183b916e6127c48f811505ae098e3ea8cfb07022db20ecc6d109de2154225800709ce2a8c555887710e6127c48f82d70fa61f5433086730e9a543c4bf82d321be2a920e2c91d20ca001c00c831505fe139c5db8ab116f22e54929814d022633ec3ea882b0e9a060e5cf90410a3e03ac90e8fa282570c2c1a48475032a000476a813f1216380414082851d1a500c77a412788ea10940c18071024e207c2d49623061604a41b28349062a4f9c0ca9215025e1a443508a1f0256429c24f8a18825721b44fa8a53004221c452e412786ca10940c18071025628c44f68a6f14d6426418e81c509c60aec41784a50f16292c15085ab024d04ae0958a2283070d940c141af9e4e1f542ca81af125d060e23a89e10306163c5134183a022060a0c5d3312a9210bc52641839446287c095d49d142901c61b28071161601c44c1812b002e06440c78343062a27dc212832503064b2453f418380e2260c095818f13ee109453e9143161904ae038818b0256260c0ca8183058e2c120c5c0711306062c0c88958831701c44c18183031601c40ec8a7c8317062c163895e83b3139c0388169029a0764284876f26d22c320ecc07120222c1457e949d1611060e03889f682a310fc13140d58d9a19a4297866480e30c2c038408d8d4e473416b407182a201c40c185051fb202ba038c98302a2063c0c180712022425c132858315562edc8a18bb480e3260c0a88183031e06449f881d9060a01c416d8d35011a565ca1084431b52035476d43058322063c0ec80710b0609945d98aab1e722eda0ecc98b0b4e25ea0a8cb5502a10736352859882a307340c1815103b2161c05741d982a207340c18baf2022164a0a8c1cd130606540c1830303b204741918305172605421e2c31d177907660e68c5d081e07620e6c183039a0f141638bac878b060c0e6898321260b1c0c58984839b3e7c0e642c5889610e20e6d3f1030614540c193f106860c541e2830308961f7425087d70fc207345bc8a9f197e2dda0e6c2c5224a334c0f281cd1d3d160e1328b72869f076c68d42c3aa92519421784a31279060e7cf93f10306260c0c78191142a289c4978a2505864b0c36889e12176463c39f80bb069e42c47a18a188307260c0c18b550329060e4c1818b27e2160c2dc856d06860c544f08a15143e289c00890bb2a8a1f4c50d8183266228622dcca2713c2163c51245839446160c4f045b19d2a3b740f98d3e8a9324fc1688548864b0c544b2895b12ce4814419875d1e460c944a245a7931a450c4a4459396e22aa40a69081176116460b286cd0d8e5394900458f943e285490f8a208b07287c50a9273144d13e6248814683b3000475081d903ca13e4746456f800e02ba0f1c1d71c56530c0f1852f1a2915b60d181a70bee093a2b5cc37175915a60b88101248111066a18d3b08aa343a022cf3f088217dc27580448acb0f648ed455da17a473a2a4c4df127e12847fb93188a63255c9688abe8a2b2aa44188bb08a132c9c5428b1113fe450c59243c5955a0f145dc44fb99aa315a061c03b0185138e5378a31127642fc53644b9928624c40e2894082a309bc08e82ff082e1a9c34084cd056220d40a8401980322172259c13f000110e608e85010d5e237c435430584de105c35384bf0996133436482b1060a15544c9426f84de5052212c30b27e106fe0a681bf0a0a001c0ca830b068906fea4781be882f1a9c27d4403829a523c4c643c596ea450c5dd434b8696312a1ded15916f10eee7ef89b68773450c5b5410b8946042c7ca92de85b70b6c74543ab8946042c84392de837f30fc4c64127810606fa068c14d09c21b44a79812705ae207441284730196419c068816a87031d3438b851e86f7127c16b436389460b5a193c01512450c0e136817101ee4a1c404426d82e203dc13684e1113a20243378661177205c424b901121360c0a169d0472d4e0b4a18fc00709c22abc181cb7724de2ef2169d0470c0e4f4472b871107760c7c34e869929b9060e21c818285170c8c1a3426d82e2227408f4183a096169c7cc4165a83e14bc0a4411f800e2aba048c2831b7500862f283c50121001e1a880070dca055c28f8182800f00840c18165000e0b1c28184e10a0a008c1a8832711b22b8c05d82d3084a14343e9910f04da047c271828a823f060c1a886e502ae112c281811e85170a2c73f8bbf293a2faa136c4e105a6109428687d3221e0b1c282835115c602ec0c181650dca008c19381570042112c003850309de138c26c961717d1060e0b2818304da1b647eb815724920ccc6eb9247061e22d4181426d800e09b41638023182225dc6004183858e100a0b2c16506a21b940ab851f06a247543568dd721960ccc0ab8f530a2a394a0b2c007058e008c4e2816512ee30220b2c023058e10bc00389c5092e138428487d50b2a157208fc3b92921001e13682c70046047caff88fd11f6001c36f9095180203dc1b190fb27fe2fb208fc1570042046416385030a0a0dec08f93c70d462b8c193907503063d6208fc37b04da0b1c01188fb181a)) (q (ReplayFast.packedGroup 6 0x1bac0c5801906220064036963122dd062e12f8a0080db0c8c1a1811d00323d541c7843705da13bc245806c8263062c3ea90270321023603b8131011a513caa780eb00324c2c6dc87d50fba0d2c0fbd4f306ce2092046d54f00320234085c4ef0fc5023600c807702620234375810b03eb0c8c08e860f0a8e591427795750d6640a4107410b8216391a098c0770dd60b141918547023a591400c81310cc248ec34393e925e2154c2af808d05163d54009957503a240a485782b082630064188906f026105ce7128e59046e357a098c019011a05cc0984183855a10dc17585ed071d05ce3368fdd205245bc0b98b288263391c0da810b85063892046c08d09761b440fb834a811b0b5c0b98c228117500c978877680ef023427f808d2a9e591c5b280190116042c4ef8a13141a2be43688131125a01dc0c14131823a0064046810b0d4e1b1cb2393210b2e0c8c098410b81161a9c04686c70cc2591caa78b6501a2076426f82d70da2250c4fa8a0714a60b3c03b810a83b3128c24f893481171a9c04686c70cc2006404581f503b2136c4a341f586461a9c36380192c8e4c842cb811d02631a9c1588af9082e3e349c581f481171a9c04686c70cc2553c068808b0806136c4ab408b96ca1b44a79882520ce1f6c04582d681a30c8c35386c70032591c9908597023a418c158841703a2337465c801305ce4dea046c58701a20b1c3e48131127a29d425186d1011904c606882c7003204c450441c58a06055c1b7413181a21f24163909b0cc251f44129067058503462c38019038a034415c81d9026208720ecc14d291e25a2098c587038a0ae40a680d10646523c098826328f904c60a684df09ea207441280cb20ce1d44aa985072a924104239846d08e2106c075816b03b202ec09883ba81a3161c0e280190572034459e83230556198482c80eb20821d343ea906f2aa6127c5c742ab8d4e11e415587d50e9a1f2a068c323003205cc068866120b203ac26f90410e9a41bc3ea955081a305cc00c80d116850ae62c381c5155600640b98a8e85570474aa99549093e30949fb9520854303ec83d42638cc2206a10ec14d291e0c8c2c389d509de1f7c33084788263411c36891c5097a180c09841d99fbe10720e2ca2103b2176451384df2a1a209483381c483b3006450441c5885e55220dfc6d106c50646a3e818fa9e629d20c1c4a309be0eac085828505ad04be3ff8ed8825719bc9ef4121a5d24bac09082ac825339d466a916e824713ec33240ad822e37b2047cf89260a4fec83440879262001c4ca4019abea0062038c2a311bd019e05680d301ae352a022ce9f1a4207cc732401980ce048c00c8aaf00ce425c047806700e2129c0c88045002e0d0c18a801906ca262c89181712cee207c043408f86ca0064033801727e2048c022812902562ee45578393131603bc254808f16ed04ae5ef8c4f13b62bdc15d84a9078a528a094d63700cd048e00b86be80cf0d94033830b08ea06541a44067884a00640338baf008a01c400c830302462a6c18f406780322ebc00c9035084a318418f84a11771011600c8a24804314b42cd86a52abd00661b28021212e00840228071103e129c0c7801727e2006403380878632402c00b834327e213f49928855010e18940d1851723e23d3c29e84d505ee174a093d62104e5019e09380710042011400b8343103e4fc4253818f00322cdc04381b3022a53940d193252b9a13ac0c8810109fa04a412983cd0bd6428417980668253049c01080170686129c99295cd03220404178890b1b52033c6c3412780e2008400b80450686207c9f884a7031e006459b80870366068c7a784eb09fa09249928625047613441e784d905e60454a7295cd0322040403341158d1a1b2a043c4eb002e13f49f385a3010e0954126844d079a14d2043c4eb002e13f41f083cf049e069c10e82f72141019e485805b9b52034c69a40458042016caf0805b0042005c9f8804480b706fc0108127031e045400b807127e213f40948183036204bc225812b2476505c043805b041a4c94033956c8307060c09481bf022a01c49f3820f10960ff48d0871a825306fc0108127031e045400b807127e248f40e281b30b5e15cc2ba8129025f05c42b4812e838b060c0df923d0042049c0c7811509d635a427e844b25de3f042aa9429002a4aca0dfcf3f0041060e0108017068504be08086891446126c58084b91251021e043957a8257112c27e92ef1f82005407091d320fa0832094d2ef1f8203847ad4127894e008208ad637004102f603d89b880430d9423a8021025640442c981268043049c003812b061601c405e856d06920654909866102520c5401083730fe1008618185a90d96122c097859727ce0c2c09483150632001c8088021111a000403d8842804355140ec80cb0fa6247c60c8909004102f6095812700e202f40039011003204540d18183038a06fc4a4853105722afa0c1c30309ce0ce43689387030507160038303038a1f4c0658ab103b305341de41c5a4a6247caa48c2508360d8404190f0822b001c1819011022a16b483293e7037e25243528fbf0cc2136a08ac00709ce04543688373270e2a8c24f891f085653cc85387d70cc21a4423d82aa822b2de40038bb715622e542178542817b04ac0938303000e404418584e700e20ce418a82ff0682) (q (ReplayFast.packedGroup 6 0x377413b868a834345ec11540b99c4a38f413e8e5c801f003c0118856801f003c454401d849e56ac0d7400f845e0c340d681a10032003c00e80b9034606941058019035e14ec29b81a7001e14a40d487770456115c3008275051e09e42d486871cc506b60d08019035e06b411b888e835b06841178019035e223c0d381a3034a06b415b8ca71bb2149c6558630834306840d181a5047e39d4449423f8646550a0d0d5430646068c0d2820b003206bc29b8529047e16a430081a084a716a4105423f91ba14ec294868711b6069c0d1866d1d7e089474d41a1834e068c46e8b730bb2068211bc1a3034a06a40d682b71cfa0a5c72f422f803206bc0d381a32299088600881a724fd087675782291dc107d600c8f55035d07a66ba8253035d077e18b8b4683b712847fa947683b30d6c18d8f2883930d6ca5941b5ab1638920d7c8071412001c5478a0900462ccc0128b31141205340118b33035e0c0caac8b41202242045a141af941206bc504962d0046447c59941af800e201a046c08d012106460f48386831f0b4458b418b834e48820c1c13f1c950576540802313b904c611f9270824301e457f411f99a6042e67482831971042635880d185620b7c15740c185e232c2048cefd0c6a18ec785408d8c6618f4781407d98ce4df203bc2c9059a280a03ac2cd144501b60488dc2804b1ef4012806d1449009601280070a0a01f2012c06d003200943de8b40804b0c0c00c8505004a0c34848808d2ad100960128323023a59141818077068a0344aba850509650096191811d2c8a0c0c03b801900ea0304145802522be4fa42de402580ea0c8c00c84ef023a183cb2295eb0a8e112c9df8805054204fc10794b70b4207247a7853d1f46009410f83c918d61362060c30300da01d403b80190ebe030427783030646201409f916f1615030603a8130811f0a0c72e40778f7a01da046c0011daa3a3409f82811c0101de00c806d1682047c5da814d09c2153a03ac323023a1a9c1588019086e449c7cd8c6b030501b63758075206a01b40b8826d035d01d6375806d04da0064504806d02e21bac13681af00ea0234aa7806d02e21bac13680770d1219d440480eb289e3c9c3ea90270fa6125ca7982d713ea294c8fd842b14ba10d4784408daa9e01b40b886eb04da3c9c3ea90270cea53cc12c8a0680ef01b437595c280eb01b40b886eb04da3c9c3ea90272a9e19d4a8c818e80db01d400c8a0900da01dcaa78075011a0c8c00c81912bd60474b2286eb2aea0424047408d80320b1c81a808c811f03ac0ed874d0faa51dca95407580ea40d40478019064601dc090408f80ea40d4163954f00ee1aac06084df0dd61754978810b20de20940ec950680eb0c8c03b8019011e01d4090c6eb0315042ea8686f10cda29e203ac28b0032023c8af832300ea01b403b86eb023a1f8cb2284bf098a4fa42f685c708d24ff40de813f0b42194432490c700cd023e282807d02160c8c03a95eb00da01dc22586eb00320474b22860f05160d0c0478f550026506c277891d2d1655d47d1813f235a083c11785a118f20a62085c50500fa0064085828b064601d408e860f2c8a57ac036807708961bac00c8343011e3d540558013283613bc48e968b2aea3e8c075813f235a0574107874d0b421f5414c87dd0fde31e2047c6eb036901d6aa7807700ea023c282819503be07d41678e46811f01d4191806d00ee048403b86eb09de201409f808f2a9e45bc50190e7140d0486375813080eb01dc03683232bd61bac2828075032a0474b22812102135a2c084412189de0c8c40280eb023a591448e808f003204840da8f55015602e461a83c308363ac491a83ea836b0474b22968b2bd61af497886b10b7a10dc0c183e71979048648e812102a3359c7e995aa82435a2c08e95eb08961af497886b10c1616f4158956d07ce31a203ac4ef00ee01b419186eb003204c403a84930ebe0484a06826f1f924bc465d91b70442357203ac6eb00ee01b409883230032591403a8fdf20de32ec97891b702a101d603686eb00ee01d4098c4ef064657ac2258019023a06d48d7968b2c8a04c4084c10925e241ba098c323023a59148aa81432bd600649b593eb2b32122c35882a9236e1af46ae82fd05f60a52036c06d058e006450486eb00da40d403b83292bd60064098810b0183439400c8f55018248ba0fac5491285077e503892b2266280a0c8c1910faa1d340ed80ef12d1076e820910521c62a620c8c7db0fba25d20c5d15f0fc61314263818b08d232ec41d8f1f01ca51e20c5d40d28064abc93e8308826313bc1bb81b727124bc42ad92eb25d214f47a781590b920c22046ca11142644cc496406d8a0a01b403ec195051501b600c810b00fa01b4041811d0dd60c8cb228077011901b600c806d00fa2be4145916f027e3f7a03ec019021601b403b86eb026201f20b9ce9b1e223a9c75f854503bd01f608e844b003216dc3af8af90b123a5476e8ce10b62076c7218ea280db01dc375850500da006403e80830002042c08e8f65067e5914041808d841e1694343906e80fb00643af8077023a023403683232c8a151caf5807d0dd6047419196450a8e55d4814916f13ed01f600c814300fa06d407d86eb20de50bc978802503a602740b9406daa9e006408580770dd601b4098c1f5051501b604681310cc2) (ReplayFast.packedGroup 6 0x7120c5c011031505560088154877b0044ad143bb80224c3a1dcc0110ab90b6600882d8830f00440c343ab802212b214dc01105350e960088e7087270044421429980220a621c3c01108310e0600885fa819b004406643778022145a1b9c01108f90dbe00886bc86cf004486043658022420a1b1c0111b910d6e008843a869f004473b434b802211da1a4c0111ea10d1600887248683004437043318022460a195c011220d0ca600888d4864b0044ae743238022437218fc0112a1d0c4600890a08617004442743058022471a17fc0111f450bee008859c85cb004492542db80223ff216bc0111ed50b1600890bc856700447a7424b80221732123c0110bf10906008853c833b0b8416f8cd082e7045c7d3412b9e36403a085c2b705a22f12084ce79056e0b24167898e800b0424225800504220c4c1238d0b05d20bacb5083e319a632e41408c8a80db01b408582811c45042e72282871c3901b60368dca821300141088313048e403c68580618ab254e2002c061033a084418982470482042408580050229042e18982230d12383c072865b020a3c6c01d828d0546083c8b7817322ee04ac01189fc821301840ce82110626091c0858108842720244ff410b8d96473c34482df1c1d04261088313048e067403082c502021b2c3448e0f05d20bac07281050076083c8b7847f042614b478d811d021215ec2be94050982133c0854213802e0844189824700c2067436586891c1e0394082803b22de083c16f82410496088c16b865f042605841598b170ade0b6a16bc2470d961a2470780e5020a00ec10781011c6a3c6c08e8ec6858b122c3658689023d01860088061033a0844189800f0d961a8435291f08247075c09142139dba3a1c7578d871092024c44d41cf907a258c58d406184220c4c123824b09de01849788e0f05d20bac2de83d907a2042c172406184220c4c2f582470a5a1b9c16b840d04220c4c1258247002e17ac37382d70a5a13bc0ce82410baa187c0e782130cc21964230829707da1354184831505ca018497f82c504ea3b3a030c3f900d2018426f82cd0dde3032172cd8701b63b6a109c211062617ac12385fd09de003c70782e904260f44834421380221b9c29690a10216334a0e7c2110626092c12384ef033a09041e683d920d21b9c296844b0caa196414b84d902ae00441898223001e005c266821322de073c01d90611f450b5e00b851f05d2055c0e6c19905ee391a0cec011033a15c42e181cd001e154471d853c839b00440ce8571001e15442e1853d1e9e1aa40e68721183e0b8c16f851f0d1241da0e6c011033a15c400785510b8614f435481cd0d8d0ace15989fb056e28a2159c2c9056a27e20e6c011033a15c400785510b8614f435482111e9e4d4c43c8313048e090400b86590cf226c486587210202307c17190df07c60f740e692c5027e54c4467834d004653da0e6c2b3209a16ca0cec2d710be1c7c108819d0ade0d320cec2110626092c12381cd05ae217c00b82fb0cb2198429680eb0446175417f819d1e5e3f441c282f705c9067600b83190b5a0c140578a6d14de297c525849903390c16182830b0622202453243118de220943e092a114ce40b41d6430b924a0cac522819d14850c16011843112de0cac566928107350bfe108852d1f9e078c18c82db017d0bee296855103ae45bc2d98fcf270a0e9418c84470201084e17b8e871d5e361c76c809304263eec94f42f783320cb216bc1cd0a5a084418982470cbe0b5c707865b0d8e50ec8378e3513820402172ce870e8a3b6216bc52d2c423f3a0e6c2110626091c0e68f1b05ae383a16dc023086225bc54042d780220844189800f23e2091c1fe8c7702410b4e3a48a8083c7005c4ee89fb140e281481689fe839b08440f182e505c60b7c19781cc852f334c65c8275199507360088313048e383ca89845f08c24bc400f8223001e005c8f8857707fa0734084933b091a04748b784d9032e0f346b088ce83c700441088313001e005c0f191f10aee042409c8125032d042e08584d919ce0a0c65b41e38422078c189408f9c8e023c71241e38022091c111800f23e215dc08482a9090e123408e82e905d60f8c080845309de4bac7268e2503c60d7a0f3c0170ad5068629383ff03420a141418f1b052e079a0e7c1d7039e1992156c303017d08460088019036e06bc0078211003e156446395130b8617142e484ef093a0e3c1f3957118d6171400c8f4884230ab410882d31c1e403c17482eb05ce214c6628fb685a70ab400c81af071e0b1e1738e0e858b32dc74a84d90c7a0f3474942c3997208c46374211855a00640d78211071e0f9c1f482c30b7a006419842c3803206bc108838f08d605c41128e9b1d2211546ee42ad803206bc8af8867253634ccb508171055a089c15ccd9908023642156cebf1bd2115475a42ab9986089c63642a19e36383a0f3cf1b04e6377c6f3800d05064ff46e741dd89161b1a022c04503ba079c1a74297844e353214ac229052a09dc1e34295846a35c2145c23519e9056602384c702b21f8c082426d8fb209f413b826c84c7098c1458ec304fe3b7a145c263050a09dc765427d9b02089c754426f803208d40d7426d9aaa3792131ce131bde09e46fc424f9ac608c46c0423f80321ddc0d74237995208a465a422f9be24ebc87641ad9ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x3241bf86170b0258947d384b48153003c36d8e67243501a625680bd001e54bc17f821b0612132c26980a9048a094c0da820f027641f2028c049052205f400c80510ac206c403480bd1a2202b42028357004902b6007830f05fe1b2c08a845f06b501a63308017015a0a7c879806903b2285c077897c80d337146e38dc30c722eac4c3806909b60b2c51f429f859226846e28dc70c72261c1e28a3f10de2b22056c00f0202558c22f920f004a207c2028ca505ad014614883168093166c2d18291001e0064028865905d202b410280492a7232941bb40498cc20124182420582fa003c0808cbb1a1a0b9c072845f09321162056c6c3015a509408e9155040a0342056c143200602b2028c05105220a7c0a494e51a150a7e02885a90b5a0a44901829f08be0b0418bc32d1c8d0b060d894e5020a03840a3429f82fa005c00c8e4705ee0914a7a4051853e16a42cd85a3052205f40078051020219e422f82c10566062c24c9563062e00946528e590b96566a18bc5010b964822028c29103ae05f40da823929ca080c02887fd1c8d01466e38dc11b8633fc6de80511b7d0c1616489a11b990b2600b802300f227b4494903d07590a7e2d1830f2a5d0a4600c827a851f0a3c31a863b1e250a3e782862f1e0d09ee00b819883ab00bc0ea4051851e014429c4113801e1b6c2cb811283ab00840ea426b824604820bdc11d0562183c0bd812084bb005c5368a6f2a3a28c2043c017010e54744a142578ade285a0ecc02303b1088e09f819a842f0b1438f417d878e05f20efc017033206d20ecc07913c107264ee807913f505f6187800482d31964ab8416785660c22099c017150a01e458b40bb991a31ec13d8c9080ef008c03b409588e63d8203cc291012a432c05d8023144a059c04a8079061e591c12e802480f301e405d80230592072453d8257061d02ee04a8023017605a4865802502fa29e409986d1044505a60b48095207e40b20b4c169012902ee04a80230176059c86585a9215219848168a2682cf059c06f817d8046076451340bb812a02ec18d81698046432c51340bb86721bac04a816900464f8405d82c91406432c35391cd03c502ee26f802303920cf43ca87990eaa409c83384bb28ca1bcc24f86611446432c35386c514a5025605d809482cf02ec01184e88267137c18d8394822700bc0ea40bb856a044c05d81c902cd044e05d82b50226008c00b813314dd032e07c8458817705f401180170176032c5358217061e29b2065c17d061e516405d82b502260c5c011833900e6137c806905103be127c531866120de293a05dc291062e0ad4089833d0f32419c3c987891fe212bc05d800f201a0c5c08982b508e20a7c13583050046411451040bb862e044c15a833d0f261e248068471053e09ac24f879920ce3fc4257850d20a205f418780cb295a02ec011800f14ca29240ef8661065628842118f4514a905f615a831700460ce4148831d06a20c4c0be905114390d4615a829103920c7418b802306720c4c8069051093e299ca9e8a52863b0a44a2c80de860b033419543018a9a0fca111d06d0c5e4c1a048c30108ed02360468639012107de29583c1060907be51391a51429077653d8a35234a25020dec023000e301a0b5c23903dd05666c18d5704fe3662012ca21012e0c741a88159004a2bcc1818019016206f4578830d0dbe05aa0dec6d106f500960ac8097063a0c0c0128b73003206f40ee8c4d0f961d343ea8fdf266230920eec14d09c2006485d874b28fd06f604b831d004a2dcc0ac830309e243cc0de919518460d8423241bd812e0c7418190f3004a2dcc62584f708cd05660ac8097063a0c0c00c830d0dbe02c40b5ccdd0936363a0acc097063a00945b980eb18be003c1a88303003205ac5798af1037a13943308aef12a203e4363831903ba09cc3528e0f02b20dda0b5c097063a00940b58b72837b0c741a8801915e607dc578416d844605b20d7c2230379068611181a082b3088c0ac418b831606ba259c2230fc505461118150895b1a540d743bd877a06ba255c565035d006600c81ae8953088c25544a78446442a0d5c2230355004e111801280a7088c029419f833e06ba0dbc223036d12961118f1c8947088c98f449d844646da24dc2230bd9126628581ae826f088c09b449790fe06ba243c2231e9111fe111951488fb088c7de447984464a2a23bc2231c0d11d611190ac88e7088c848446d84464122235c223118d11a611187f488af088ca57445584463e72226c2231f69111eafa81ae8887088c990443b8446497221cd5a7035d029e11180a686d3088c1b4443784464aba218c22327f91096111941c883b088c65944198446467220bc2231ed1103e111922e881b088c98d440384464ac2200c2230afd0ffe1118f7e87f317ac0d743c984463c7a124c249035d06c60d881ae848b09140d7430f861e06ba11dc23b035d02de05b81ae847308e40d740b5816a06ba1e3c5f7035d095612a81ae84a309440d741b3836606ba126c24d035d0c4e11183128437086c0d743c594c2008c5fd431d815e28820b6d1b710a6399c2778f2082d7044c0a6816d20820c743a5874d01961f545ad816b123e30c405d8f45184906f60de8273007a44f21bdc4ef20e23f7c330837b15a908966618225195d0f0e04d940a838b173c12040118022) (ReplayFast.packedGroup 6 0x3ea41c480fd1e85080e09680ff223a483c2a9952e81ff005c07f412da64a1b9435186cb212e4824804885881ff13b49fc40bb8b2e12a400c407f81763e2407f80bb034633642a6824502fa01fc462820c80ff133c22884c1075201fc1de83f081ff02ec07f854d003103fe05d82010096225c241820304020ed421e819b089602ec24183b5087e0f64025845101fe325462a8c9b18f632740968639130d040ea218b868177068c2258451090602ec21e825304aa010c94d847d094610ec2ab83b3281e020c22c8103013a330c1368171033600a2136c2291175095612980bb087e068c267844f090613041f98431081a00f41d982fb0bce219c1554253899e130412983f302fa3362129c24519b102ee267848309820fac1f683b1075e1074124402980524a6c1294029991a32644298313017631ec17382870052327c37e8c9c84a706e40148c9c849b10340049212844732dc65c84d883ef0b1c2c541e58c7e039494e41378ab248cc7db40a7814e04dc18041c58b9207120f1c1e3229904de09b800b2ab505a62ac83e702d1078eb46929b1b150786007831e83b3079414441d18a4607da0dfc2cd037d073e226817c804f0694013416b834e05aa0e5c77704a1071606e8018835306a432c8240838308a40e041b19b1609320b7cd6704a9022e1598fe10481013e00389fa804f026403184588013100c2b0843708fa00f404581af2a5e009c0d892ab0cae05bc0278d0918a600240e8404f8806022c0d781b12cb24aac2998437001611f4027846b0389013e0c584430b5218ac0b786b50116075c2a68403039638140278e0c8397062c22185a90c5605bc0d781b12556195c01385612a5e1ad40eb854d08fa100c0e5804f18fe354411380091bc1072e0b781af03624aac32b80270ac254bc23e8403039e320c004416f835e06c495585332cb2022c0b78437001611f413b81cb08d6037413e41cb8886062c2d481af0362158408a41b18a9a100cb50400985da002426c4027835e062c35a816f0886075c21b803d004e002c2a6847d080615842618169039606c42d483cd03b209dc0f08d3d1a5634a4678858d044e34b420b8d2283c309dc31580d71afe013c6be41d9888610dc01e818b080615340e581b10b520f3431586b503ae002c23e864f082e073c0e8804f1bc2089c6a841d19a02089c67641cf9bc6089c6a9410d821a352469e41cb835e130c2b084030a9a05a4045847d039506be045847d08061bf40e781af0397029c13641af839e135426484cf031619dc37f84430ac2068c1ff81af03960a620e7c18b0dfe1be437e808b02de11f42218403039e0ffc0d786a704061b2a0e7c26d039e0bb426c8cc904ee321a0e7ccc704ee32120c5c4370806062c1b58688838b0374136418b811611f420186fd012a0714136408b82de11f42b0818b052a073c18980950ac205bc23e818b052a022c22183ff04060a8c36541cf831615840b7840308fa0a542a6830d039d071621b800b01ba11cc96d408b82de11f42b082950cb206bc04a808a835f100c32c8561086e00341ff81af088600f4106854d0cc21b0c0688125038a073eb509538838b0c34239827b060906fe01182b5146506de52080071809062e173816f08fa100c11a8d8304ee355a0bdcd7b045236520b7c47d02f605ba004c4030a9a06c421b803d0012110c0db818a821b352408641b78dfa0c4c19f84030a9a06c426286fd086e002c22184ef07ba596434483090b52105c32741b18dfa06dcb50951283171bf427783dd0d120c4c2d493b50c9e07841a3417b886e002c09b8faa82d715c40e241658716073a0a6c0170445024617680908287053400b801902860594003816b21ce51dc33688cd179226ac3ea8fcb1b7105ae00c8b8482cb29048738a448287432c0a1414d851a050e00c8b85293a2da2076c14d09c23fea02ec1e300462c745408b0f22862c7a024c021023a014435380d105224554801804900764c5c05488de80a3507c297814480930b7c353811d01a20064010915520060594423817b00ba0744010c291009200840768051224e03be6f694252bdd03b60ec8661002e00640a180ed06e2268c4378bf90cfe301c96483152c1e02fa076c01912fa050c00c82910cc203bc07686051b99050e00c89e5004228fc00b8a3d12660124148866102fa003c72a8e59207a18dc31689251c9e396c33c867f0d02431c06282e5057e368a076c4db01de1f6ca4c805e818b005c4998a3d148a06fc52140ad802e008c03c837112520e6c0df89f2804300841488049048a08e4315817d1caa39646af8e390a823e2a034c2b303160c22010c02100920a44056804902fa194421f8068815b083c105805d02fa003c80e81b505ce0ef412840698092008400691f480430a4403481170286039401083168153323c64b8275192500860348291022e050c07c80e301ca051caf2801b2aae02f4024817d048a158410080a9018a02b495580210caa112463180cf18e102b600786ff242a0d6c32440a982fa003c05483670c261922054c0192556195c32a816b01da0cda034c291017a003c1de8291017a01240be800f00d2083c128808104361162034c291036201a4353811d22aa080406840699bda0a4405e800f08b2006402880a904360bfcaab804902fa12b419b80690612026415982510d4a)) (q (ReplayFast.packedGroup 6 0x62032d6470176001490a86a10916591c90d881f001e005c0cc8065061e055c03384ad06c9019e00783770cc50196b2385a9062606bc089820a800b207c0078005090a122c032806701161b0c33f82db041e011c034408b80ca0014350881f001e1b342d1834880cf019400286a10d4e3c6c40f808100ce122c242800f0cfe0b6c034c10501c60742032c0050d421a9c78d848b090a207c0078065027e020403d82ff00ce1b0c9f392ab0ac2117c04581dc80cf1b341038e0e80cb001435086a71e36207c00b920100ca484c36682550b46006470782450332003c0ab806902fe019a032c00524021a84249800f0d8653ec10792ab080600440104005903e485492786c70d96480c2d182172a5e00140c0826304fe04e40fa80210a061254033806507dd09fe13186cb0b461b1c05e915523fa0084252897284c7060490a8217000a1b1c007813f010201ec07382ff03960b848ab834703ab0c4c0104181801e085c90a80050d8e01040ea813f00f604ec07382ff04c6027404c81811c420082131c1d5027e1b1c09d82170d96003c020807b05fe168c40f82b3242a0014a97924f093a008428191d503020a6c441802508220a3a0eac6cb0b46003c40f82170d8e485413182410cf207d4122802104121aac0ea426380821b2c2d1800f103e085c15986c7242a14cc331845f065207d412280210022082210bd24f0d8e480c90a881f001e4ce437f82db0dfa1be410b921110a6010419480e304c6051c186936d03a1098e09f90df07821b041f542178d8e1bf437f924f2406485400b94f483df18ec31c8eea83bf16f473341dd817a032a0b3c03d0861057617f816682670c4c11c40038a96000a03cca8b00f22c72076c1330392057403c80ed12b9021e12e856f142e07740f78086830b077c52040f39342008c07940dd830a0372101d069064106162398e6681e701e449480f3075901f663282e700f9049614b8ce519720b9cb4740fb861e009a03bd21101c64bd4739405f802e01dc02740278406085c7078027064205f470782e704a1009e00b801900be085c70782df05ce080c01382630ade0614707817d001e31dc12881631f66032c4fb807b284d009e02f82171c1e080c01382a31c1e039400c801704c640dc2b79029041208f2013c65f1c1e0b7c173820301ca05f400c801704c640dc078812503360ac407d802704a1098e0cc808e842f005c00c805f0406154c7e8868910be3df4343827f042e45140e640cb81f6032a10bc4530032005c10b85b503ae098c144ce8706be3b6210bc019070a16ac0818c77042d09fe02f85531efa080c344845310be48ec7e8923d1f9a0e140eb82170032005c13f914505ed09fe00c8263837e15bc17b42179d0e0d7476c405f8406003c28086e521964024129805f1c1e154c7e88689281a217c91e868708be0ee410b91d5183e0b8c9fb837906224b1420383b080bf080c372825321960064007801704c6154ca97940d10be0d3c10b91d505c6191402f827b832e0c5a131c2030dca383c129c0e505be4f643904203a01e154c0be8d0b1efa1bfc21c406580ca0e8c204838283b7076c7c441df802e24941298a4482c329040b08bfc81fb140c131405f8dca14043448661001e077c101805f08be13641a980fc84df401c6ec4263802e06646508c8f0506325a0dfc1bf14820aec5144253a95628f20edc5ad0ee9017e00b802300f227c41b8805f03b6278a127c143148501ce00b8c05028601ca11ac24529ca056411a824f01ae3412127c24502b25394127827901ae340a11ac24502b2539411a828504ee035c6974235848a0564a728235049f035c2874235a9ca09fc06b8d268463098c11a8158845f0cd42b741618046005c0db81611595080e00b8199119d05ee7aa820302f6094c6c74203846a3bc40048f15044e3af41738ecd04f23b820fac1f5062506b611881ac83eb09bc0d382031a1608bc10181a703ea027424e4231846208cc6c28275049d09be12a81a704060b9c18981cb08da37b4aa7826d84be009212ac1a7058e069c1018e971bb20a0c87641a784060024136825504de069c11a82e704c509be101831304da095413d800908fe1b340f3826f1e2909b6189854d0012003c251843b0a4614941b1826d04fb16f40f3c17103ce19d4337830314ed09ee27784b284db10ec18980090aae080c13d840104da3c5213dd3f51e2e0092136c00904523afa12ac20302f6094e00482e71b32361c13c8d82834f089c11a81a68407084418941a79d76069c6f287d904f23aa407280470a9a16f408241a7850a3ab20b1c0a30132072a0b0c96f1809057e34484531c9a057c712946111fe48f20afce251c9a518468a8d1f1ca9052e58b802313fd024617082e7012104b60d181a70039043e24984a7093a0512085c5970481040e0b0810b16360aec58740ff8332013e0278b1681fb003c00b83fb08b62f9202bc4eb00ad039ea7286ca80af04b400b85110406015c00e816f0a02583c1e7853480af1a8c365911d0ac2080c7ab8511025a03fc808800f212e1a8c00b8501068a0c5407e859b0b5a0e9415e805703d202ac0218f21264a0f3c26c814b02f2039c0c98459243a03ac087937902060d3455084e702c6057a02bc389080e015a07ed11d0ac2003c288812d01fe425c351801711e6110c24b852d074a) (ReplayFast.packedGroup 6 0x79c70c8ee504ee3b42034c04905ce342a033c04504220b9c1268d0a80cb003c0334049808a17240078065042201242f780050202019e18c810a80cb0114028c7010dfa41fa024c04500a21094161804880a30114212868903ed012602284ef08960bbc2e48476808f011400483e52ab5011602280090092011c002800f061a0b9c17082ed00fa06b408081f508960c6422f86810b2e0e02022c045008d01261708047008a011c0028017068e012428181948093011c186834703ea001417680490aa6002400783ab02020082024c2ef002e1924328819508320f3c1ef8503083e0622023c04703163d54023830d281a04c2023c2c7005a00642a6830d05ce069c0dc823108fe19240ef8416808b00b4163803b00320b9c366847f046100ee00c8d5b0d9900b61638239005a0f2406e8312805b0b1c11c8313005a02ac163823909e6029a016c2c705de0b9c016846325360562016c133058d0056b0780148043342ca9c900e802b005c01680150042167c0118005033640dc043402d84ae0052010c021000a040400b800503363732010c005002a15bc497856f293d00560028017032e005408080f31b99005601680150392005c002819700760c4c0108e25008a373414380ad018900860be8f891f1e08e46af8e3904ca019200ac017000a065c00a804721e6373418980211cba0a147234015802e00140cb801521e607540364015802e00140cb8e2503ae114c00a402d88a6005c0028197005a01240eb80471c4a005600a8e4d26720c4c1af4047802e00140cb883b008e039471e8051086e0082028cca31cb90126016804511da507c3664045802e00140cb803b0626011413d80050409011600b8005032e023a01dc0050cfe13c499c92eb1f1202e2016c017000a065c95f8005014900360068017005a0014084822f01da065c99e81fb03f22f2c72a402d801a05940819003002e432c2b7819880370034016801b169e403a016c02302c200b41688068803705940118103023a003400b80eb0036383c08f802d089600ec58d808f027e01c4022403b80460b440c784a1009e48dc540402d802e008c0b082d1031e376c58a401b801a115c18780230206432c05f856f00e6050c1688078801b008c76a800d02ca040c08e801b00a23bd41428e0111da3bbc2588b1b03fe060c69c401b801a3b547468281005a3802006ced50036003477a86c704f20a143508ec91e363802006c03b1d1a4feca0f800d0af100ee13a8281054a3b2200dc03b0a0a001c48b8ed5213604740288e8d0502006a01dccd919ba3b5401180af00ae1a8c0a582b7059e0e9c4d1909b023a014446f95d8805b3a3476a802d015e432c081402d82ca008c0038e4b027e34e40f98b1b12da2a0200dc6a7219615bc0578cd919ba008c08e82d511be0c54aec82d2802b118422e92eb0171001601d8015005a001400d811d00a2449c35380b30cb2003c02480d105ce15dc0fa836f0396004c9b8402d80360054059803b002e19fc18682df03320a9a00ac03b003600146f6800d27f602a400d803b1bda045c0068015284a02cc00b80d501de05140cc802d00cd035600d8005007637b400693fb05ce196400780d500321b2c0fa846d0d4a0dbc0e540d5803600ec0598017033203ba064c25111061942059d035000a57fc07840a98dfa37b418782e708da072a048c6391ca90226aff856e80d303dc58a403b800a022401d801b0032110c06486610152342a01dc01b000a022400c8443007601a42cb800f0cf21a0412082b306de02440a2811b01650246225801908be035410f8091093a319206ac1cb1be237642438275046d02ce00780690b2e00ec0a2848d003619e41c940a981d6006400b8171055a096410940898036001400b803b1cd6507c064823d0ade017600b81cc8077001401d830d053a0c3a01dc005003614bc68580690036003c01d904b087e0d2a01dc03b262e04fc09d80690b2e00149ba80f5003614bc0648661001e0c9cacc8089020a0164340845f22fa0acc05480b301aa017400c849d01223562064c0690036001400780170d46243c9078341064a186480891d5033203242c881b5024e33da034c0690226006c00280171cd6507c07f86a323aa073207fc01b000a005c0898e6b283e07348fe8017004a45bc13380fe8227044c18781130032006c002852f002e342c09380f10399049e01d813b0036001428086a30d96154ca9780b282270014234830d03e9006e00d8019000a1b3422a86c70d42426c09580190d9a1154707401b8226006c7074113a136044c00d900e8227588478d410f802e0664036401b8036426c00286cd27c6003409340f18ade08f205dc01703324582045cd950c72364a040cef90c723bda00dc01b0626001436688ed0469019672687ff1cb1006e002909b0d8e1b3487e86a1003623b4150401b828a53946e882e704e60c3c00d810f034209ba002c00500ca1b3487e8145040e403a032c005243a207c007801700ca022c05d80830102044c0be80210a0605fc0ab95ff0ade00940c08d0b05d6196417382df01e2072c41f81631106116470594f129ee10bc12e4181801e539407385610d420ddc08a417f800a019404580bb061e044e18984750dfa1be40ce90f504d902ee0028145227a046408b80211bda0024685408b80ca01a6186806783ea))) (q (q (ReplayFast.packedGroup 6 0x9c01e81d28037004c00f8003001a009c010817d1c723894a308e5926b2006a010c013003e000c189846d00521b7c23183d507ce4cfc2de9211021d007e122847d25360c4c36f84628007007c0be8013002e066400a8005001a009c07d916f041e013c02f8eaf1d0e3b841338002803f004c9b683130dbe05b40098015001a005c7354013802a0014013800f0032004c00f833f061a07d4012803100560fa41f385ef008200847be923b02b9009600c800508fa4a6c2a6827d008d007e00c8015001a007c23e854d08f2077c0a4401f803211b400a8005001a009424e9211013e026c2779155028e1234a848e0f003e00fa00ac015003211b47d8830d005611f494d81ab0076079c023402b8062403c68583e902d1009600c802703a64a6c99e4015804e005c0cd8015267a091494d81d28037003468a817d09ba396200ac0170336003465d81011f661274229824528c2389405c835f08c23932006c01b001a00e400a814d004a3ecc18b4025803600540a68039011e011401c800501f6006c0068015029a214c0be8027002e01740e6802b194a396472a82e9219618e417580c90049017600d800d002a053402e80990785017600d8015029a003c0c382e30036003400a814d001e0014429940b00b2032c34486f900ed00ce0728316802b00e4685805d1d0e37f4019804502fa3b8401c8e87004e3abc00d82df002a03ec3ce8edd0ef207c48b4405d808a05f401c805d1d320a0470a405d8072342c022801b004e017473782df1d1e005419d80fb0f3a3a541fa81fb1f490176022828103da009c6f480391a16006c16f8e03002a0cec07d879d1c220fd47d240458072003400d805d008a0c4c253812502b61b7c04f95d709e605b411182811911011601c800d00360114189803d0dfa03f2022c0390036011202ec039001a006c0138cd31d5e3a1c1168ee1007a01160e7900e807b0c4c37d816c80730034013824525360874006824529ca009c01e803904523ae201ec00d048a4a6c23e804704f2006c766831305d6118a01cc00d048a4a6c23e8047050a09e421d85230a42006c013800f045218e46f48eab06260baca5e956706460092006c01b001a009c6bd8d87007200f4a7280511b2605f46ca808b009235bc10093fb1b321b340228165027e357a024c5bf03f6159c0348214807300346c38d6d050209d46ab8d8301ca40a46af401b801a009c0078019003631bc6c380391ada08fc14182751b3208ac37e82e925e601841d582108073006c00c803d00a1006e00c8039003611f494d84750a9a011c23c81df06d20c340f34047804e3afc1148f148037006c01fc0310031006e1f483e70036008680782031c1d006e1f08019001e156437e82110bc6006c010829702da127426b946b0756399a018c02721da39b488d402ba84a4cf2010d2f300ca54e200dc0211a160194979400d801a02ac013838f001a02ac013817d04a1003601f803d27f602ac028801929ca00340a6802b0d9a006c02486391e220a14708401b80ba00ac2df800d012600f401f81bb0a7e3e2405580510032006c024402b815600f40288019001a053401f93fb02fa3c540238e14801b0174a7280ab007a01440be803f1f1206ec29f800d1cb2395472685bf0c7200c4015400d80ba024c01e803f037614fc7c493fb015601440be94e5001a3964036809100cd01b602e80ab007a01440be803f037614fc0068e590b7e024c3758b4b0bb9003601f80ab007a014400c814d001a0122033c02302fa00640138017096e02ec78a81bd000e02243368c0480bb009c01e803f27f63afc0558051003238e40a68de9008f0a14024403f815600f40288019004e01240238cc3198a033c6d380591c7205346f4828504ee3afc755865905d2017401f80db1d6d017600c814d002e066c00296a11ec100fe1d483d7079600fc3ba84d9000a1be4aba4051886205ea023d4e5044e05f4028862b008e017431c863d1e0a05f400c8017019e39646da840b088a020c0cd405d8c56089c0be80190126005c78696530c760fd478080cf1caa36cc0a6840b1c22111457d83a901010146028822702fa024c055804903ae539402e8f0d0ace01a410c851b00cd01a63bc83f50e561df40e182b504d1019e2b3806704d202143c082bb0fda0642033c023059a0ad40e3819080bb014411380ab0092075cb2987790ef60fd439587310efa09a415a851903850146113817d01260804a728ea31d4a18e42a084b6803700f40b293fb003604fc02880311eee176a028cefb050a3822024c0271d5e089c0be82511dc2539476e863900923e2409740499dc2150431c81d704023a7c2b381c0808b3f0c6ab401f8dfa007c09b402d8882035c15c4027808a0c3c022823905ce342c022801900a2012400b9245008a0b8400c80150472009c016868908c2012422584530722048c14440518092011400c82e70472005c13d404985ce0b840248051001e011400c802d002a1a2410d80cb00ce08e402e4067a1ca018c1544051808a0b9c11c8d0a8093011400c802d05c20054344844b247608e401393e704d5011eac18f0f0c5e3c32022c049008a11340248009008e3d52024c0450059011e022802d008e0114170801525b604c2023c0470dfe4b9c04e851c808f0c4c022c04504860114028804905ce019c0348009008e) (ReplayFast.packedGroup 6 0x14c036809f2556029c0548657091213e4903810501c60f4ca7d806100ea4d340158f52807b012c00c8f8900fe13f484b84eb0036013402b803d00a601b40348099013e063405380a901ca036c2478105010a038c95580ad0cae0f8c046403d89d600f4288406b800601ac1f8403d8ac6012c0618019009a3e2427e81a307b600f42308679243a0ff41c3403d89d641cc7ab813f0079013684b801b09fa006403c8563009601fc032866d009a030c2c2808920e64f0409c80771e21022600d80650b0a158c00c923b1a2e109a03bd2a31a2d01ae1e080b2804b3e241aa806b040201b400c80790112106c1ec80252662127c3eb87e10f5a01dc1cb847b06ea0084855802903b2017a044c06d01a6393a042c6c9017e125203bc39908de0e72039c0e908b101be03a80a30219002e1308020800f001c00540679b32350c06c8f0880073ac400d80670ae2000a033ceb1051e006a00fc0650cda011200bc01f0842005a007c007001d00d68a8830a804748940a0811700cd00860038020801f099c010400781ce003c003802300ae01dc04e400f800e1414007806500ae02ba007c0eb000e425c35a806f001e3f049c6923b0abe345c01a400f800e425c00d806f0b0a003c16e8426801f003c01ac007212e006c01a806e801f01bc225800709d613f435a80e70dca44540759097001e030468b92a324760384974813903b901be225800709d613f435a80e70dca4454075800f01be0374a06806f1efa0b1403980850112032a042c00709d6025c068406f800e0374029809909d6034407386e505ba01bc09f80850666025a075c07701cf04d4003409d813a0292072c491027a02a2064c3bb0191037e02993c281bb014c9c640b9813e1b22044c11b0171001e01180070111036e04b92070151005e215801681af10b400f40d588520092069c42b004902ee05d801a801b107400640d18132144a064c3bf0191033e84b801a819b0f1c00d40b981721252053c0a7015103260538414815b12244104007800e02b204ac4c10129006600c8446818b0e1422240c3870a0db2060c3850b6d014e1b08052817f0e7c02940bb8b56014a05cc37d00a502ce00782408023069400840b183ae04a2056c505004d027e2d6805280ef006403b4099887a014a001c00300510186325806080cf01d411088868033019c006816700310256267807f07d5023e0ba817702f2092a033c4f300cd022e328801a80f3027c5124061811a006a01ac585084d005e04a802314ad00360068061002e00dc04c84790069013679f8052802f00341f08060801b018400680430372103c014804d01a6005a026c22900990186020807900c20a2c12d825f016200a404783d90c8e022a055c43f00a5022e21f808b00a502a61da8052814f0de402940a58d120112005c00b037d027e005814e813b002c8bb409b8016066204bc00b032502560058bee811f002c51f408980162e02043c207201e16a410387af1a15020e07c84ef01960ef47bc407d80fa019203fc44b00fe1dd2037c3b700a501b6041805280cb037c0324069a1ee014a033c6df00cd01960058b8480a701bc0058b7a808f002c09040278016009a020c0d7008d00fe0348005071a007a01ec04701ae0012015c00f0d46015c280810706ae1854308904b241e1b1c2d483250c8200ac066803d0202342c7c4943107dd00f6363802b089200f4685921100e100f600588ed01ce39aa004c00b001100e608d8f92804b002c1fb40218016285a00dc00b012d0066279803900360084029400d807e0192005c00b003200f4006808905e20bcc17a808f003a3edc036400d9a16383c01280710082021a005c00b0372003494d800a801b003400c4003800607ba049c0030259024600181e4806f000c01b408f80060892045c0030865022600180c0810f000c0a840858006030a040c003095501f600184b080f3000c0fe40778006067a03ac00303d101ce001841280e3000c0b7406d800606c2034c0031dd1019e001870880cb000c746401d80060072030c00319e5017e0018e2880bb000c71f405180060c1a027c0031c5d01360018d24808f000c6c7404580063bd201ec0030685002e0018019007a10c400581c503c500fe1198028807b05ec00c403b800659446c740398006337200dc01b088d00d6001875a8063000c3ad83c68003000c000402d870a480a015c553035100a60018ef0804f000c493400983360022012c0030806162c00184030d0900860018cd8803f000c776401b8006453200bc00303d5005600195ab0802359a009c0031c910036001968c8013000c72540059a72000e00680270006001400c838f00a205ec004854d084a0f940168170800b004c0018027002e066c0cc936d000a00542b7801b0626055c36f8021004a007c0c240258026005c0cc819b000a00840db801b06261b7c0ab80150ade04640018027037e0b4419786ab00be0c243078005004e003c27982470eee0254381402184b6006a00fc47322761ddc37e83d12c5d006e187801707ee004c00b8199002a15bc0cd8005049e01d4001800d1b0e035c69a40158026005c0cc86e50336046400680271362094c0a240138006003401a40038036004c00f8003002a001400681491c4a003468a80271c7200840be830f28c239647e885bf009a18ac0af4021994a)) (q (ReplayFast.packedGroup 5 0x152004c00f0062000c0024007801e001c0678003002d001e00780bb000d000e00180078016011a001c01f001e000c01083e1016a024c0048013000e05240ee9211022e051a003c0130012000c1f08021012600d400c83df016e02d400d809b0a060cc4003820f0412225c01180291d3a217c83440078042000c0d980b707c2024c05a809b0026002400c83df0036001c0118115041a000c01080b707c2024c05a8331003616f433c8010800f225c04d83310a060094014906901960444a0180391f8a0abc003805a805301e4032866d0149009603c80650cda119405240138012000c01083e1012600641e783df016e02d400d807b08b21144009809b027e00ac232815300760bf432e801d255606cc0f0807c802700240018021016a0f8405b809300f61164012820704760804014804f00be004c024805c804b00cc99e401b80420092000c001003500f685a801a8077021c00d40318062006a01bc3fb003500d621a801a805f184c00d40238b52006a002c64d0035000e0018021086a0f1c03a803b0082008c002402184b60082000c3c707de0004038402d85e20072012c0010101008e0518059018d0006000801fa12e000e007801a8003002401e8003003e0004011802d000200f4012814702e60522016cf8907ae158c025801900fe00bc0168461013e0452017c09b0232068c90e8145011e01b41b980c4804700047c4800307960f5c1ed83d9007a158c025807f034602ac03a80c3005a4874011809b0056046404782fd05f203a416c40238002000c055802d1f120f6c1ec803d00960094011402b8136140c04784d88003007c01e86cd29ca000200fc01900f201943368045003200ac344400380060064017801f00f100be0018f89005e01b404f80b9091e02a2017cf89005e000c2b1804b0346030c839808300f602f401a85a929f6018c01b403581ae006a017c003007a158c00c8f89034609241e383f9005e00d41b286c6806b006c03c80650cda0354784402f80f201b401780650cda019a017c3650171000e2b1804b00323e2403f81a30006092401a86890186076c01792ab00da02a432b810d0912481c05083e2806b000c1fc85631f1200ac33c881f016500ae01e80190ac648cc088923b009a0002001c563003200ac7e8868924660444a018003009a00f40258f8900fe00d491280531f8a00da026c03d004a0134029c503013500d60d18053016a0ef401a81530135014e0d1848100de01ca026c03d009601fc0d1802506b20e840aa809a8057000c01e8f890096158c0d1802b018600b42778679243a01ac1de95ef0136140c1c3402b9f12000c025801900fe) (q (ReplayFast.packedGroup 2 0x60078009000200340664001801e000c0028157000e00240d1800f000600f42ab82b3012a140c01782410002010c1e9829300a209c4a72803f01910006001817b000100260078003000e055c00c80310126007403880370012005405b800b0aa605ac35580b1008e008c344400b8126383c048802d0776) (ReplayFast.packedGroup 0 0x180010042003c066808a8003000400780cf004d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31264 : (runProg 6 (evenMask 217) (s31264,get4 s31264 0) p31264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h30 h64 h72 h78 h87 h90 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z5084 u78 78),Z1018,Z1018⟩,⟨Z2020,Z5778,Z2020,Z2020⟩,⟨Z2782,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z181,Z4220,Z181,Z181⟩,⟨(R u26 Z1321 26),Z5198,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2225 43),Z6210,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2986,(R Z7448 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4604,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1514 93),(R (R Z5331 u23 23) u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6751,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3204,(R (R Z7836 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z772,(R (R Z4972 u23 23) u87 87),Z772,Z772⟩,⟨(R u107 Z1828 107),(R (R Z5546 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z6988,Z2626,Z2626⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u8 Z2056 8),Z5810,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2835 u87 87),(R Z7303 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4374 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,(R (R Z5225 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2248 43),(R Z6288 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4718,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1598 u23 23) u29 29),Z5389,(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u113 Z2506 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1867,(R (R Z5572 u23 23) u87 87),Z1867,Z1867⟩,⟨Z2667,(R Z7062 u16 16),Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1130,(R Z5154 u78 78),Z1130,Z1130⟩,⟨(R u102 Z2089 102),Z5861,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2867,(R (R Z7354 u16 16) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z344,(R (R Z4411 u23 23) u87 87),Z344,Z344⟩,⟨Z1420,Z5268,Z1420,Z1420⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3078 u64 64),(R Z7691 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4919 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5429 u23 23) u87 87),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3433⟩,⟨⟨(R Z957 u23 23),Z5042,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5665,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u49 Z2694 49),(R Z7177 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5179 u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2201,Z6012,Z2201,Z2201⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),Z5299,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4948,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u102 Z1768 102),Z5504,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2557 113),Z6933,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R u24 Z994 24),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u102 Z1985 102),Z5754,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2762,Z7220,Z2762,Z2762⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2029,Z5783,Z2029,Z2029⟩,⟨Z2801,(R (R Z7277 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z190 u72 72),Z4240,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5205,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2995 u90 90),(R Z7457 u30 30),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R u93 Z1518 93),(R (R Z5337 u23 23) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2457 u16 16),Z6760,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3208 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z776,(R (R Z4976 u23 23) u87 87),Z776,Z776⟩,⟨Z1841,(R (R Z5550 u23 23) u87 87),Z1841,Z1841⟩,⟨Z2647,(R Z7003 u30 30),Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1099 24),(R Z5128 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2066,Z5839,Z2066,Z2066⟩,⟨(R Z2839 u87 87),(R (R Z7311 u16 16) u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z244,(R (R Z4382 u23 23) u87 87),Z244,Z244⟩,⟨(R Z1407 u92 92),(R (R Z5230 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2252 43),Z6300,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),Z7584,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z559,(R Z4904 u78 78),Z559,Z559⟩,⟨Z1604,Z5412,Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z6832,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5019,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R (R Z5576 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2672,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2672,Z2672⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z5159 u78 78),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5869,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7365 u16 16) u30 30),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4417 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1424 26),Z5273,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2319 109),Z6520,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z4923 u23 23) u87 87),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5449,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2528 49),Z6895,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3439⟩,⟨⟨Z970,Z5046,Z970,Z970⟩,⟨(R u109 Z1936 109),Z5671,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z7185 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R Z5183 u78 78),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨(R Z2205 u108 108),(R Z6068 u30 30),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2957,(R Z7413 u92 92),Z2957,Z2957⟩⟩,⟨⟨Z455,Z4563,Z455,Z455⟩,⟨(R u93 Z1498 93),Z5304,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4952 u23 23) u87 87),Z724,Z724⟩,⟨(R u102 Z1774 102),(R (R Z5522 u23 23) u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2587 49),Z6942,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3496⟩,⟨⟨Z998,(R Z5066 u78 78),Z998,Z998⟩,⟨(R u102 Z1989 102),Z5758,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2769,(R (R Z7226 u64 64) u128 128),Z2769,Z2769⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R Z5099 u78 78),Z1042,Z1042⟩,⟨Z2041,Z5787,Z2041,Z2041⟩,⟨Z2815,(R (R Z7286 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z194,(R (R Z4260 u23 23) u87 87),Z194,Z194⟩,⟨Z1365,Z5210,Z1365,Z1365⟩,⟨(R u107 Z2239 107),(R Z6250 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R (R Z7473 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z528 43),Z4680,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1560,Z5358,Z1560,Z1560⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6766 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3232 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z822,Z4995,Z822,Z822⟩,⟨Z1852,(R (R Z5556 u23 23) u87 87),Z1852,Z1852⟩,⟨Z2651,(R (R Z7021 u64 64) u128 128),Z2651,Z2651⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1107 24),(R Z5133 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z2076 102),Z5849,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2846,(R Z7325 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4396 u23 23) u87 87),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1411 u92 92),(R (R Z5234 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6316 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),(R Z7601 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4909 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1611 93),(R (R Z5419 u23 23) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2514 113),(R Z6843 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3328⟩,⟨⟨Z921,Z5024,Z921,Z921⟩,⟨(R Z1885 u108 108),(R (R Z5580 u23 23) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2676,Z7165,Z2676,Z2676⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R Z5163 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5960,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7388 u16 16),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u8 Z357 8),Z4476,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1428 26),Z5279,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2323 109),(R Z6556 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R (R Z7732 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4933,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5478,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6910,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3456⟩,⟨⟨(R Z985 u87 87),Z5051,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u102 Z1975 102),Z5695,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2726 113),Z7191,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4196,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1299 93),(R Z5187 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2213 43),(R Z6108 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,(R Z7434 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z472,Z4575,Z472,Z472⟩,⟨(R u93 Z1503 93),Z5308,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2361 109),Z6720,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4960,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5527 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z6960,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3503⟩,⟨⟨(R u24 Z1002 24),(R Z5070 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 Z1993 102),Z5770,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2773,Z7246,Z2773,Z2773⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1067 u29 29),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2048,Z5801,Z2048,Z2048⟩,⟨Z2821,(R (R Z7292 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z221 65),Z4312,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1372,Z5219,Z1372,Z1372⟩,⟨(R u43 Z2244 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),(R (R Z7485 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4704,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1579,Z5378,Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z6788,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3237⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5000,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1860,(R (R Z5567 u23 23) u87 87),Z1860,Z1860⟩,⟨Z2662,(R (R Z7036 u64 64) u128 128),Z2662,Z2662⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,(R Z5150 u78 78),Z1126,Z1126⟩,⟨Z2081,Z5857,Z2081,Z2081⟩,⟨(R u24 Z2853 24),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4406 u23 23) u87 87),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u26 Z1416 26),Z5253,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2310 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3073 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z592,(R Z4915 u78 78),Z592,Z592⟩,⟨Z1625,(R (R Z5425 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3373⟩,⟨⟨Z932,Z5036,Z932,Z932⟩,⟨Z1890,(R (R Z5584 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2680,(R (R Z7172 u64 64) u128 128),Z2680,Z2680⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5174 u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2177,(R Z5989 u92 92),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4496,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1432,Z5283,Z1432,Z1432⟩,⟨(R u109 Z2328 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4938 u23 23) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1746,Z5493,Z1746,Z1746⟩,⟨(R u113 Z2553 113),(R Z6917 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨(R u24 Z990 24),Z5055,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u102 Z1981 102),Z5701,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2749,Z7198,Z2749,Z2749⟩,Z3761⟩⟩,⟨⟨⟨Z165,(R (R Z4200 u23 23) u87 87),Z165,Z165⟩,⟨(R u26 Z1311 26),(R Z5191 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2221 43),(R (R Z6168 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2975,(R (R Z7443 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z489,Z4584,Z489,Z489⟩,⟨(R u93 Z1507 93),(R (R Z5313 u23 23) u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6739 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3191,(R (R Z7829 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z753,Z4965,Z753,Z753⟩,⟨(R u107 Z1815 107),(R (R Z5531 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6969,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3521⟩,⟨⟨(R u24 Z1006 24),(R Z5076 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2006,Z5774,Z2006,Z2006⟩,⟨(R u102 Z2777 102),(R Z7253 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R Z5085 u78 78),Z1019,Z1019⟩,⟨Z2021,Z5779,Z2021,Z2021⟩,⟨Z2787,(R (R Z7271 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z187,Z4226,Z187,Z187⟩,⟨(R u26 Z1322 26),Z5199,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2232 107),Z6216,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2989,(R Z7449 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R Z509 u90 90),Z4608,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1515 93),(R (R Z5334 u23 23) u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6753,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3205 u128 128),Z7837,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4973 u23 23) u87 87),Z773,Z773⟩,⟨Z1833,(R (R Z5547 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2628,(R (R Z6991 u64 64) u128 128),Z2628,Z2628⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2057,Z5811,Z2057,Z2057⟩,⟨(R Z2836 u87 87),(R Z7305 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4375 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R (R Z5226 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u43 Z2249 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3031 107),(R (R Z7560 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4720,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1599 93),Z5399,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2507 113),Z6807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R (R Z5573 u23 23) u87 87),Z1869,Z1869⟩,⟨Z2669,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2669,Z2669⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R Z5155 u78 78),Z1131,Z1131⟩,⟨Z2092,Z5862,Z2092,Z2092⟩,⟨Z2869,(R (R Z7356 u16 16) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4412 u23 23) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1421,Z5270,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,(R Z7693 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4920 u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5430 u23 23) u87 87),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3434⟩,⟨⟨(R Z958 u23 23),Z5043,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5667,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4166 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1219 24),(R Z5180 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2202 u108 108),(R Z6040 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2947,Z7409,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z437 65),Z4512,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1495 93),Z5300,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6694,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4949,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u102 Z1769 102),Z5505,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2558 113),Z6935,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R u24 Z995 24),(R Z5061 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u102 Z1986 102),Z5755,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u102 Z2763 102),Z7222,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5090 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2032,Z5784,Z2032,Z2032⟩,⟨Z2804,(R (R Z7282 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z191,Z4250,Z191,Z191⟩,⟨(R (R u26 Z1333 26) u30 30),Z5206,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z6232 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2996 u90 90),(R Z7459 u30 30),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1547 93),(R (R Z5338 u23 23) u87 87),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6761,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3209,Z7843,Z3209,Z3209⟩⟩,⟨⟨Z809,(R (R Z4977 u23 23) u87 87),Z809,Z809⟩,⟨Z1849,(R (R Z5553 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2648,(R Z7005 u30 30),Z2648,Z2648⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R Z5129 u78 78),Z1101,Z1101⟩,⟨(R u8 Z2067 8),Z5840,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2840,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z247,(R (R Z4383 u23 23) u87 87),Z247,Z247⟩,⟨(R Z1408 u92 92),(R (R Z5231 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6310 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R (R Z7587 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z565,(R Z4905 u78 78),Z565,Z565⟩,⟨Z1605,Z5413,Z1605,Z1605⟩,⟨(R u113 Z2511 113),Z6834,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩,⟨⟨Z883,Z5020,Z883,Z883⟩,⟨Z1879,(R (R Z5577 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2673,(R Z7139 u30 30),Z2673,Z2673⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,(R Z5160 u78 78),Z1141,Z1141⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5870,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2889 u88 88),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4418 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1425 26),Z5274,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2320 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7728,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z618,Z4925,Z618,Z618⟩,⟨Z1678,Z5450,Z1678,Z1678⟩,⟨(R u49 Z2529 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3451⟩,⟨⟨Z971,Z5048,Z971,Z971⟩,⟨(R u102 Z1970 102),Z5674,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2718 113),(R Z7186 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3722⟩⟩,⟨⟨⟨Z141,(R Z4184 u78 78),Z141,Z141⟩,⟨Z1254,(R Z5184 u78 78),Z1254,Z1254⟩,⟨Z2206,Z6088,Z2206,Z2206⟩,⟨Z2958,Z7419,Z2958,Z2958⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u93 Z1499 93),Z5305,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6713,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3158,(R Z7782 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z746 u16 16),Z4954,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1775 102),(R (R Z5523 u23 23) u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2588 49),Z6944,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨Z999,(R Z5067 u78 78),Z999,Z999⟩,⟨(R u102 Z1990 102),Z5759,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2770 102),(R Z7238 u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5101 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2043,Z5788,Z2043,Z2043⟩,⟨Z2816,Z7288,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z200 1),Z4266,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨(R u107 Z2240 107),(R Z6252 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),(R (R Z7478 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4688,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5361,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R Z2483 u108 108),(R (R Z6769 u16 16) u92 92),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R Z3234 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4996,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1853,(R (R Z5557 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2653,(R (R Z7030 u64 64) u128 128),Z2653,Z2653⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1108 24),(R Z5135 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z2077 102),Z5850,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u24 Z2847 24),(R Z7327 u16 16),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4400 u23 23) u87 87),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1412,Z5249,Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z6332,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3047,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z588 u16 16),(R Z4911 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1614 93),(R (R Z5421 u23 23) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2515 113),(R Z6846 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3339⟩,⟨⟨Z922,Z5025,Z922,Z922⟩,⟨(R Z1887 u108 108),(R (R Z5581 u23 23) u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2677,(R (R Z7166 u64 64) u128 128),Z2677,Z2677⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4124 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),(R Z5164 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2155,Z5964,Z2155,Z2155⟩,⟨Z2916,(R Z7389 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4480,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u26 Z1429 26),Z5280,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2325 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3111 45),(R (R Z7739 u30 30) u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4934,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5479,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6912,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3458⟩,⟨⟨Z986,Z5052,Z986,Z986⟩,⟨(R u102 Z1976 102),Z5696,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2731,(R Z7192 u92 92),Z2731,Z2731⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4197 u23 23) u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1304 u90 90),(R Z5188 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),Z6112,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2964 26),Z7438,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u26 Z475 26),Z4576,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1504 93),Z5309,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6722 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z750,Z4961,Z750,Z750⟩,⟨(R u43 Z1792 43),(R (R Z5528 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2603 113),(R Z6961 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506⟩,⟨⟨Z1003,(R Z5071 u78 78),Z1003,Z1003⟩,⟨(R u102 Z1994 102),Z5771,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2774 102),(R (R Z7247 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2049,Z5803,Z2049,Z2049⟩,⟨Z2827,(R Z7294 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4316 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R u43 Z2245 43),(R Z6274 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3015 43),(R (R Z7488 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4706,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,Z5379,Z1582,Z1582⟩,⟨(R u49 Z2491 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3248⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5001,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1862,(R (R Z5569 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2663,Z7050,Z2663,Z2663⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5151 u78 78),Z1127,Z1127⟩,⟨Z2083,Z5858,Z2083,Z2083⟩,⟨(R u24 Z2856 24),(R Z7347 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z300,(R (R Z4408 u23 23) u87 87),Z300,Z300⟩,⟨(R u26 Z1417 26),Z5255,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2311 45),(R Z6364 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3074 u64 64),Z7628,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z593,(R Z4916 u78 78),Z593,Z593⟩,⟨(R u24 Z1630 24),(R (R Z5426 u23 23) u87 87),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2519 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3375⟩,⟨⟨(R Z933 u90 90),Z5038,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1904 45),(R (R Z5585 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2682 49),(R Z7173 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4142 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5176 u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2178,(R Z5992 u92 92),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4502,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1433,Z5284,Z1433,Z1433⟩,⟨Z2329,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2329,Z2329⟩,⟨(R u109 Z3137 109),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4940,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1754 u38 38),Z5494,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2554 113),(R Z6919 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩,⟨⟨Z991,Z5056,Z991,Z991⟩,⟨(R u102 Z1982 102),Z5705,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2757 u38 38),Z7200,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3762⟩⟩,⟨⟨⟨Z175,Z4206,Z175,Z175⟩,⟨(R u26 Z1315 26),(R Z5192 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),(R Z6170 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2978,(R (R Z7444 u30 30) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z500,Z4586,Z500,Z500⟩,⟨(R u93 Z1509 93),Z5324,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6745,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3193,(R (R Z7832 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z755,(R (R Z4967 u23 23) u87 87),Z755,Z755⟩,⟨(R u107 Z1818 107),(R (R Z5542 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3525⟩,⟨⟨(R u24 Z1007 24),(R Z5078 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2008,Z5775,Z2008,Z2008⟩,⟨Z2778,(R Z7255 u92 92),Z2778,Z2778⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R Z5086 u78 78),Z1025,Z1025⟩,⟨Z2022,Z5780,Z2022,Z2022⟩,⟨Z2789,Z7274,Z2789,Z2789⟩⟩,⟨⟨(R Z188 u72 72),Z4232,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1323 26),Z5203,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2233 107),Z6218,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2993,(R Z7451 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4616,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1516 93),(R (R Z5335 u23 23) u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2435,(R Z6754 u92 92),Z2435,Z2435⟩,⟨(R Z3206 u128 128),(R (R Z7839 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z774,(R (R Z4974 u23 23) u87 87),Z774,Z774⟩,⟨Z1837,(R (R Z5548 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2645,(R Z6997 u92 92),Z2645,Z2645⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1096 24),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u8 Z2058 8),Z5813,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2837 u87 87),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4376 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,(R (R Z5228 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2250 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4722,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1601 93),Z5410,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2508 113),(R Z6809 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5017,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1873,(R (R Z5574 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2670,(R Z7098 u30 30),Z2670,Z2670⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,(R Z5156 u78 78),Z1138,Z1138⟩,⟨(R Z2100 u72 72),Z5866,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,(R (R Z7360 u16 16) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4414 u23 23) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1422,Z5271,Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7695 u92 92),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4921,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5445,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R Z6885 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3436⟩,⟨⟨(R Z959 u23 23),Z5044,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),Z5669,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R Z7183 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4168 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5181 u78 78),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z2203 u108 108),Z6044,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2952,(R (R Z7410 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z5301,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4950,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u102 Z1770 102),Z5506,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2576 49),(R Z6936 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3491⟩,⟨⟨(R u24 Z996 24),(R Z5063 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u102 Z1987 102),Z5756,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2764,Z7223,Z2764,Z2764⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5093 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2034,Z5785,Z2034,Z2034⟩,⟨(R Z2809 u23 23),Z7283,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z192 u72 72),Z4252,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1360,Z5207,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z6234 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2997 u90 90),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u43 Z521 43),Z4677,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1549 93),(R (R Z5339 u23 23) u87 87),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6762,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z810,(R (R Z4978 u23 23) u87 87),Z810,Z810⟩,⟨Z1850,(R (R Z5554 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2649,(R Z7006 u30 30),Z2649,Z2649⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R Z5131 u78 78),Z1102,Z1102⟩,⟨(R u8 Z2068 8),Z5841,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2841,(R (R Z7322 u16 16) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4384 u23 23) u87 87),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1409 u92 92),(R (R Z5232 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6312 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7593 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z579,(R Z4906 u78 78),Z579,Z579⟩,⟨Z1608,Z5415,Z1608,Z1608⟩,⟨(R u113 Z2512 113),Z6836,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨(R u26 Z894 26),Z5022,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1882,(R (R Z5578 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2674,(R Z7141 u30 30),Z2674,Z2674⟩,Z3654⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,⟨(R Z1142 u88 88),(R Z5161 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5871,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4419 u23 23) u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1426 26),Z5275,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2321 109),(R (R Z6536 u30 30) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7729 u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4931,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5451,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z6902,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3452⟩,⟨⟨(R Z983 u87 87),Z5049,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u102 Z1972 102),Z5687,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4188 u78 78),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1292 93),(R Z5185 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2210 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2959 26),Z7421,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u26 Z465 26),Z4572,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u93 Z1500 93),Z5306,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2358 109),Z6714,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3163,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3163,Z3163⟩⟩,⟨⟨(R Z747 u16 16),Z4957,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R (R Z5525 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2590 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3500⟩,⟨⟨(R u24 Z1000 24),(R Z5068 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1991 102),Z5760,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2771,Z7242,Z2771,Z2771⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R (R Z5103 u23 23) u78 78) u87 87),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2044,Z5799,Z2044,Z2044⟩,⟨Z2818,(R (R Z7289 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z206 1),Z4299,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z6254 u16 16) u92 92),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u43 Z3007 43),(R (R Z7482 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z532 43),Z4692,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1572,Z5376,Z1572,Z1572⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R Z3235 u64 64),(R (R Z7851 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4997,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1858,(R (R Z5558 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2654,(R (R Z7033 u64 64) u128 128),Z2654,Z2654⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1111 24),(R Z5136 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z2078 102),Z5854,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u24 Z2850 24),(R Z7328 u16 16),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4402 u23 23) u87 87),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1414 26),Z5251,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2308 45),Z6336,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3052,(R (R Z7617 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z590 u16 16),(R Z4912 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1617,(R (R Z5422 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3359⟩,⟨⟨(R Z930 u90 90),Z5026,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1888 u108 108),(R (R Z5582 u23 23) u87 87),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2678,(R (R Z7169 u64 64) u128 128),Z2678,Z2678⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4128 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R Z5172 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,(R Z5966 u16 16),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4492,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1430,Z5281,Z1430,Z1430⟩,⟨(R u109 Z2326 109),(R Z6584 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3113 45),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4935,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z5480,Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z6913,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨(R Z988 u87 87),Z5053,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1979 102),Z5699,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2734,(R Z7193 u30 30),Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4198 u23 23) u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1309 26),(R Z5189 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2216 43),(R Z6132 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u26 Z2965 26),Z7440,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u26 Z476 26),Z4580,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1505 93),Z5310,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6730 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z751,Z4963,Z751,Z751⟩,⟨(R u43 Z1793 43),(R (R Z5529 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2604 113),(R Z6962 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3517⟩,⟨⟨Z1004,(R Z5072 u78 78),Z1004,Z1004⟩,⟨(R u102 Z1995 102),Z5772,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2775,(R (R Z7248 u30 30) u92 92),Z2775,Z2775⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2054,Z5804,Z2054,Z2054⟩,⟨Z2830,(R (R Z7297 u16 16) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z226 65),Z4352,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1377,Z5221,Z1377,Z1377⟩,⟨(R u43 Z2246 43),(R Z6278 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3016 43),(R Z7526 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4708,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1591,Z5380,Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R Z6796 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3255⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5012,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R (R Z5570 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2664,(R (R Z7052 u64 64) u128 128),Z2664,Z2664⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4052 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z5152 u78 78),Z1128,Z1128⟩,⟨(R u102 Z2086 102),Z5859,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u24 Z2859 24),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4409 u23 23) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1418,Z5256,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R Z6368 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3075 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z596,(R Z4917 u78 78),Z596,Z596⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5427 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3378⟩,⟨⟨(R Z934 u90 90),Z5039,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u45 Z1905 45),(R (R Z5586 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2687 49),(R Z7174 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4144 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1216 24),(R Z5177 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,(R Z5996 u30 30),Z2199,Z2199⟩,⟨(R u113 Z2937 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4506,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1438,Z5295,Z1438,Z1438⟩,⟨(R u45 Z2330 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4942,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1755,Z5495,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6928 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩,⟨⟨Z992,(R Z5057 u78 78),Z992,Z992⟩,⟨(R u102 Z1983 102),Z5706,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2759 u38 38),(R (R Z7201 u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨Z176,Z4208,Z176,Z176⟩,⟨(R u26 Z1316 26),(R (R Z5194 u23 23) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2223 43),(R Z6172 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2983,(R Z7445 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4588,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1510 93),(R (R Z5328 u23 23) u87 87),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3202,Z7833,Z3202,Z3202⟩⟩,⟨⟨Z756,(R (R Z4969 u23 23) u87 87),Z756,Z756⟩,⟨(R u107 Z1819 107),(R (R Z5544 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z6985,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3545⟩,⟨⟨(R u24 Z1008 24),(R Z5082 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2017,Z5776,Z2017,Z2017⟩,⟨(R u102 Z2779 102),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R Z5087 u78 78),Z1031,Z1031⟩,⟨Z2025,Z5781,Z2025,Z2025⟩,⟨Z2795,Z7276,Z2795,Z2795⟩⟩,⟨⟨(R Z189 u72 72),Z4234,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1327 26),Z5204,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2234 107),Z6220,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2994 u90 90),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4618,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1517 93),(R (R Z5336 u23 23) u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2456 u64 64),Z6758,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z775,(R (R Z4975 u23 23) u87 87),Z775,Z775⟩,⟨Z1840,(R (R Z5549 u23 23) u87 87),Z1840,Z1840⟩,⟨Z2646,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2646,Z2646⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u24 Z1098 24),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u8 Z2059 8),Z5814,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2838 u87 87),(R Z7307 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4381 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1404,(R (R Z5229 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u43 Z2251 43),Z6296,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),(R (R Z7566 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4732,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1602 93),Z5411,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2509 113),(R Z6829 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5018,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R (R Z5575 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2671,(R (R Z7106 u64 64) u128 128),Z2671,Z2671⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5158 u78 78),Z1139,Z1139⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5868,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4416 u23 23) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1423,Z5272,Z1423,Z1423⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4922,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5447,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2527 49),(R Z6892 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3437⟩,⟨⟨Z960,Z5045,Z960,Z960⟩,⟨(R u109 Z1931 109),Z5670,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z7184 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4172 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5182 u78 78),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z2204 u108 108),Z6052,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u26 Z2953 26),Z7412,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u65 Z443 65),Z4561,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u93 Z1497 93),Z5302,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4951,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1771,Z5507,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z6937 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩,⟨⟨Z997,(R Z5064 u78 78),Z997,Z997⟩,⟨(R u102 Z1988 102),Z5757,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u102 Z2768 102),Z7225,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5098 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2035,Z5786,Z2035,Z2035⟩,⟨(R Z2810 u23 23),Z7285,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4258 u23 23) u87 87),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1362,(R (R Z5208 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2238 107),(R Z6236 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2998 u90 90),(R (R Z7467 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u43 Z522 43),Z4679,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1554 93),Z5353,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R (R Z7847 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z813,Z4992,Z813,Z813⟩,⟨Z1851,(R (R Z5555 u23 23) u87 87),Z1851,Z1851⟩,⟨Z2650,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2650,Z2650⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5132 u78 78),Z1105,Z1105⟩,⟨(R u8 Z2069 8),Z5842,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u24 Z2844 24),(R (R Z7323 u16 16) u30 30),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4388 u23 23) u87 87),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1410 u92 92),(R (R Z5233 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),(R Z6314 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1610 93),Z5416,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2513 113),Z6837,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3327⟩,⟨⟨Z906,Z5023,Z906,Z906⟩,⟨(R Z1884 u108 108),(R (R Z5579 u23 23) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2675,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2675,Z2675⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4116,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z5162 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5872,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4420 u23 23) u87 87),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u26 Z1427 26),Z5276,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2322 109),(R Z6552 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R (R Z7731 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z625 45),Z4932,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5477,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6904,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩,⟨⟨(R Z984 u87 87),Z5050,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u102 Z1973 102),Z5692,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2720 113),Z7189,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4194,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u93 Z1293 93),(R Z5186 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2212 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2962 26),(R (R Z7422 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u26 Z471 26),Z4573,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1501 93),Z5307,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6715 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4959,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R (R Z5526 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2591 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩,⟨⟨(R u24 Z1001 24),(R Z5069 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u102 Z1992 102),Z5769,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2772 102),Z7244,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,Z5800,Z2046,Z2046⟩,⟨Z2819,(R (R Z7291 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z213 1),Z4300,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1371,Z5218,Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3009 43),Z7484,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4696,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1578,Z5377,Z1578,Z1578⟩,⟨(R (R Z2486 u108 108) u128 128),Z6779,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨(R Z3236 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4999,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1859,(R (R Z5566 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2659,(R (R Z7035 u64 64) u128 128),Z2659,Z2659⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5148 u78 78),Z1114,Z1114⟩,⟨Z2080,Z5855,Z2080,Z2080⟩,⟨Z2852,(R Z7330 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4404 u23 23) u87 87),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1415 26),Z5252,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2309 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,(R (R Z7622 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z591 u16 16),(R Z4914 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1623 u87 87),(R (R Z5424 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),(R Z6850 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3372⟩,⟨⟨(R Z931 u90 90),Z5028,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1889 u108 108),(R (R Z5583 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2679,(R (R Z7171 u64 64) u128 128),Z2679,Z2679⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1212 24),(R Z5173 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2176,Z5972,Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R Z7392 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4494,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1431,Z5282,Z1431,Z1431⟩,⟨(R u109 Z2327 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4936,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1745,Z5491,Z1745,Z1745⟩,⟨(R u113 Z2552 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨Z989,Z5054,Z989,Z989⟩,⟨(R u102 Z1980 102),Z5700,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2745,Z7196,Z2745,Z2745⟩,Z3760⟩⟩,⟨⟨⟨Z161,(R (R Z4199 u23 23) u87 87),Z161,Z161⟩,⟨(R u26 Z1310 26),(R Z5190 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2217 43),Z6152,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2973,Z7442,Z2973,Z2973⟩⟩,⟨⟨(R u26 Z478 26),Z4582,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1506 93),Z5312,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7826 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z752,Z4964,Z752,Z752⟩,⟨(R u43 Z1801 43),(R (R Z5530 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),Z6967,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3519⟩,⟨⟨Z1005,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨Z1996,Z5773,Z1996,Z1996⟩,⟨(R u102 Z2776 102),(R Z7251 u92 92),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2055,Z5805,Z2055,Z2055⟩,⟨Z2834,(R Z7301 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4373 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,(R (R Z5223 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R Z6286 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4716,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u23 23) u29 29),Z5381,(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1866,(R (R Z5571 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2665,(R Z7055 u16 16),Z2665,Z2665⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4068 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5153 u78 78),Z1129,Z1129⟩,⟨(R u102 Z2087 102),Z5860,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2861 u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z341,(R (R Z4410 u23 23) u87 87),Z341,Z341⟩,⟨Z1419,Z5257,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R Z6416 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3077 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z602,(R Z4918 u78 78),Z602,Z602⟩,⟨Z1654,(R (R Z5428 u23 23) u87 87),Z1654,Z1654⟩,⟨Z2522,(R (R Z6877 u64 64) u128 128),Z2522,Z2522⟩,Z3432⟩,⟨⟨Z936,Z5041,Z936,Z936⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5663,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2688 49),(R Z7175 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5178 u78 78),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2200,Z5997,Z2200,Z2200⟩,⟨Z2942,(R Z7401 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z406,Z4508,Z406,Z406⟩,⟨(R u93 Z1493 93),Z5296,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6638,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7764 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4947,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1756 u38 38),Z5503,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2556 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨Z993,(R Z5058 u78 78),Z993,Z993⟩,⟨(R u102 Z1984 102),Z5707,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2760 u38 38),(R Z7217 u92 92),(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3764⟩⟩,⟨⟨⟨Z177,Z4218,Z177,Z177⟩,⟨(R u26 Z1317 26),Z5196,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2224 43),Z6208,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2984,(R Z7447 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z507 u78 78),Z4600,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1513 93),(R (R Z5330 u23 23) u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3203,Z7834,Z3203,Z3203⟩⟩,⟨⟨Z758,(R (R Z4970 u23 23) u87 87),Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R Z5545 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3546⟩,⟨⟨Z1009,(R Z5083 u78 78),Z1009,Z1009⟩,⟨Z2018,Z5777,Z2018,Z2018⟩,⟨(R u102 Z2780 102),(R Z7263 u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31264 ok31264)
