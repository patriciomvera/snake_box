import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s19016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948912312366) (lf 57349) (lf 57349)) (node (lf 105015777091751) (lf 140750240350270) (lf 105015777091751) (lf 105015777091751)) (lf 16577781927) (lf 3457393)) (node (node (lf 5033287691) (lf 105559559340096) (lf 5033287691) (lf 5033287691)) (node (lf 4362592311) (lf 1153024871048380472) (lf 4362592311) (lf 4362592311)) (lf 141303419363565) (lf 878307492667850806)) (node (node (lf 12819112079) (lf 828759097586679816) (lf 12819112079) (lf 12819112079)) (lf 114912455614601) (lf 141303956185273) (lf 11543740456)) (node (node (lf 130304812916909) (lf 114361021612046) (lf 130304812916909) (lf 130304812916909)) (lf 8120901717) (lf 3195179) (lf 100067101474870))) (node (node (node (lf 1089541) (lf 8855301946572114755638) (lf 1089541) (lf 1089541)) (node (lf 4362543159) (lf 828759099465728036) (lf 4362543159) (lf 4362543159)) (lf 1117024664621465828) (lf 3506553)) (node (node (lf 5301723143) (lf 9150666030031676768320) (lf 5301723143) (lf 5301723143)) (node (lf 175926223011896) (lf 140751448604740) (lf 175926223011896) (lf 175926223011896)) (lf 9445818464107210014928) (lf 900825483422728227)) (node (node (lf 1315106069458231330) (lf 1153024867827154952) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 5302231115) (lf 1711436585663037500) (lf 100062001020968)) (node (node (lf 61026049777679) (lf 855774099891798052) (lf 61026049777679) (lf 61026049777679)) (lf 843877) (lf 3375425) (lf 1116998272247857216))) (node (node (node (lf 13221666949) (lf 1116992771199860790) (lf 13221666949) (lf 13221666949)) (node (lf 34638710399027) (lf 1153022670817132582) (lf 34638710399027) (lf 34638710399027)) (lf 68727060930637) (lf 13087014947)) (node (node (lf 97866602414227) (lf 113258019946574) (lf 97866602414227) (lf 97866602414227)) (lf 1597507) (lf 13724936103172250681444) (lf 109956263641123)) (node (node (lf 1035927981061849222) (lf 738678309214519308) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 114363102445710) (lf 3227907) (lf 105559559241768)) (node (node (lf 16308953267) (lf 855777398426681386) (lf 16308953267) (lf 16308953267)) (lf 1925283) (lf 3457359) (lf 100060658843694))) (node (node (node (lf 73735) (lf 102260219150394) (lf 73735) (lf 73735)) (node (lf 1423205656265465914) (lf 1062952877964492860) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7449960527) (lf 11543511075)) (node (node (lf 1261056275651919880) (lf 855771899257929736) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 125357547602052) (lf 16577880247) (lf 13087244372)) (node (node (lf 129204227498123) (lf 1153024868095590412) (lf 129204227498123) (lf 129204227498123)) (lf 974937) (lf 3293461) (lf 131948912312360)) (node (node (lf 12684927125) (lf 114361155977266) (lf 12684927125) (lf 12684927125)) (lf 15638241477) (lf 3309923) (lf 105558753935406)))) (node (node (node (node (lf 1106053) (lf 7084387493895012302902) (lf 1106053) (lf 1106053)) (node (lf 105015642841255) (lf 130855843659886) (lf 105015642841255) (lf 105015642841255)) (lf 66528037642281) (lf 3359091)) (node (node (lf 93468018966667) (lf 927847081992372288) (lf 93468018966667) (lf 93468018966667)) (node (lf 4228341807) (lf 1153051259327840312) (lf 4228341807) (lf 4228341807)) (lf 141303419363537) (lf 1080963977066709046)) (node (node (lf 12751995022) (lf 114361021562888) (lf 12751995022) (lf 12751995022)) (lf 128107668906181) (lf 9445854497302812360888) (lf 5100650536)) (node (node (lf 8707709976289488486564) (lf 8781478919489890746382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 794713) (lf 3227955) (lf 1080963977670688822))) (node (node (node (lf 2483134469) (lf 900819987475267638) (lf 2483134469) (lf 2483134469)) (node (lf 8120639543) (lf 1153022670682914852) (lf 8120639543) (lf 8120639543)) (lf 1925227) (lf 3375485)) (node (node (lf 13892706439) (lf 927851480844189768) (lf 13892706439) (lf 13892706439)) (node (lf 141300197744825) (lf 140753461969006) (lf 141300197744825) (lf 141300197744825)) (lf 7852679219) (lf 105558217064483)) (node (node (lf 1026915284114751620) (lf 8707745983091911983112) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 59928551661581) (lf 210014909087806) (lf 864793387331960872)) (node (node (lf 12886352044) (lf 96768164626470) (lf 12886352044) (lf 12886352044)) (lf 106994141370981130044981282) (lf 3522881) (lf 11543412812))) (node (node (node (lf 2617319431) (lf 1116992771468492854) (lf 2617319431) (lf 2617319431)) (node (lf 33539064487963) (lf 855780697632653354) (lf 33539064487963) (lf 33539064487963)) (lf 13429734148749317144652) (lf 107214597963816)) (node (node (lf 1243039678052057092) (lf 131949717749856) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1630403) (lf 16712114419) (lf 1117002671837872200)) (node (node (lf 31338833174537) (lf 846764700271607820) (lf 31338833174537) (lf 31338833174537)) (lf 132505178595529) (lf 3318163) (lf 927851479636181032)) (node (node (lf 12416606373) (lf 101166882226232) (lf 12416606373) (lf 12416606373)) (lf 7315726437) (lf 3359067) (lf 1116992771199516718))) (node (node (node (lf 4899282953) (lf 102262903668794) (lf 4899282953) (lf 4899282953)) (node (lf 12953559227) (lf 140750643134532) (lf 12953559227) (lf 12953559227)) (lf 110620845065368920025317422) (lf 107215269134382)) (node (node (lf 1261056277933621256) (lf 792723703497785352) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 13893181639) (lf 13872496543863466164312) (lf 1117024662070427760)) (node (node (lf 1053944578863022218) (lf 1153051256375050252) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 974871) (lf 3293467) (lf 131949717749800)) (node (node (lf 1098981675520901284) (lf 114361558630456) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 15906676901) (lf 3260777) (lf 105561438289966)))) (node (node (node (node (lf 1138823) (lf 8855274924974350483510) (lf 1138823) (lf 1138823)) (node (lf 135801968418983) (lf 1071986464424575084) (lf 135801968418983) (lf 135801968418983)) (lf 108807751488355205487820840) (lf 3228021)) (node (node (lf 1207006482449645572) (lf 927847084676726848) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12819325111) (lf 1153029269363392572) (lf 12819325111) (lf 12819325111)) (lf 132507057856689) (lf 878307492936286266)) (node (node (lf 319523) (lf 140749300629512) (lf 319523) (lf 319523)) (lf 119311039013001) (lf 9445854496202495295672) (lf 136347495284776)) (node (node (lf 34637770743847) (lf 96767761874964) (lf 34637770743847) (lf 34637770743847)) (lf 16644776136) (lf 3424567) (lf 102266124795962))) (node (node (node (lf 4630814725) (lf 100062001201206) (lf 4630814725) (lf 4630814725)) (node (lf 8120639529) (lf 1153049058962374692) (lf 8120639529) (lf 8120639529)) (lf 16040960235) (lf 3539325)) (node (node (lf 149534520999944) (lf 1117002666804510792) (lf 149534520999944) (lf 149534520999944)) (node (lf 106115557105825) (lf 1153055660595642472) (lf 106115557105825) (lf 106115557105825)) (lf 16577880243) (lf 927848738507571264)) (node (node (lf 88859811120685952419553314) (lf 1071971069651173384) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1695823) (lf 17249009904) (lf 102261024309288)) (node (node (lf 131954281685164) (lf 114360350670886) (lf 131954281685164) (lf 131954281685164)) (lf 1876163) (lf 3260741) (lf 11543740500))) (node (node (node (lf 11208302727) (lf 864793388674187322) (lf 11208302727) (lf 11208302727)) (node (lf 105015911276715) (lf 1153025969620500522) (lf 105015911276715) (lf 105015911276715)) (lf 131957302051044) (lf 13086851112)) (node (node (lf 450583) (lf 936825697433911304) (lf 450583) (lf 450583)) (lf 97926681079912863791333380) (lf 991351) (lf 13087244364)) (node (node (lf 57728185999397) (lf 140748226920460) (lf 57728185999397) (lf 57728185999397)) (lf 16107839688) (lf 3178765) (lf 5637767208)) (node (node (lf 12685041813) (lf 13960085664) (lf 12685041813) (lf 12685041813)) (lf 7852630117) (lf 3408225) (lf 102260219002926))) (node (node (node (lf 109960357789828) (lf 7600959383852160712768) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953559213) (lf 17181573296) (lf 12953559213) (lf 12953559213)) (lf 131957436268750) (lf 13086916654)) (node (node (lf 12684894357) (lf 1153011673687425032) (lf 12684894357) (lf 12684894357)) (lf 57729259986953) (lf 13872496542763149099064) (lf 102266124582952)) (node (node (lf 130304007577771) (lf 855771899660582926) (lf 130304007577771) (lf 130304007577771)) (lf 1777815) (lf 3260709) (lf 11543347246)) (node (node (lf 1499191) (lf 114361827065916) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3244397) (lf 1117002666804314158)))) (node (node (node (node (lf 1335435) (lf 864791189114060854) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 792724804888477732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108807751488355205353373736) (lf 3408249)) (node (node (lf 1171471) (lf 105561438453824) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702584) (lf 1153051259596275772) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141303419314385) (lf 107214866645050)) (node (node (lf 1368227) (lf 8560117987306438590472) (lf 1368227) (lf 1368227)) (lf 8560226109437932765320) (lf 68727329366077) (lf 900819985864507432)) (node (node (lf 61027123585067) (lf 747687708834709540) (lf 61027123585067) (lf 61027123585067)) (lf 23623114840) (lf 3178813) (lf 105564659613760))) (node (node (node (lf 13221568645) (lf 100062001266742) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184567) (lf 855780697364217894) (lf 136902151184567) (lf 136902151184567)) (lf 1941613) (lf 3441023)) (node (node (lf 3422724115) (lf 136347495596108) (lf 3422724115) (lf 3422724115)) (lf 7121298999747529801888) (lf 68727329415253) (lf 1080969474624847936)) (node (node (lf 100066766635142) (lf 1153051256106614792) (lf 100066766635142) (lf 100066766635142)) (lf 1504262753983447054) (lf 141303889133760) (lf 900825483422728232)) (node (node (lf 11289920813158002606098) (lf 96768433061930) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1892547) (lf 3424585) (lf 1117024660526923888))) (node (node (node (lf 11208417415) (lf 864793391358541882) (lf 11208417415) (lf 11208417415)) (node (lf 103366643826858) (lf 1062950678941237304) (lf 103366643826858) (lf 103366643826858)) (lf 131957302001836) (lf 13087014952)) (node (node (lf 1499287) (lf 936830095480487944) (lf 1499287) (lf 1499287)) (lf 125357748953282) (lf 974903) (lf 113262784905294)) (node (node (lf 10994736881380318601250) (lf 114361021595660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 12544308436063486623812) (lf 3408145) (lf 113258019799080)) (node (node (lf 16443138197) (lf 134152231059572) (lf 16443138197) (lf 16443138197)) (lf 7852564517) (lf 3514795) (lf 102262903357486))) (node (node (node (lf 1006739467) (lf 9150485886046581620800) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 140753864360052) (lf 1564735) (lf 1564735)) (lf 62129856946281) (lf 136352529055790)) (node (node (lf 12684796045) (lf 8560036922513145774088) (lf 12684796045) (lf 12684796045)) (lf 12101532535098123517960) (lf 141303956283625) (lf 11543412776)) (node (node (lf 103915728511141) (lf 1153011674090078222) (lf 103915728511141) (lf 103915728511141)) (lf 135254427353238) (lf 3211559) (lf 11543740462)) (node (node (lf 34638307680295) (lf 1044939577892864062) (lf 34638307680295) (lf 34638307680295)) (lf 16040927463) (lf 3162479) (lf 8322121774))))) (node (node (node (node (node (lf 90117) (lf 136347495694382) (lf 90117) (lf 90117)) (node (lf 135802505339063) (lf 114362363936836) (lf 135802505339063) (lf 135802505339063)) (lf 15503777959) (lf 3482023)) (node (node (lf 9597722763) (lf 1080969471202000960) (lf 9597722763) (lf 9597722763)) (node (lf 4362592303) (lf 1153029269094957112) (lf 4362592303) (lf 4362592303)) (lf 132507192107185) (lf 107214598144054)) (node (node (lf 12819030159) (lf 846773496096194568) (lf 12819030159) (lf 12819030159)) (lf 119311039013061) (lf 141303956054201) (lf 100059182383144)) (node (node (lf 130304007577741) (lf 1062946278613024782) (lf 130304007577741) (lf 130304007577741)) (lf 729173) (lf 3244331) (lf 927841590339813430))) (node (node (node (lf 872488965) (lf 9150449851752004452406) (lf 872488965) (lf 872488965)) (node (lf 66524816023607) (lf 1044931881579905060) (lf 66524816023607) (lf 66524816023607)) (lf 1080992019110461640) (lf 3539321)) (node (node (lf 5301985295) (lf 1080969472007602240) (lf 5301985295) (lf 5301985295)) (node (lf 106115691421873) (lf 1153055658179723332) (lf 106115691421873) (lf 106115691421873)) (lf 9445818464107210014896) (lf 900825489529700416)) (node (node (lf 10773348921001831055364) (lf 936853185225015304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 99740291179273090748661770) (lf 7986864191) (lf 1080963973643681832)) (node (node (lf 61027123585039) (lf 114360216453156) (lf 61027123585039) (lf 61027123585039)) (lf 876645) (lf 3408193) (lf 105564660006976))) (node (node (node (lf 13221798021) (lf 100063880413238) (lf 13221798021) (lf 13221798021)) (node (lf 34638710399019) (lf 1153024869840420902) (lf 34638710399019) (lf 34638710399019)) (lf 68726792429645) (lf 13086605352)) (node (node (lf 1220629) (lf 131948912312404) (lf 1220629) (lf 1220629)) (lf 565315) (lf 13724918087124272316500) (lf 109964249628744)) (node (node (lf 31338833174565) (lf 747685508469276684) (lf 31338833174565) (lf 31338833174565)) (lf 130855844044942) (lf 3252619) (lf 1080969471201902632)) (node (node (lf 12550824083) (lf 114360619106346) (lf 12550824083) (lf 12550824083)) (lf 1990851) (lf 3391829) (lf 100061195714606))) (node (node (node (lf 73733) (lf 927843784262795322) (lf 73733) (lf 73733)) (node (lf 1423205656265465914) (lf 140750106263612) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7449960495) (lf 11543511107)) (node (node (lf 1261056277933637652) (lf 114359947821064) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1630279) (lf 16577781943) (lf 131954482479200)) (node (node (lf 837764100167843978) (lf 9002866868873060663308) (lf 837764100167843978) (lf 837764100167843978)) (lf 729111) (lf 3375385) (lf 136347495694376)) (node (node (lf 16443220133) (lf 140749435043890) (lf 16443220133) (lf 16443220133)) (lf 15638241445) (lf 3342691) (lf 105559559241774)))) (node (node (node (node (lf 1138821) (lf 837769591349788726) (lf 1138821) (lf 1138821)) (node (lf 105015642841239) (lf 134154378543220) (lf 105015642841239) (lf 105015642841239)) (lf 62129453998121) (lf 3391859)) (node (node (lf 1155085) (lf 927847082797678656) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 1153052358839484472) (lf 4228309039) (lf 4228309039)) (lf 141303419363505) (lf 1080971125167358006)) (node (node (lf 12751913102) (lf 1044931879700856840) (lf 12751913102) (lf 12751913102)) (lf 119310502109321) (lf 9445854497302812229816) (lf 5637521448)) (node (node (lf 8707709976289488486540) (lf 1153024868229808142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 729161) (lf 3309875) (lf 1116992774689718326))) (node (node (node (lf 4630618117) (lf 8855337975369133785142) (lf 4630618117) (lf 4630618117)) (node (lf 4362543145) (lf 936852087592419364) (lf 4362543145) (lf 4362543145)) (lf 7449976939) (lf 3391869)) (node (node (lf 113259295359110) (lf 9150512912042392404040) (lf 113259295359110) (lf 113259295359110)) (node (lf 106115691323553) (lf 140753864622196) (lf 106115691323553) (lf 106115691323553)) (lf 111830139851395719213236274) (lf 105564055633984)) (node (node (lf 30239724216359) (lf 1153029265873731592) (lf 30239724216359) (lf 30239724216359)) (lf 1495254455082893380) (lf 210014640652350) (lf 900822184887795752)) (node (node (lf 16107577516) (lf 801732003874881574) (lf 16107577516) (lf 16107577516)) (lf 1892581) (lf 3547567) (lf 11543511116))) (node (node (node (lf 2617368583) (lf 7379562422871689527354) (lf 2617368583) (lf 2617368583)) (node (lf 67624059232307) (lf 140749300908074) (lf 67624059232307) (lf 67624059232307)) (lf 13429788191944845590604) (lf 102258474024995)) (node (node (lf 1220755) (lf 136347764326496) (lf 1220755) (lf 1220755)) (lf 1613893) (lf 16712114405) (lf 109964250021960)) (node (node (lf 57728185999399) (lf 855771899526365196) (lf 57728185999399) (lf 57728185999399)) (lf 14027440328) (lf 3326211) (lf 109957605818408)) (node (node (lf 12416606357) (lf 103365905481788) (lf 12416606357) (lf 12416606357)) (lf 7852597349) (lf 3391835) (lf 100063880069166))) (node (node (node (lf 4899282953) (lf 1080966173472718906) (lf 4899282953) (lf 4899282953)) (node (lf 106115557187757) (lf 127557308907624) (lf 106115557187757) (lf 106115557187757)) (lf 132507192090831) (lf 109964249595950)) (node (node (lf 3959644171) (lf 6789140484234552836104) (lf 3959644171) (lf 3959644171)) (lf 15503794375) (lf 13872496543863466164280) (lf 136352529088632)) (node (node (lf 97318390292645) (lf 1153052355886694412) (lf 97318390292645) (lf 97318390292645)) (lf 12618104419557378146326) (lf 3178789) (lf 136347764326440)) (node (node (lf 1098981675520901268) (lf 1044936279357980728) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 16443547845) (lf 3309929) (lf 927851479636181038)))) (node (node (node (node (lf 1204359) (lf 9150422830154240180278) (lf 1204359) (lf 1204359)) (node (lf 105015642742935) (lf 140753327358060) (lf 105015642742935) (lf 105015642742935)) (lf 108807456308923179341512744) (lf 3277173)) (node (node (lf 11610988683) (lf 105559559405632) (lf 11610988683) (lf 11610988683)) (node (lf 105565935583414) (lf 1062963873886076988) (lf 105565935583414) (lf 105565935583414)) (lf 141303419347153) (lf 900827140340645946)) (node (node (lf 352291) (lf 936846588155150344) (lf 352291) (lf 352291)) (lf 128107132035209) (lf 1024123) (lf 8321876008)) (node (node (lf 25841409253391) (lf 855771900063236116) (lf 25841409253391) (lf 25841409253391)) (lf 1007691) (lf 3522871) (lf 102266124894266))) (node (node (node (lf 9463472261) (lf 1080963973643862070) (lf 9463472261) (lf 9463472261)) (node (lf 11511308769138242404392) (lf 1153051257985663012) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 15906726059) (lf 3359103)) (node (node (lf 18253725708) (lf 109959485063240) (lf 18253725708) (lf 18253725708)) (node (lf 141300197728433) (lf 1153052362329145452) (lf 141300197728433) (lf 141300197728433)) (lf 135256306770098) (lf 107215269298240)) (node (node (lf 88859811084653856798556166) (lf 1098992667415445512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1504262753983479878) (lf 17249009856) (lf 1080966172666970152)) (node (node (lf 1466419) (lf 1062940782262845478) (lf 1466419) (lf 1466419)) (lf 1876131) (lf 3293509) (lf 131952938975328))) (node (node (node (lf 13355786375) (lf 864793389479493690) (lf 13355786375) (lf 13355786375)) (node (lf 855787295844221098) (lf 140751448391722) (lf 855787295844221098) (lf 855787295844221098)) (lf 1080994218402152620) (lf 113262784528424)) (node (node (lf 1237139) (lf 1152998479547695112) (lf 1237139) (lf 1237139)) (lf 97926681115941660810297348) (lf 8121147447) (lf 113262784577614)) (node (node (lf 57727112224777) (lf 1153011673955860492) (lf 57727112224777) (lf 57727112224777)) (lf 696403) (lf 3244301) (lf 6443073576)) (node (node (lf 16443220147) (lf 127555161292904) (lf 16443220147) (lf 16443220147)) (lf 7315693637) (lf 3440993) (lf 102261024309294))) (node (node (node (lf 13422895238) (lf 900825484228100160) (lf 13422895238) (lf 13422895238)) (node (lf 1581245) (lf 140753059053672) (lf 1581245) (lf 1581245)) (lf 131957436235982) (lf 13087014958)) (node (node (lf 1319061) (lf 792724803009429512) (lf 1319061) (lf 1319061)) (lf 57729259970569) (lf 136905775554793) (lf 105564659515432)) (node (node (lf 95119232770189) (lf 114359947870222) (lf 95119232770189) (lf 95119232770189)) (lf 2023623) (lf 3309861) (lf 11543412782)) (node (node (lf 34638441930803) (lf 1071960076145508412) (lf 34638441930803) (lf 34638441930803)) (lf 7449944167) (lf 3260781) (lf 109959484866606)))) (node (node (node (node (lf 1597579) (lf 7600923349557583544374) (lf 1597579) (lf 1597579)) (node (lf 9076626847213796245654) (lf 6789149506826970382372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136905372803303) (lf 3424633)) (node (node (lf 3154239499) (lf 1080969471202164800) (lf 3154239499) (lf 3154239499)) (node (lf 1441187619047702584) (lf 1153052359107919932) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141303419314353) (lf 107214866743354)) (node (node (lf 1400995) (lf 1153022668803866632) (lf 1400995) (lf 1400995)) (lf 8560262138234951729288) (lf 1711436586065756268) (lf 100060658843688)) (node (node (lf 61026049810447) (lf 96768030408740) (lf 61026049810447) (lf 61026049810447)) (lf 23623114840) (lf 3244349) (lf 105564659679296))) (node (node (node (lf 11074117765) (lf 1080963973643927606) (lf 11074117765) (lf 11074117765)) (node (lf 16711688377) (lf 1044931881714122790) (lf 16711688377) (lf 16711688377)) (lf 68727060930667) (lf 3473791)) (node (node (lf 1812127763) (lf 8322187340) (lf 1812127763) (lf 1812127763)) (lf 9445602264933595545760) (lf 68727597867093) (lf 1080971125838446656)) (node (node (lf 126456052375714) (lf 1153052355618258952) (lf 126456052375714) (lf 126456052375714)) (lf 12322920480632667160590) (lf 3162371) (lf 105558217064488)) (node (node (lf 11289920815357025861650) (lf 801734202898137130) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1892515) (lf 3244363) (lf 837769590141796398))) (node (node (node (lf 13356032135) (lf 7600959380553625829434) (lf 13356032135) (lf 13356032135)) (node (lf 1548349) (lf 140749837828152) (lf 1548349) (lf 1548349)) (lf 1957999) (lf 136352529055784)) (node (node (lf 12282159239) (lf 1153002877594271752) (lf 12282159239) (lf 12282159239)) (lf 109964384813188) (lf 16712130803) (lf 13087014996)) (node (node (lf 10994736874783047434250) (lf 140749300662284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 12544182333624451366932) (lf 3457297) (lf 6443139112)) (node (node (lf 12685090981) (lf 17181311136) (lf 12685090981) (lf 12685090981)) (lf 6778560549) (lf 3539297) (lf 900825483422728238))) (node (node (node (lf 1812045835) (lf 900825486912454720) (lf 1812045835) (lf 1812045835)) (node (lf 35738356244527) (lf 1153022671622438962) (lf 35738356244527) (lf 35738356244527)) (lf 202317723713644) (lf 10939760686)) (node (node (lf 103364831641740) (lf 9002758780282980319240) (lf 103364831641740) (lf 103364831641740)) (lf 114912455614661) (lf 141303956283609) (lf 11543511080)) (node (node (lf 97318390243469) (lf 8781397854696597929998) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3227943) (lf 837769597792239670)) (node (node (lf 93696104730989123407855638) (lf 1062953976402378814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638257831) (lf 3285391) (lf 1117005965339246638))))) (node (node (node (node (node (lf 90119) (lf 8322285614) (lf 90119) (lf 90119)) (node (lf 101717107859607) (lf 127557308776552) (lf 101717107859607) (lf 101717107859607)) (lf 9076870068535266164902) (lf 3506545)) (node (node (lf 11476770955) (lf 1116998268757835840) (lf 11476770955) (lf 11476770955)) (node (lf 34638576148527) (lf 140751448506424) (lf 34638576148527) (lf 34638576148527)) (lf 141303419363561) (lf 927848737836482614)) (node (node (lf 10738647182) (lf 855780695350951944) (lf 10738647182) (lf 10738647182)) (lf 128107132035269) (lf 136904835801273) (lf 102258474074152)) (node (node (lf 130303739076749) (lf 140749300678670) (lf 130303739076749) (lf 130303739076749)) (lf 6510288969) (lf 3457327) (lf 100067101540406))) (node (node (node (lf 2483101701) (lf 864791192335286326) (lf 2483101701) (lf 2483101701)) (node (lf 3825655849) (lf 140749300858916) (lf 3825655849) (lf 3825655849)) (lf 1117024664621465800) (lf 3187075)) (node (node (lf 9961593105863866925062) (lf 1116998269026631744) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106115691389105) (lf 140753059315816) (lf 106115691389105) (lf 106115691389105)) (lf 8892402629997261095088) (lf 900825483422752832)) (node (node (lf 1315106069256880132) (lf 9002866866674037407752) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 59928551710789) (lf 210014909153390) (lf 1116992771199516712)) (node (node (lf 11142328850567594819598) (lf 1071946882005975076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 942181) (lf 3440961) (lf 109962706288712))) (node (node (node (lf 7231862348606289805445) (lf 9150666024534118629430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638710399003) (lf 1153049059096592422) (lf 34638710399003) (lf 34638710399003)) (lf 110016824881924623630630988) (lf 100059182333987)) (node (node (lf 5704425491) (lf 136347495694420) (lf 5704425491) (lf 5704425491)) (lf 614467) (lf 13724936101522781798484) (lf 109964249694280)) (node (node (lf 22542605918217) (lf 96767761809420) (lf 22542605918217) (lf 22542605918217)) (lf 1071971074416623758) (lf 3285391) (lf 1116998268757737512)) (node (node (lf 8929061901273685835922) (lf 140748898172970) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 8929278100447367282850) (lf 3359063) (lf 100062001020974))) (node (node (node (lf 335881) (lf 1080966172667281466) (lf 335881) (lf 335881)) (node (lf 173731159187514) (lf 1071961176730878014) (lf 173731159187514) (lf 173731159187514)) (lf 7449927727) (lf 107214597963822)) (node (node (lf 10330573028832359645192) (lf 140748226887688) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 5302198343) (lf 2039929) (lf 136352529055840)) (node (node (lf 1053944578930204834) (lf 140751448145932) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 974919) (lf 3424537) (lf 8322285608)) (node (node (lf 16443023509) (lf 846777895753318456) (lf 16443023509) (lf 16443023509)) (lf 16443613413) (lf 3178857) (lf 1080969471201902638)))) (node (node (node (node (lf 1204357) (lf 837769591886659638) (lf 1204357) (lf 1204357)) (node (lf 135802505322675) (lf 17181573280) (lf 135802505322675) (lf 135802505322675)) (lf 66527500509225) (lf 3178869)) (node (node (lf 5167489035) (lf 8855365002464456196160) (lf 5167489035) (lf 5167489035)) (node (lf 12953575611) (lf 1153055657374416952) (lf 12953575611) (lf 12953575611)) (lf 132507191877809) (lf 1116999922186387510)) (node (node (lf 1581217) (lf 1062946278210371592) (lf 1581217) (lf 1581217)) (lf 128106595131529) (lf 9187586568371679461560) (lf 6442827816)) (node (node (lf 8707709974640019669132) (lf 1153049057485979662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 991321) (lf 3326259) (lf 100067101868086))) (node (node (node (lf 2483200005) (lf 900819989354315830) (lf 2483200005) (lf 2483200005)) (node (lf 66524816023593) (lf 1153024869706203172) (lf 66524816023593) (lf 66524816023593)) (lf 7315742763) (lf 3416479)) (node (node (lf 1006739465) (lf 927851482723237960) (lf 1006739465) (lf 1006739465)) (node (lf 141300197744817) (lf 1153051262549065832) (lf 141300197744817) (lf 141300197744817)) (lf 16577896691) (lf 105558217089088)) (node (node (lf 56628540203047) (lf 1044949471886901256) (lf 56628540203047) (lf 56628540203047)) (lf 1495237412451287052) (lf 1720442135784570942) (lf 102259682132008)) (node (node (lf 131954281685164) (lf 846768000148668454) (lf 131954281685164) (lf 131954281685164)) (lf 1925349) (lf 3178821) (lf 11543740492))) (node (node (node (lf 9597689991) (lf 864793388137316410) (lf 9597689991) (lf 9597689991)) (node (lf 33539064422427) (lf 1153019372550635562) (lf 33539064422427) (lf 33539064422427)) (lf 132507057873069) (lf 102259078152232)) (node (node (lf 1220741) (lf 140750105501756) (lf 1220741) (lf 1220741)) (lf 46734412161093) (lf 136355885498596) (lf 13086916684)) (node (node (lf 57727112241161) (lf 114359947853836) (lf 57727112241161) (lf 57727112241161)) (lf 16107839694) (lf 3350935) (lf 1117002666804314152)) (node (node (lf 16443187379) (lf 104465417109566) (lf 16443187379) (lf 16443187379)) (lf 7047258181) (lf 3318163) (lf 864793387331960878))) (node (node (node (lf 9195012228) (lf 1116994970491748410) (lf 9195012228) (lf 9195012228)) (node (lf 12953559227) (lf 129756332163180) (lf 12953559227) (lf 12953559227)) (lf 131957436268774) (lf 13086851118)) (node (node (lf 1270046982567772170) (lf 936838891573641224) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 13490512007) (lf 13872496543863466033208) (lf 11543101480)) (node (node (lf 103915728511147) (lf 1153055654421626892) (lf 103915728511147) (lf 103915728511147)) (lf 1777863) (lf 3195173) (lf 100067101294638)) (node (node (lf 1098981675118133396) (lf 140749837697080) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 16443547813) (lf 3342697) (lf 109956800512046)))) (node (node (node (node (lf 1597575) (lf 837769594571014198) (lf 1597575) (lf 1597575)) (node (lf 7010591510958326464662) (lf 140753461575790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 108807751456828358694338600) (lf 3252619)) (node (node (lf 11610988677) (lf 1080969471202066496) (lf 11610988677) (lf 11610988677)) (node (lf 1581121) (lf 140751448539196) (lf 1581121) (lf 1581121)) (lf 141303419347121) (lf 107214866579514)) (node (node (lf 417827) (lf 7010591485112017682440) (lf 417827) (lf 417827)) (lf 8560262142083443769540) (lf 8389615675) (lf 837769590141796392)) (node (node (lf 61026049810471) (lf 140748226986004) (lf 61026049810471) (lf 61026049810471)) (lf 1558312546783019034) (lf 3211577) (lf 1080966176693944378))) (node (node (node (lf 10000343173) (lf 8855364996966898057270) (lf 10000343173) (lf 10000343173)) (node (lf 12953526455) (lf 1153052357497307172) (lf 12953526455) (lf 12953526455)) (lf 16040943787) (lf 3383707)) (node (node (lf 18253725704) (lf 6443139148) (lf 18253725704) (lf 18253725704)) (node (lf 141300197695665) (lf 1153055660864077932) (lf 141300197695665) (lf 141300197695665)) (lf 2007157) (lf 105564055797824)) (node (node (lf 88859811120682653817520134) (lf 140751448113160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1504245711217672206) (lf 17248944320) (lf 1116994970222805032)) (node (node (lf 11289668611578869858322) (lf 1098969579281874982) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1925351) (lf 3342661) (lf 136350985551968))) (node (node (node (lf 11208351879) (lf 8855301948771138011194) (lf 11208351879) (lf 11208351879)) (node (lf 104466222637234) (lf 846777896827060280) (lf 104466222637234) (lf 104466222637234)) (lf 1080994218402152620) (lf 13086916648)) (node (node (lf 12282159251) (lf 936826796945555464) (lf 12282159251) (lf 12282159251)) (lf 97926681115943859833552900) (lf 974963) (lf 113262784675918)) (node (node (lf 57728185999369) (lf 1153012773467504652) (lf 57728185999369) (lf 57728185999369)) (lf 942163) (lf 3326221) (lf 8322121768)) (node (node (lf 12013838485) (lf 129754184548460) (lf 12013838485) (lf 12013838485)) (lf 7315693605) (lf 3473761) (lf 1080966172666970158))) (node (node (node (lf 13422895236) (lf 900825485033406528) (lf 13422895236) (lf 13422895236)) (node (lf 12953559213) (lf 140753327489132) (lf 12953559213) (lf 12953559213)) (lf 131407344877774) (lf 131954482479150)) (node (node (lf 12684894349) (lf 6789149491433807593480) (lf 12684894349) (lf 12684894349)) (lf 12101460469257547055112) (lf 136905775554745) (lf 109962706092072)) (node (node (lf 130303739125925) (lf 1071944681774759950) (lf 130303739125925) (lf 130303739125925)) (lf 1630359) (lf 3326245) (lf 11543511086)) (node (node (lf 31339772796967) (lf 140750106132540) (lf 31339772796967) (lf 31339772796967)) (lf 7047274535) (lf 3309933) (lf 5637767214)))) (node (node (node (node (lf 1597587) (lf 864791189650931766) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 8560036937906308562980) (lf 1515577) (lf 1515577)) (lf 132506789404873) (lf 3449251)) (node (node (lf 5301723147) (lf 1116998268757999680) (lf 5301723147) (lf 5301723147)) (node (lf 175926223028284) (lf 1153055657642852412) (lf 175926223028284) (lf 175926223028284)) (lf 132506789224625) (lf 1116999922454822970)) (node (node (lf 1466531) (lf 7231970428395444469768) (lf 1466531) (lf 1466531)) (lf 8560262142083443769480) (lf 1711436586065756220) (lf 927841584031383592)) (node (node (lf 34637770711055) (lf 828752502127525924) (lf 34637770711055) (lf 34637770711055)) (lf 2883681) (lf 3277117) (lf 105564659777600))) (node (node (node (lf 13221601413) (lf 100063880314934) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 140749300875302) (lf 136352328261814) (lf 136352328261814)) (lf 68726792478797) (lf 3506559)) (node (node (lf 10134659219) (lf 8322285644) (lf 10134659219) (lf 10134659219)) (lf 9445602264933595480224) (lf 66528306045013) (lf 1116999922857476160)) (node (node (lf 126455045701766) (lf 1153055654153191432) (lf 126455045701766) (lf 126455045701766)) (lf 131405666967695) (lf 3187075) (lf 927847081589604392)) (node (node (lf 12550856883) (lf 828755800662409258) (lf 12550856883) (lf 12550856883)) (lf 1990891) (lf 3391821) (lf 864791188308672558))) (node (node (node (lf 7305658333200028598407) (lf 900822186498523194) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 68723839311931) (lf 882808892869345340) (lf 68723839311931) (lf 68723839311931)) (lf 7584211023) (lf 13087244328)) (node (node (lf 3825377289) (lf 96767761776648) (lf 3825377289) (lf 3825377289)) (lf 1026930679425286276) (lf 16712130791) (lf 131954482479188)) (node (node (lf 10994736881380117200906) (lf 7010564465713276665868) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 12544308436063486623764) (lf 3522833) (lf 131948912214056)) (node (node (lf 12416491669) (lf 846774597218435122) (lf 12416491669) (lf 12416491669)) (lf 15906709733) (lf 3195235) (lf 105558217064494))) (node (node (node (lf 2885787659) (lf 927847081589702720) (lf 2885787659) (lf 2885787659)) (node (lf 4362592315) (lf 1153024870645727282) (lf 4362592315) (lf 4362592315)) (lf 202317723713640) (lf 13087244334)) (node (node (lf 10805764239) (lf 1153012773199069192) (lf 10805764239) (lf 10805764239)) (lf 128106595147973) (lf 141303956283577) (lf 131952938975272)) (node (node (lf 130304007577765) (lf 855780695753605134) (lf 130304007577765) (lf 130304007577765)) (lf 6510288981) (lf 3326247) (lf 864791195556511798)) (node (node (lf 93696104730989123407757334) (lf 1071961175657136190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040911047) (lf 3375473) (lf 6443139118))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347764326446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669479) (lf 129756332032108) (lf 135802102669479) (lf 135802102669479)) (lf 1908841) (lf 3539313)) (node (node (lf 11476787339) (lf 105561438388288) (lf 11476787339) (lf 11476787339)) (node (lf 4228341815) (lf 1153049060304551992) (lf 4228341815) (lf 4228341815)) (lf 132507192074449) (lf 107214598307894)) (node (node (lf 12751995030) (lf 882802293115224072) (lf 12751995030) (lf 12751995030)) (lf 114912455598217) (lf 9445854497302812360920) (lf 105557411610664)) (node (node (lf 6936768500368374268044) (lf 8781451897892126474254) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8120967257) (lf 3162419) (lf 100067101638710))) (node (node (node (lf 1409392645) (lf 7600959378354602573878) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136297) (lf 8560118002699601379364) (lf 66524279136297) (lf 66524279136297)) (lf 1117024664621449416) (lf 3219847)) (node (node (lf 13892706443) (lf 927851480038883400) (lf 13892706443) (lf 13892706443)) (node (lf 106115691389089) (lf 140753327751276) (lf 106115691389089) (lf 106115691389089)) (lf 1990771) (lf 900827140743299136)) (node (node (lf 11611185285) (lf 936856483759947784) (lf 11611185285) (lf 11611185285)) (lf 59928551710733) (lf 210014909153342) (lf 100063880069160)) (node (node (lf 132504104607917) (lf 140748495519780) (lf 132504104607917) (lf 132504104607917)) (lf 876647) (lf 3506497) (lf 113261241024588))) (node (node (node (lf 1105927) (lf 1080963974449463350) (lf 1105927) (lf 1105927)) (node (lf 33539064487979) (lf 1153052357631524902) (lf 33539064487979) (lf 33539064487979)) (lf 13429788193594314408036) (lf 100060054863912)) (node (node (lf 5704425477) (lf 8322285652) (lf 5704425477) (lf 5704425477)) (lf 1614019) (lf 13724936103172250566740) (lf 109964249792584)) (node (node (lf 57727112241189) (lf 828750301762093068) (lf 57727112241189) (lf 57727112241189)) (lf 130855776862350) (lf 3293443) (lf 105561438289960)) (node (node (lf 12685090995) (lf 97868347342898) (lf 12685090995) (lf 12685090995)) (lf 1876069) (lf 3424599) (lf 1080963973643681838))) (node (node (node (lf 598025) (lf 1116994970223116346) (lf 598025) (lf 598025)) (node (lf 173731159212093) (lf 140750240481342) (lf 173731159212093) (lf 173731159212093)) (lf 7449731119) (lf 107214866432046)) (node (node (lf 1261056277933637640) (lf 6125057697579801018376) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 6912860231) (lf 66528306077753) (lf 13087244384)) (node (node (lf 1053936882281627786) (lf 1153049057351761932) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 581655) (lf 3522841) (lf 1117024657037197352)) (node (node (lf 846777896962130068) (lf 855785095008075832) (lf 846777896962130068) (lf 846777896962130068)) (lf 15906676933) (lf 3211625) (lf 1116998268757737518)))) (node (node (node (node (lf 1597573) (lf 837769592691966006) (lf 1597573) (lf 1597573)) (node (lf 100617327796375) (lf 140753058922600) (lf 100617327796375) (lf 100617327796375)) (lf 108807751488355205487820872) (lf 3195253)) (node (node (lf 5167489029) (lf 9150512907644345892928) (lf 5167489029) (lf 5167489029)) (node (lf 12953575607) (lf 1153025970828460092) (lf 12953575607) (lf 12953575607)) (lf 132507057856721) (lf 107214598537270)) (node (node (lf 303139) (lf 1098975075229401096) (lf 303139) (lf 303139)) (lf 128107668971721) (lf 9445854497302006923448) (lf 131948911902760)) (node (node (lf 8707709976289488437388) (lf 1153051256509267982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16711885001) (lf 3359031) (lf 864793394579767354))) (node (node (node (lf 4630683653) (lf 100061195894838) (lf 4630683653) (lf 4630683653)) (node (lf 8120705081) (lf 140751448342564) (lf 8120705081) (lf 8120705081)) (lf 7449960491) (lf 3506557)) (node (node (lf 149534520999944) (lf 109959484964936) (lf 149534520999944) (lf 149534520999944)) (node (lf 106115557171377) (lf 1153052362060709992) (lf 106115557171377) (lf 106115557171377)) (lf 16443662515) (lf 107215269232704)) (node (node (lf 88858040197222780681601030) (lf 1062963870396416008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1495254455082893324) (lf 141303956250817) (lf 102260219002920)) (node (node (lf 16107700401) (lf 855775199403425830) (lf 16107700401) (lf 16107700401)) (lf 1990885) (lf 3227973) (lf 11543511124))) (node (node (node (lf 10134560903) (lf 7600923351756606799930) (lf 10134560903) (lf 10134560903)) (node (lf 34638576115755) (lf 1153024870108856362) (lf 34638576115755) (lf 34638576115755)) (lf 132507057823917) (lf 109964249595944)) (node (node (lf 1237015) (lf 17181573203) (lf 1237015) (lf 1237015)) (lf 55531042086981) (lf 2023543) (lf 13087014988)) (node (node (lf 31338833158153) (lf 1062937482385784844) (lf 31338833158153) (lf 31338833158153)) (lf 131955422773448) (lf 3547567) (lf 109959484866600)) (node (node (lf 12685041829) (lf 107763951992900) (lf 12685041829) (lf 12685041829)) (lf 7047258149) (lf 3375457) (lf 900822184887795758))) (node (node (node (lf 109960357789828) (lf 900825483691229248) (lf 109960357789828) (lf 109960357789828)) (node (lf 1548475) (lf 130855843790958) (lf 1548475) (lf 1548475)) (lf 1080995317913796814) (lf 113262784528430)) (node (node (lf 10805747853) (lf 8560027915313891016712) (lf 10805747853) (lf 10805747853)) (lf 1646665) (lf 13872496543862660726840) (lf 100067101294632)) (node (node (lf 97318390292621) (lf 96767761825806) (lf 97318390292621) (lf 97318390292621)) (lf 2023641) (lf 3227941) (lf 102266124582958)) (node (node (lf 1098981675520786580) (lf 855787294031331388) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 15369543845) (lf 3195245) (lf 109957605818414)))) (node (node (node (node (lf 1204363) (lf 7379562420672666271798) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 140753864228980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 108807751488355205487591464) (lf 3375481)) (node (node (lf 94567463469188) (lf 1116998268757901376) (lf 94567463469188) (lf 94567463469188)) (node (lf 35738356260921) (lf 1153049060572987452) (lf 35738356260921) (lf 35738356260921)) (lf 132507057660081) (lf 927848738104918074)) (node (node (lf 1351843) (lf 936849886690082824) (lf 1351843) (lf 1351843)) (lf 7969930299079227113608) (lf 1007675) (lf 864791188308672552)) (node (node (lf 34637770743823) (lf 846773496901500948) (lf 34637770743823) (lf 34637770743823)) (lf 23623114840) (lf 3277113) (lf 900825490133680192))) (node (node (node (lf 11074084997) (lf 9150512902146787754038) (lf 11074084997) (lf 11074084997)) (node (lf 16711622839) (lf 1153055656032239652) (lf 16711622839) (lf 16711622839)) (lf 130857723322538) (lf 3408255)) (node (node (lf 18253709320) (lf 131948912214092) (lf 18253709320) (lf 18253709320)) (lf 141300197630113) (lf 68727597867123) (lf 107215269396544)) (node (node (lf 88859811120685952352403462) (lf 1153049057083326472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1504262753983479822) (lf 141303889133760) (lf 102262903357480)) (node (node (lf 11289920815357227327522) (lf 140748629737510) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1990887) (lf 3408201) (lf 11543740512))) (node (node (node (lf 13355835527) (lf 9150449853951027707962) (lf 13355835527) (lf 13355835527)) (node (lf 104466222637226) (lf 1044936280431722552) (lf 104466222637226) (lf 104466222637226)) (lf 131957302050988) (lf 10939531304)) (node (node (lf 1237127) (lf 792714907404632072) (lf 1237127) (lf 1237127)) (lf 125907571875973) (lf 974951) (lf 1117005970372755534)) (node (node (lf 10994520702000933650442) (lf 846773496364630028) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 64327135043605) (lf 3162383) (lf 113256140750888)) (node (node (lf 16443138213) (lf 130853696176238) (lf 16443138213) (lf 16443138213)) (lf 7852564549) (lf 3490145) (lf 1116994970222805038))) (node (node (node (lf 1138699) (lf 8855337980866691924032) (lf 1138699) (lf 1138699)) (node (lf 1548461) (lf 140753461706862) (lf 1548461) (lf 1548461)) (lf 1974385) (lf 136350381572142)) (node (node (lf 1319053) (lf 936839991085285384) (lf 1319053) (lf 1319053)) (lf 12101532535098123534344) (lf 141303956299961) (lf 11543347240)) (node (node (lf 130303739125901) (lf 140748226936846) (lf 130303739125901) (lf 130303739125901)) (lf 2023575) (lf 3162407) (lf 131952938975278)) (node (node (lf 34638441930791) (lf 114361961283646) (lf 34638441930791) (lf 34638441930791)) (lf 7449927719) (lf 3342701) (lf 6443073582)))) (node (node (node (node (lf 7158066364012550996100) (lf 864791190456238134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558569) (lf 1153012775078117412) (lf 35737953558569) (lf 35737953558569)) (lf 136905372803273) (lf 3473785)) (node (node (lf 3154239495) (lf 105561438552128) (lf 3154239495) (lf 3154239495)) (node (lf 175926223028280) (lf 140751448555582) (lf 175926223028280) (lf 175926223028280)) (lf 141303419117745) (lf 107214866972730)) (node (node (lf 1315073083908046852) (lf 936852085713371144) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 8560262142083443753096) (lf 1711436586065690684) (lf 100061195714600)) (node (node (lf 61027123585063) (lf 846766900637040676) (lf 61027123585063) (lf 61027123585063)) (lf 23623114840) (lf 3350935) (lf 1080969475228827712))) (node (node (node (lf 11074183301) (lf 1080963973644025910) (lf 11074183301) (lf 11074183301)) (node (lf 1531963) (lf 8560118003799113007142) (lf 1531963) (lf 1531963)) (lf 68727060930661) (lf 3539327)) (node (node (lf 12013707411) (lf 1117005965339394126) (lf 12013707411) (lf 12013707411)) (lf 9445602263833815416992) (lf 68727329300565) (lf 107215269625920)) (node (node (lf 1035927981061849222) (lf 1152999579327774732) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 130855844044998) (lf 3219847) (lf 105558753935400)) (node (node (lf 12282388627) (lf 846770199171924010) (lf 12282388627) (lf 12282388627)) (lf 1925315) (lf 3359055) (lf 900819985864507438))) (node (node (node (lf 1122313) (lf 900822188377571386) (lf 1122313) (lf 1122313)) (node (lf 173727132655674) (lf 114361827196988) (lf 173727132655674) (lf 173727132655674)) (lf 7584210991) (lf 11544059980)) (node (node (lf 1261038683465875464) (lf 828750301493657608) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 1026930679425286276) (lf 16712130743) (lf 136352529055828)) (node (node (lf 102815948431499) (lf 1153022669072302092) (lf 102815948431499) (lf 102815948431499)) (lf 729159) (lf 3178773) (lf 8322187304)) (node (node (lf 16443187365) (lf 855781796473192498) (lf 16443187365) (lf 16443187365)) (lf 16443580645) (lf 3228003) (lf 927847081589604398))) (node (node (node (lf 2885804043) (lf 105558754033728) (lf 2885804043) (lf 2885804043)) (node (lf 35738356211759) (lf 1153025970157371442) (lf 35738356211759) (lf 35738356211759)) (lf 202317723697256) (lf 878304194132918326)) (node (node (lf 12819112087) (lf 936842190108573704) (lf 12819112087) (lf 12819112087)) (lf 128107132035271) (lf 136905641107641) (lf 136350985551912)) (node (node (lf 103915728511117) (lf 882802293517877262) (lf 103915728511117) (lf 103915728511117)) (lf 5973385289) (lf 3162411) (lf 900819992575541302)) (node (node (lf 101717107957927) (lf 1098982773421408318) (lf 101717107957927) (lf 101717107957927)) (lf 16040911015) (lf 3441009) (lf 8322187310))))))
set_option maxRecDepth 524288 in
private def p19016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c0e787668a7b14f42bf4567877a11b22b0c53b1245153e257893288a70fa4229454d8c2a166a29dc10111c503d607a88e2898f039c2a785668987238c08088d488b30d5c170c2e1124d0fbe03f8adb11a90f5e09c813b00220ed40b442d58276098e1fd892c825304a448441e38a9a17da0f0c6250aed076e27c8420839f150c2bd41b9875215342f141b588ee11b20bcc5790c4e1602094c1e111b205e40ed8917022e0b54570892708b2088c47f81b51246073c0948009027a04e41fd81f1041224b448983cd0172098c123891f03c624cc1ab84e70952161c0dc426382f20b5411188ff036a248c08b81cf0252002409e83ff126210bc09c8209122600ec468807d03e211640f088d90bd216242a1858302b906d616a845904c606d20e7c1e111b20fb4499817905aa2b841f1831907de076c48b892d09ce0f1c1d5822311fe1164493802f0586045c09d813d008e015446a807f07ae073c4918209122602e425480070986131c29d43d783e2078446c83ed126605e416a8ae107c60c641f781db122e24b427383c708b206d449182090c19088e08b83d702520eac1d6822288b305e408b8113022a23fc48983d702520eac1d6813b037a05921ebc009001604f41da816684c705e408b823f039e23fc0b28163075a2b520e7c243049e158448941b583c223640bc8ae1124e06d4499835707ae076c48b811708b200ec09483e307d224b449784e70cbe098c48f81cf0c1b244c25485e90b0f130c2c384c78c4a1832131c8d906ae0f5c48b82970a32131c30885430b36098a32fc3ab05aa045c572445983c223640bc8ae1124e06d4499835708b21ea20dac1e111b205e40ed891703ae078c489891f017209040f98297036a16b62c3853d8a7a166412f453f8866059a16ac53f12660b542d645e9817206d20cec191033a23fa16ac17905aa17a447f853f1266197c0bc853f12660fb408b8ad5801604a232fc11704b6058c0eb8254833b067c0ce8ad48bd305e40ed891705aa248c14b88f70a7e24cc1f68111022e0644121855111a200ec094455180fa097c0ab854595ce166216ac53f126623dc08881e111b205e40ed89170a8a24bc0f1891f0bd223fc32f80210076010c468892700fa0f4c19482d50122244c2a880b903ea091c29e85870369197e29f893307da05e4307c117025117a629f89330a8a0fb447b8179022e04a44978117001600ec021816711a2249c21a83290cbe24c22d6c1e3123d151649a81790bd114fe47b81e111b205e40ed8917022e15140fb89230a7e24b41f18ae10252249c01d83570f5212443d3453f82f216b448981db122e07dc49181cf123e14fc28c892f126a17a615685e88a7f05e40ed891709ce0f2c0a583f50a7e10540f088d905de0fbc0bc87b087df0d5c49382df858e010c1f782de8a7f05e40ed891709ce0f2c0f088d90bce14fc30784c706ae249c3d6c2c700860fbc17045e9892a06b22a2c54511ed15860e7891e8a8b05e40ed891715c2249c1eb87ad125a139c48b814b07ea06ac23b84110bd215142cb8233052a06a22a4c5490ac111661f48179126a125422c47ad83c223640bc8ae1124e0d5c2d68913022e0f8c094803b039e1eb422c87a991a2249c49783290f512b9e312857e8f5b247c4688927092224bc28c83290f5916b608881e111b205e40ed8917017212a40fa81b90b0e14f42d6860d15c2249c16183d7005e0d5c26182d309ca139c177892d126a126c21241e182f2045c01f81e1125e0fa40944ae583e204ea0f0c1e111a203bc47141e183c223fc01f817915c205e408b8927065204a40bc81db122e045c1d583ad07c624b437b814b11ee088e09e801102cd078603e822303c2247a0bcc179124e0fbc0938ad7858e0b82111c42d022607740ea81e5122e244c499824707a21464254815d0afe160c29e85430b3218342c482610982088c0db417982f623440b588ff00fa05f4497842d022605e448f83d3065200ac16a8913048e057456b857e85ab00ac16181d503ae2364499835701220b54571c5530b5f18542d74ad78a7a2b5a2afc10101f5076e08b8ae1124e2b8c0058021007e23640e481df03b6244c499891f022a02e425483570192157c29e8587037608fc123816311fd2b8e5708927022e04a40ee81c903be076c1d683c707d223644898933123e24bc05c8357022a12a428c84c50c1a14f42c381bb047e091c0b288fe95c3045c02183ef02511e9e0d682ab11c5197e3b8865f032a068447f88d50f4e021c0b147a7886a24c43b887a711ee067c4918ae105221e02570c12b0ded2b7e2f88add8c2a15ba3d3c4350ee21e9c1da865f15b7015409e47a792620d0c23387a695b30f54016812495af154404845df8a86177c1d44ad591aa24c40438ad3886a059a22bc457075a11623b3c1130096064c099475d8ed21d9c25d875c95a309dc09380cd03dd0f7e25783df09992b3e043843302d1109e14f861b0c3a1692212c42707561092184c49f035d0bf618482fd06f10c7e12881c5077a05a218cc31f06da0c62566c2c715970fac1704ac98ba2106631685c2882f10641d08416958f18b42e84ac5907e1104421432d86420cb2561c3690a4d2b06174834488e710d40b4447188e60ed42384abf871a08a42764abd86fa0e6a55dc389072d2ae608981990486056255bc10f0245) (ReplayFast.packedGroup 6 0x6dc0a04047808e05b447f817f074601f4468404783b623dc0018055014a05b447f80470303060448f41b780aa02941f7856b0c4a15fc1ff89310b1215820c0c0a507de15ac312857f023a04f409c83ff041217da09fc3fb15b502960e38917023a04a4476815104c604f2023c16d11fe05fc468812911da00a40c0892f07aa076c47b8003023a043c091856b0c4a011c491819912620ffc56d404782da23fc0c0892f085a04a4476810f02fe234403e857f02ba08fc0ed88f704120a8c149400383b623dc0b688ff11aa000c0cb819b124624c41ff82e0800705b447f807f03b623dc001811d025223b408783a3123e04fc0db820907de15ac312857f0aae056c216842f125e24c424183ff08de0504198804701490fbe09488ed021e0fba0dbc12911da043c491824302ae160c2bf86150c4a15bc0db812111a20f540c1892e827f071c48b812911da0e8c48f81db11ee000c0b688ff023a043c0a8892d07f60b8449182970486055c2c1857f0c2a18942b78599036e04fc13088d10062060c493892f058e0f8428c854f07890e8e0b688ff025223b4087818102fe24bc46883d5085a00a43d4815a83b705b447f81c7122e04a4476814303b614ec46a83a18096064c08783a302660e841d3812115d20bf21d1c10f0aee15e431286270ad6160409083a305f9076e09488ed0286043c491819103ee076c48f8aeb0c4a15ac1f7c12109e6047c1ea89330a8624ba0edc12911da043c0c0817f125e2b3446841378bf61672001c16d11fe071c48b812911da043c21481db11a2060c0bf892f123e0f5400188f7028604842b586250aee15fc09b892309860bf603f819302b508360ca83f70af504de0fb81368007071c48b812911da076c468817f123e060c49783d508520ed40b688ff021e0834092800305c2248c14b82430a7a0572170c11d041204ea106c17f123e10a409488ed021e15ac312857f041a057411f820a841b0ed408e83ee841710a409488ed021e0574121820b1245076e214816d11fe04a4476810f005201f40ed892f030210c448f8931027e15ac312857f02ba056c2c4823f032a248c47b820b8412197a09fc1c7122e04a4476810f024a047c1e78143125a04fc47b41db8252022c0b6843904ee06320b6c1c7023a04a4476810f02da05c40b7891f125e23441ea8029024a15bc30a85f115de244c46c820b03b6071400b800d003a07bc0b48473075a10a4498820d089211e4266893509f224b2106c32905c1082e09488ed021e0f5401481250ae217ec309811d075e0ef41e184a7095e05a4499800b0a32116426241db82de23440b6812911da043c0b8892f07aa00a40e381250ade18542a981db0016006c03b809103de0ca4565892683b707c40b788d102da247c0e38917025223b40878171125e0f5401481250ad618942bb856d0c4e165408e816908e60eb41da83bf085224c41058519126624d41068923052e0bf40a8892d0936076a17ec1c7122e08cc27284cc841b07c409488ed038e245c087820911ee050c1fb81310342130a105c12911da043c1ea8029038e245c48f81250ade18542cd85f104ce112c1d28297065224b449189270416083417e82d89227071c48b812911da043c0b8892f07aa05bc468802902da247c092856b0c4a15dc57785710bf6184c2b786150be2047405f81d9126614645788af512460c7c47b814315ee07c40e0891302d211cc1df8931003e0fdc02381349227071c48b812911da050c0878171125e0f540b788d1005204942b786150be215ac3128577023a006c0b0891307e20e9c1fa83c5089624b419483e1124d2bde05f811d038a129c26084e5126a07341568538863f047410481c5063e0edc008814095eb146409488ed021e0f5401481c7122e04942b786150b360a5c1334af3821e050c0cf813095e304a447683d5001601044938329089610a40b44aef825223b408783d50052071c48b81250ade18542cd823f04a2248c14b825e95db021c0b34aeb8aee15fc09b4ae995ce15aa2d9c5cd0b652b960f0856a95ab043c0924acd885a01f40db8ae702b52ae60b78159810a058a09bc191048605640ab83a7000a04da489c11d025223b40878169002e021c0e288d503e2012c09a43a588f20e920e6c12911da0f6448941c79212072c46c81c7123e0734499812911da043c1ec802d024a15bc30a85f1126a2ae4489c477091612544894ab9921224d415a81ae922724c4497851907491ea62c186150ade049232fc11d076a0ef4306c141002607122fbc931124616262178ab881f300a446c80f911a1150e1f2812911da00840188ad7124d13ce08783d902410e962158446841f15bc30a859b04bd06de03e812911da00a4087856b036e056c1d18124836f15ac09488ed0052248c08785830a86162410788f7024a047c1d283d507b2050c49789331212245c0c0891f0486073448981f9036d083e2b5812911da00a449185f7125a1834489813f87f6046409488ed021e04941e383d507b20f6c4978933124e12bc16383c5089a108421184f305fa083c02c813e8c1b17dc49683fb023215ac09488ed0052043c1278125074a0f641ed81b71266249c0f8813f00122b322fbc56b025223b401485e3821e0f3c092458780b604fa288c04115991426284836f0a2115ee08985770afe04cc002815a839f)) (q (ReplayFast.packedGroup 6 0x188455f84bb0df116a62d585a88bef0e6c2f8c5d70bb2169c14f45c18c7615e630185c089e7019c073440389a6145c1cbc28706f7149c159c46f0735060637d81810e022aec2e786350c66144c0868403098a1bba0c0c18106e217c437784df0de615e4159827904fa08640de86f0856706041c786f500ce01cc38085130df22af42e9861d0aca16e42e8862d0c56173c31a863306f617c437786f3072e2b0c29380e106ca0bd41ab84f3124a0a4437841818be21bbc26f8579072e1434203818105661bf424c841f09361bd4039806712110ace1598aba8be315ec37944299576175c2ec85a7053906060c0810d03020e5c2bc850904e60afc0d5849d1419060637d86f308521bc438085610dde0e5c2bc84df0a160dc41488180885309f428b83970af2142420383890af61bbc26f850b071e10a437a85cf0ba6019c31a861d0c6616e4293836505ed15ee110857a8b6f097414e459d89be142a2ccc36701c1165603380e0880713642014593870a0e622c8c3770b130a3408342b38bae176430282b308f9161e14881068807100c2934579847615e22c1c61d0b21160630e85648aff110455a44dd89ba136c1e245798de6087437d85790af70a042bb45618a26158215bc281056e1002097c12f0c651306260859b0c2a18422bcc2370ddd15de14f85a70adf17642eb8aba8ac310042afc6330c6a154a2abc9d7137206544d445538b9e0e722a7c5d90bad153605a80758132042a039c073001201d2214c4290df1150e110829e8a7b019c17a453b8992132c1e244f38a2a097428e4397872e1c021d1c45f0a510e5e37c86fb06fa0e8c1cb44c5851e098a1d1c3a30de21be425a84f30de61bec1be8517098a147411d851b06a6173c2e886350c5a172431985c306b21bdc166832508821bd41ca86fd071e107c122852f0a4e133c28744c5898a1be2279c25d024a1316315862d0ba210a2261c5ab0b2512c62eb85d90b4d129e1c7841f0a1d11be2e783ef8c6a18ca1d1c3ef0746043437943a38df61be455e85cf0c6a18cc380851307461004377845989be0364225c1bd046e0862200c4d90502149a1f7c7010df2144c20083ef074510a655e86fa8803041c06c86ef09b2144c37c840108070a2c37644018a4e0fbe31986350df6173c55e43a384f20a4429384d90ddd0e861488262863f0a0c37642d58a4e0ade31986350b420a6a159c45f0dd90ac62e8839a84c70364083421185d20c72106c62d0c55082e2e1862d0b6d076e1a9837d06ba07465648abc839b14740e3c39b032f2b1c3154181837a08620acc05f0169055e2eb85d90c4104be31a85a0824b144c28e41238062048a07cc5130a5103d6201840106f1029621a846c80ef04642018586802f07dc1fb8af28007242409488ed00ee234401481c701f2000c0878017047e094447f811f00fa15ac312857f02ba10b4217892f03b624c200bc1c707de15ac3128577002e23fc0528934802f071c07c8003023a04a4476810f02c6059400b8087077a10d40e2831f11aa24c40f888f70342012c09740a581f2071c052891f07de15bc30a85f10ad618942bf8077025223b408780f5039a122c499893103b2011c2af88d481eb03e41568124814b074407c82a3025223b408788d9126a02944978ad90ada189c2f38125038e126c4968181032d0296001849508ad01fe2a9809080ef0474001815702b223fc03b80f5123d01de03b892f038e0fbc2b5862501f2047403f820b126210bc10688f704120154052420b81f2000c0edc4830f4d01fe03b892f038e055c1f7856b0c4a15fc07c811d025223b408788d500fe0e8447b82090416011c49883ff09060504237805b068101de0e383ef0ad618942bf80f9023a04a4476810f085a084400880770106076c0ad421181f2130c21681c707de15ac312857f01f2000c08e812911da043c03f83a102b623dc0cd820912620ffc0a081d38012025a0abc1c701f204a4476810f047e094447f83ef0ad618942bf8157125e10b4108815c82af03e412888ff025223b411f81c707de15ac312857f021e074c0ab821180fe130a0e3c0f9038e245c09488ed0286054447b817f1259074e07c825103a623fa0edc8d50336064c49888f707fe08240a041d38a7623540cd81d3086224c20e9c19b032624c447b83ff090611b20dbc54d0add03e60db80f8835b0e3c1bc40f9800603e40e38917035a1bcc11086ee835b071c48b811d025223b40a1815105aa23da07cc1bd01f1067602a80590215065e09488ed079e11dc245841107e624c2092c003035903e6491819d01f2247c0db819681f3071c48b812911da050c47b8151125a0fec0ed800301f224bc092849107ba108c1c781d30a160acc0d841db823a12c4108860c833b248c001819d11fe076c48f80030de2238c158827d0de5076e12186f0833b248c001811d0dda058c0b2819d00220ed409e88f6836f238c15b8934832f071c48b8297000604743c7824311fe04a447686f30286059447b83b5036d049624883dd07f6108207cc12911da0f5400181c7122e0474087814311ee0fec09f88d5036e23fc216807f032e056c2c186150ade049456c80f8836f058c008813c8303071c48b84e703a624ca0bfc11d04120fec09d416d88620632023c42f033601fc0ad400382da23fc0ed88f7000601540238180814b) (ReplayFast.packedGroup 6 0x144c5698526958f2b1c276417790060a2c42040e982ee03a2588c4c30c7d1e661c084bb0f312c3e2b286110f3d2c3625d84ec8b3b0e3c20f8314847308e42ce41b988be11f2030c087003d001e0dc8061000d2c2e26c860d05161dca229c43308a52c2628b82890a4d2c1e11888f6960b163c2b14b0380a22b32580c03915ad2bfe2e68157157901a603480b495fb176c46880b495f714bc2534af98976173c2e885d307de08342de86ee95ef0a241d145df8bbe097a578c06504622b62577c3a90b660b42377c51309a21bba576c10d01e12b8603285c295b72b54567c5b50ae92b2626c836b0c71177e2ef859a957f153c1cd493385d20cfa498c56f0c5d23b6190839489b7136c25948d780aa050246ac4d90bf11e8e50289b1028e268a3d0c5790ba91e7604580fa8f370ba41a647998b0e0d723cbc083012d166631b841906b90be617c82f706ae16623bec32f0726146a37dc36701cd18d626f850e8c5b12d446a462b8a261492270c36909d9070627081c10965189e1c9852488d711ac19f4625837a095230ec42b0792104c22485bf8b7e179a105c51309a2149206ac2f904160d62060c0d50181186e1b382f48c2b1344293460b89a218322b4c4110ad2179a2a8c03905b5036e06d85508c132af4564835886b70ce42e0852885630d6c20c82b08c07034c00f45fb89a217e628985268bdf110423d41bf880e1432060c1bf018117b619083348bd30f3c55b45e189760e64564835c8bbb034c060424b84960e522a3c54707511766001812903d1173625d85648b970c841994215837a08522e4c45f051614aa2e3c2e90629170e1128aee80a7014c1bc455181aa007a089c1130aa1100e26c86fa87af0e1c201412387b6048a1d2c11b07ad0bf61e483a48223044417e4115822a17a20ddc115037504ce088813282630444098415b8226056a0aec11302b90b4616182d085a70b0c1694121821e04821aec35306b90d661a98358823f043c08f45418c2a15022b4c6270ad115b6313856c8b7f189c2f7455b8c06156a1b5c61d06d516f630e861a8b5718b42d5454b8c5a152a2ddc62d0b7912ae31a84aa872b18d41ca459f8b3e17b22dac59f0b6903b62e680ec8b2f17ec2cb45b98c4a17e2255c609095516ae30584aa875317841d445698bba0ea21cac5c90729152e2e5839486d7171c1b543238b760c8a076c56901d9001e2a580068a831504003413587ea044409a456589a62afa023c113008d157608d8aec8233046456d447382362b3a1a7c11b08e50b6616382d8828304640a041638236058a09ec119027904ee08c813a8273046409c42db858e0b6a16ec2c705b905a608d816882cb046c0b241678236059a0e2c11d03890c7e148831e84470434262413f823204fa0d8c16b044506a61c7841f0a1903c657887a1030201943ce83890aca06c43cd8abd0ba2174c316861d0b8616e41a7879700e603c40d485be81e31e8c0c0855d126605442d58493093e243446e88e90a322b84481890701e20d5c46b45ab825223b22aec35312620d621a7c79d07121e8c1cd85db0b5615742e8862d0c56170c28982250efa137c1c7841f0a1a1e6c25a835306b2146c1a785d780ca02da1a7c3290f3106c60c08565044a1df426f806503620d3c1c785350a1e24441898a70869f1e7455d85db0b5615742e9861d0b72175c2ec8605030206c40328073069e24222b2c79d030201941c487a30736174c2ed861d0b5615942ae80e7019e0da4306854d84f2153257ac09901692bce16682f495e31e743d08389073608dc3be80d1043a174c30e856501ce01940c0432b86420caa577c0d115b30e2456c80e6898f0e242638abc95d7037c56cc5650c3a174c55d44c7898e176a569c61109d92b36019806c959713bc563c61b0c3a174c1cf47a183021e843ce87a30f360e2455e85d70ba6176430e86210aca08c425d84ed06d223da560c2e906f12ad628985350a3a107c25a850c84330a4406c821892670dfc17c8931859a1e62497c12b1485244e55d85d70ba6176430e86210aca0e34118806b081a244a496c58101cd2496097829e924718742dc49139226039a48fc6fd0edd18ce31a86330a4d148e291847c8f3f145c14384d90a4d0d3e3cf8797069e0e14034840b05ee02d423e82e30132116c1a3435b86a60d6a489c36909dd17fe23f861b0c3a17fa10fc21f053d151e00385cd0a8d23fe08d8ad291ef019407348d982aa23c246ac35301860d72468c5ab0ab916fe0c0807300ca244229fc6350b7d03a608d853e81bf03a41b180de8df70a2c37d47a987de17f2380c58f0b41180630186008dff0dc41bb850a8dfb0a0c14f46fb825607f2379c3491581161631d86030b09085e10b862a8ddb08342d145878dda13b20c0c181021a161a18fc0d90215060637d86f3063e060437f838709a21c04306c51306f5085e3168618842b08541bb82168b0f161c262860c8de30d4c25d835c8b0f1bcc30681810dfe036408382790b0e18cc31a85a1045e0a7a2c3c60d01b218342c381070dfa1bc23d3c12f05391e3e13e829a8dfb060437f82790df3134428b85268def08bc37ac4d109d91bbe274852508f2146a376c4190c31197e1c381cc8c270d4c16683588b1f18d42c7461187de185a2e2c6350b8a0daa306c6ef03021bfc26986fb070e1c041cd85d70bb2))) (q (q (ReplayFast.packedGroup 6 0x26fa5f3c241048e2702282c42d02b901de03b814100b20de2212cadf15a90046008800b00d90c3e282830f08490016099800502b52c4e1108b1289e70e2c2794be58b9e0fbc1af4be397c21e6c1a84be1871e0d425efcabb167602ca313c6271335211e077884697bb021c0b44bdb801602aa237cb3908de18525ecc3690c650cde29f83ef066d069609581a497af0fbc29f84670b97172c292462793a605444e4433984fe0a7a19bc339066e0d9431346ed88ce1bb25eac5db0b5208bc140829e97a7008c1e4832905e60b425e8c2810f4e048a5e7c38709a20dea308c61102452f361be835885f30e2c17c40d586fe03525e5c23b15f5243e28c890e9793087414f4b7f870a0df445346338c661682205c40b16fd2f1e1128402978701945e14ab5894e0e3c55a45c3883e0c62035c06b0b852f161e98546978708940734bc1952a14645534bbf84622b2a5dec0cb0181107620e831897770f5409045f384ca04dc2f94bb98932276a5dbc8e5134e05144db4bb5870e12c223eca1908f92ece14b89ca96d327344f74b0d823a046c12942e585ca0bd2572c4d1158d05ce1c08b0c826b2b9409a4167807602140b98b6902cd17c62f88abc8bff11043c4451d84b603ea270c25d0a2a17fc28e44b189620e6a1b1c36309c113b64ad8911015a2612275c40909d5109e21384ec82b302640ac45cb86ca172a3bec5bb041a1df25d8c5a5053d2ebe25d851c867714fc19d4bad87620ee421043b587560ed25b9c3b905920efc5b94bab8636123c18b43bb87660eec2104ba9868e12241a04ba782e2115a5d2c409141d2e8e1898424967f2cfc0f44ba184e60afa5cfc1390276016407a4b9d822e046c0c34b9b86de0dc410d4b99855a27b25cbc43308a10ed61da8450972b10cc0b44b938a322ab25b3c04d00d90fb61f6817b16cd2e460be8456971f0fac5c6c03d15ad2d7e1d78b5e971706cc0f343af875e0ef42284b898642119c186852a970f09e41bd4b5f87ca13320f5c22909a616f42c1856503f612d40d981ea91870a241bd475d889a0f12378c05f15b115be2b788950ade228c2b784bb11360e1c1cd85d30b7a1bd411887428adf15bc4618223107e232425d85650c2e0fbc46485fb051620022b7c6f10ade088c41d84e515c21d72423cb5f020d1bc62b784bb0446211c57087688adf088c378856e96bf042404180bc8adf15bc41d46f184461bc4423856f8aca15bc31046f1870e088c086839b0ba2106437880c3170e035c06983870736174c2de827301f61594344868b0f122a0c5af4b878b9e0fbc086810704f217ea3cdc31b0f360c625c2c20d08320e0425d8359170a13c2304c2cd0c112e16192851a8b3316642934b8385062dae49285fa8ddb0a0c5b545ff8dda0a72277c5ff09dd1c0614f870103f52e0613e89250c292cce1c6822f09dd085e10b851a9507025413b80cd01f5257e16483788a972a0c544832912bd0f861f08ad689e30d4c2a544eb89d60d842784b2788ba170629585c1163102f606b80bd003d2c1e2688b328b930e345834455886611522d5c151164d12ae26c85c884cf0e34133435586aa12aa191c3550b550b1616283228247144c200410f821e048a55cc11b15710ac61be82b08c2b145c13e861496ff164c5bec5d50c0211fa5bdc06701690cce28b83328a3f097428f49cd939a0a5c4e44b7987120e0c36d4b778a5e0afa5bac271057d2dce23683469477019456c416582ca0622479c8f31216288c0a28a3a8b3b0b1c164859c88ab05c422a45c78692171a2f0c3870bc1025e0048011012d2dc601e8b6f87ce2b5a5b6c7450e7e12ec3a3467b8cf619f41e240e9810a03a25b5c29f025e14aa59ec03b16792da61d6860e96cf00ec3074b6587f604ea0ddc4a903752d8e01b860e96c30c84289833296bf024c00f4b5d95d22b525adc05100d9078e2ba81e3088d2d663f4846711210ffe1ff813a96af015409c4b55885611225a9c05102792d46028813884970fec09e42498492092a5a7c38510e52d161078b40809301245a24b4d80a22d2e1ff813c96930fcc209404b809606845a24b47834e14c25a2c3f702652d0e21a83ff08e915f62cf857c88e311dc2384b418052047a593c15312012bde0128ab6947f016c02a83408abb10cc0b8855c943b0f544778adf089123e61f983cf164e23be0148ab68af3119c2944089814e02221afc51715ed0cce22e830d0a4a0d841b283990f420cca186c63b0c7a15e42a7833306be0e620b2c16502d202140c742dd80720f8418682dc8287050c5138a1d029223ba0a1ca3f0286053c47c4a3f9232051451f4a198c021752479ca1902a6051c4794a19943223a259fc1ef017e0712563c387158d2cf61f4860e94a3091c5284b3b91a2176a50cc14d14312b2e1c3840915952ce61c3839a815302a4053801e966f0e340714b3586ea0d1a599c51309da184429242a7854e276a598c0f502812cbe0858b2d86ea0d02595c5150a392ca604180aa857b09b415e4b2788262c962cf85749647145c1bd4b21938e272c12389b8963f13643064acf959e0b42290c4ed042e148258ec0d3020d2c6e19e834c96330c8419b460381ae180a2c3c4bb0b0d147e22085150a3d161e2c38358962f061c239818e962b010456b48c5856614aa133c389118906de09081b704cd2c4e06880e295a7) (ReplayFast.packedGroup 6 0x18f42de854f11be1a1c5f4868291bf0e341cc85cd0db51f0e28b868f0dce1b441438be88db31f0c41586d88ddb1bb433947c3803a1b6437283970dbe2af42e783ef0a2e09f42bc86788f7712ec49e4789814619e236cc01d0d7a0e5c35b8b390b9e0fbc334851709a2119c2924685814602d2327c06700ca193a199c01500361b4a00ec01d0d0a0ccc111855f0d051a1619986850d5d0cce00e83970d0a0ccc55d85cf0a2e1b5e5eb8668866700741cb832106661b5c55d85cf07de1e7c210c22308411b5e297869706960434506460986fa182234bc2c7001e0b2400a838f083e01b418d401d878608fc34286b704760e5c00e8273044604340e286870d9e1364143869702120aec04c852f164e1b8a36ac9ef17ce277a34bc397077e006c1dc801502c6028c23384750156050434b46d3821a1ac605581088d2f261c4c481f512f5157e2af879e8d0b1a1434b8673072e119c598469784fa2de43c44685872e145c13e86e70da22fa433e45b781a22b243cf4397872e1ac436a83890db20e6c2e785d30bb60fbc2de85a902461a14369866f0dae06b434b827d0b6d19be11784d102e5194e25d8ae4872f1b641cb86d70da612ec1e183b1099a088c342800f07720054329814100da019447d812b0cdd0e5e36c83970d2e1b540d6868509b22fb4145866e872f1b4c36a837d0a2a088c34284d9072d1e761458b1e8ebb137c06c895e8e4710ac1ea844715be2bda2fcc44f0eb9058e086828d051e09e4391816304e617e43dd87c30a2a0df455e837b0ba6176c1b4858111a21c0c03280b70f3a03822fcc4d902c61c8c0bfc27917d9058e13c872302c6200414787c509b217e431c85810c6e083414687d30a2a07ec401877504ea1fdc220851b096a08ec3fe838301a205fc1d78b3f030a03ec38680c301c905fe0bf87c50e1a089452c41fb89ca07ec391828d051e09e41c388df163e1eea46fc7230a2a09e45e74723851a0a3c13c88050fb21f2c3ff851709b20df41bd456380122f6a0e9c08303a62ca20b1c10d051a058c2b187d3051a0a3c13c87d7070e1eec26c860d0fb1158e0b181fb051e158c40383d70f95158e1478279057e2e243e442bf84f2182a0fdc28f04f21f1440187231009058e5c9816317420a343ec4163974209cc146828f04f214bc11d82bf0f961c4c0d384d901a22a7403282250ac6237c4f2858f002207ec0b1824713792e861478279171214bc3818bed00ca133c4728bcb00e52e661cd83610bf12e4e297817f04762e82391c38d04521c8c3fe4b8b84f22c7a5c4c389163d1ede14087b181a2019c1c582210a3b1474073478d963628522f8c78d0be203c23ccc2830f311e363d882230f191ec63db87b1157a174c2c08b7d953a060259dc05f0f351de626c86888be32cd43bc82830f6e17c43d84b358456060229ec2cd0a792cc6289825d04fa2b8e3d385288b2b0e2c2ca4ad389be0de2560c0d1178d13ce27987a48f3b030c3ce4ab185160a1c3b74a9d871227ae0688bc2857b043415e484596ae042241fc34912651d9e1bc8207166115f61fa84130afa1d9a41dc59f082520d6027806c837702e40dd483383ca03ea031c2ef00dd001e0318006905708bc5c048218c060de21adc46706b5204628b85288f8f2cec0344799976a0a7a3c4c25d17651df61c0872389761344569468b89be086a172c2cd05c91a261418b888b3316f40b9454d899e17e2263c72308422084115806510761084410883f1576131c2ed80cf0b5223442a6829e8a3b16045d842a184560a82210c68b0d12108408681070a3a180c54187888a3b1084139810d020e033c08480830a3a03ea210c83f0712043414a8279051a20443e3851710662aec2e785db07de23442b78be906f614a44228835099e0da422d851d0f1209d407d808b0842026408180b100ce20ac290c38f1581147641f8abb0ba616041c480c301c2019439143f78512119c28b852c874f1c3c1448732800b0fdc2178195000904460f08ae70ece0e9c088445987ba1142211cb7d0739108659a81048033006405543ed87da022c220817309761df430c43ed8702110425d87990a42030c28e42ab928a02b446e42a395c602420c8c24f032207e43dd41ad852211620d5c4230842137c0d6417f82fe0a343e9417f83561664068851709b205fc15182ab054a09e438682250a4e18e42c180fb03f60fb45c545998a2e13640bf84b504f2030c3fe83830b310396112806501c906ae14787c482ff0a8c15582ad054a05fc0d5850910061dd40d3817d0e1a2004204880513d62a7450bcb93156108e6146828f038906ae0bf82a305560ab411c817d092206aa11cca1713ea284c28c880482ff0a8c15582ad054a07a45cc8775034e1c344008ba502fe2fc440182250f8a08e41c78073176d2fc6118870c974b14245d28802953b2a742738a9697df00c456d82d097330a941558b9881ab0b3406a48ef87aa23ba2e5c53f07de172a5f6c3890c1902f60838109019a02f4043825697d70a3408682ba908f033442343a38a260e8a5f4c46706420c342bc460b870e182a5d9c4b10539112e26f844a96d3016c09e4abf84f60a72302c47f157e1812071c0d10452038a15bc221056d2bbe268822f05a923b61cc88ed0b9d0b0e1618aee939b2da44e68bb313c9073e0e78110937f2f9c4f78241049e)) (q (ReplayFast.packedGroup 6 0x4c130867b03e607dc28c89ab03b226d2089c99903ee131c381845f134a2c6c4d14049855a0e844224013852a165c344400d855a09c40d3829513de003411f801302e205ac0b789fb134219d44a54013847e27bc4e08253037a004c4a5804911c22d444d7816916ce25c40c9811282d300d407d404980fa02b44b889f716ae2c6c4d7804913f9004e0bd8183134227ec1ea820f02410036156802d04e2069c1d789fb02d2252c0bd816f13420f540908571026e165c15689e713de0a540db825f0a32112433f89ff03b212bc119899303e203740e288e1002600340364169855a0ebc4fd827113de0a540458169031a270403e883313fe146428280fa82d30a540d38271055a0ebc4fd802d13ce05ac4d088ef0ae2165c2a2834f02d227f41de867f046607c433e8b1d03891516008808712e202b4470450593f627bc0c689c103aa112413085450a090ebe156802d04e2069c0be818302e226844a58b410ae2165c09b80fb055a279c4f7829504be112405f83af038a1a4e0f88689846619fe27285308cfb07c44ef81f5135e2d941d289f9089211e4399467b93f607dc4d9456781ea2d4a11ac45f04690ede1db856688931b544df8449048626ea157c2af0e060a1c3824679898e117c3c68a0c855f0a241458714846b1ea42f7402d846a0a9415a82af052a27d450086790e062114143802c8cf30ad415281a7046a19e422f8a15021207e658d8a0c805b26dc0fc89e3039607244ca89a7005a083c08f4679898e1c3c1458a008ceb083c477467394ae053c511435b81460d6a338c9310a3d19b614e85a10b4e19ae1f7854f173107ae13f870081c716040f580c301c519a6115864084d30a3413482ba8ccf0e2c49185810df60bd2332c47916a9197e1e9802b05a1187623c861c8c87021c05546418c821c5c11487448c83088411787248c330f3c0a98ab68c2701f40a2804886ab0d544a642678706099a308c1a316f5073e1fa81ce889326fc4ee424f951e29f41278a4e832306444db4197832e146a212c3d5084a11222d6c23f08e51546183855087b30f6456a411583e609042d681148b8b00e45b745bf80722d9a2cec3cf028e0fd42094553862601ca243c2ef00e5112e22f85ee86ff127c1a8433387560eb4236419586fe184a0b6c46d014a05b20aecae902b901262178195009105e6217819500fa0126024817902b505660ac801b06660d24335866d058e003c00a806f00ce19c4166892b093e241a199c3bf07860ee41d8867b02b219cc199866900360b2419f845b0a26108c33c859d0cd6164c2e783ef024614a4332827904fa0364225866688470e1c159820a86670564199866b0b3a19e4339801b05920cfc22d8b390b9e19f41f7820a866719cc086815900360b2419f845b0b2628342e7852f07de19f4105867882b3056433982230cca2aec2e98581153a190a0acc1590cf20ccc33e41598ce6121c3398675071e19c455e85db0baa234430086730cfa19b400d82c7059211042f7842308b6101c1a381590635121e33585530132121c32143338ce619a428983330ce10bf61e483f305fa16fc2094599891a2c6a1fbc03107ed038e1c680e2857b0a3415e458784da2faa229c17508a5154e5b9801a830b061459e452b95f62ad20f5c0d103d50e061c08586890f1f1c2c943f787b62b3c08743a3944e053450d4397810e04221aaca070652280a173c3d515ed0b964eb89d508f2274a160c3f9086a0d3c23a80a5014e121c596810483670a0c1d1401d8f861b9a00dc01d00361a6c00d82e507ee1b6c111868704da0a3414a86e70c8200741cb82c104aa1b3c0d984bb04520e3458384610a260d4c26981730b0e185c30c82cf0aa60834173812506aa177a1fbc01b0dce0b9435b822f07ee1a1c26986db0c2205ca00dc52b0035154e26980d10b8914ae36982e5003a1a7c34c822315fe19fa00dc01b003a1a441cb82e5070e0e6c2e783ef09a207ec3334333897613441c3839b0c16197c2e982970b3107ee23382830a55006e1728387072e006c35786bf0732144c36b85ce80370b94268839706660b9400d801503f60e1c1cd85d30b7a2f54337868e86671b34344867085cb0ccc172801d0d361a741cb81ad0d0e136411086ec86670b9435b810d05ca0074199869a866f0cdc2a9468382a223a2186c321061a172c29285cf06c20e62172c69d05ca1b4c34142e58d3a0b9435f869d0d060b941cb83bf07860ee41d886d107ee1a3c3bc867a879b0f342b4468385ca007434f43338036005435842e586660e5c1ce85cf05ca1abc28986d685cb0e5c00e833305ca0e742e783f707de1a4c3414695871e0c6a349c39d0b9e0fbc2898bd702461992341c1230d050b9634a86911576173c2e983ef12461a641be81230cfe1d741c7869300ce0b922a1c27f0a850cce369801d044619fc26c8bed04f20cca369c01b002a0a34369478984da14bc11d8bea8d630a34358469d872e1e2400d801501561a7236cc06501691a763728397003a1a7455d85cf07de1b6422d83368db31bac18f868d0db2043409186bc8db325d4233867887ef006c00a81fb81560c7a00ec1fb003a1b641cb82230d1a19e406884d907ee18e42c18bc70cb51f0e25d86da8c7b13441c38517118507ee36c839700360054111810d015604240fd85170f8613441fb82890c72) (q (ReplayFast.packedGroup 6 0xf6c4b0802b13162d7402340918b322d344c58a43028e04442b5810e80f700ac03d4083945a0f6c01582ef15b60e4a03eca63010601f454a8497172101f6041892112c200ac01182ef15320ca41c985b50aaa02b4048898b00fa2a544fa8a4f0b3204040d8816b15362a3c521819f0ee1020e490896100460bbc5168083153202ee54a829901762a5c282856b15ce02b44c585990aba27d454d8a4f020210bc547819902b502ee24b83dd08aa293c056834d13160cf409f81d2810728b4490832907ee01240a28a43015a04fc4c540238046298a03dc2a305a1008e03989610c36008c54c84971529008e23b8a95093a123454d802306620d2a011c42b152e0fcc1e48921010623340118a9105be28b402482e7143a1c8c47c856b0ae615d41938593070a0bc42dc859f0b9e174c234841109a2144c31e836b072a02ec03d80ec804710ac1f983c900460ca41798bd30d8216cc16185f50bd61114209840f09a2055425b8ac6853301f403c85c1149d08ce1948a95060e2a420e9ca9b0c26290a041c4a70106072e148862482ef0bbc1a5408382ee129c119828d021a161c15e8109034e149c12a81cb01f6095c0e9808311fe20fa119c1770466207c3f186650e82262c09580a30a4e290c44583ff0de508ce2a28527076e0e3c5cf8a43075e2a3c14c85a107de27d4080898b08021f1442181a1046510065e888050256048c3b24177894e19d422b8223051a04342c382bd151e2c340838b1d0212003433480d7014e2d5c5218401047605dc5418409003e2eb454b45c18aba262a293c0731242019430e44a794c619e4253852704c218b2293c5270b82088c42982890c5b2a3c08089f48c2b00cc5b344a78cf2149c2e0822301b2042c32f898b094e01cc54a8921091a02b454d8961033619b2253c98b014609e414e85a107de19ec43186150a2e2c2445f8ae3099e129c0d0862c8cbf262c051888b0cbe19ee1a48a948a4f170411187d30fc609f428b87e3053a2bbc2d085a510060fbc491858109be149c1b4836106ca19ec253821d11ee1c3233dc7ef00ce0bd43fb87ef059a1ff2332c81f0fc62d5c49787408b8319942e046798cca19d60d78a628b830a4c54782610b821f8a336cab9149d19a61a68a948ccb04344fa465f80e6171c49045458a8a08f4540462d8402290a30ec0670e95115e22b86191531186e1a88a948c3317c43d984410f551656033838b124616042ca45dd851623522e3c06700ca1ce222ec45f08ba1f7a2e0c2890516203a2cac61b0b29169e118800c8b2f119c05185c08b1f069c5bb458d85060a0438142fd88f20bf22afc3c90cc9151614a86688a0b009430c43938652197a05ecb0d01790cee1f9861c85570aac4b741fb814607ea0e1c1c30bb907ee2338283074207ec57185a106ca0e4c19d4219837a08620dbc2c9036d064e1408192895f0a0c33640e780ca08ac073442784f6138219cc427163104be255812f06710a3e141828e886b137c11b850c884f1e841ce4401898e2004095876087fb1fdc418812b0ea50ef61a0801a876f0884115872085770aec0f443af85060a043e243a7896a13821d0c283053907ee3d381fa869f107c2e3433584561bf2130c28304c10b0622f8a76855b0ab410d42bb8c5a079a156c37901ea2da20dfc1bf08fd0a3e13e87d884e3145c0fe880484c309f43e9423988be0a0c119c51315c507f622f828315c507ae4d489d3029a2372096c38d045e09fc06884d30f620a7c0f584270b4216942c785bd0b0207f45998b1313d604b41e581bb1076163210ac9eb160a2b02107c4d1177d07e621a83fd08e906de1a3801a826b04d40db887e83ef2f9455d41f381162f7a09ac13510c2088c417828709b207e445a4135916a07dc45c8135074220bc45d81f30c1507de0fb887f116a04d41d0882f050213640fccbed117507de11d8135116a0e240fb85cf07de06b4134882f0a5e22dc25587f483ef0e6c45a4135826a043443f413583ee22d40d688bb117204d430541f78fea20bc14588b5021a21fc1c482210bed07ce14587f4836f1fd40db88ba83b309f421441b7836e08ac3a841b785060a7c2d085a707de153c5cc88b483271004110892482d308ac032829d05aa16941b48361125904d614187f4823f028c19a4113828e23d2024c921145a054c54b402d85920cfc00d401385720036138802d001a0aec147801304e200b400682bb034e0124263867908be25dc50a809f07fe26dc1468193138a05ac0b782c1134e25445078029026a047a024c00d04e200b415d8013034e0a34024845f0e66157c3b0404984e200b400682bb034e27b450a83b707fe26dc0fa89e30472034c0fc8104802709c4016800d02c60aea006c013001a0ab413882570091005e57e8aba8027003400b8013047e012611182ae802f05bc0b5800d055a09c401681a713ca267c4a48b410ad607840248845021226b400b89f3163627c2024c16f04e225240b5899f168215c42cb802d13ca069c14a8692802705bc0b5802d052a004c4ce8b45128d004e0b7816b02e2003413881a70026012407d4013855a253c4a083d5024215c400981f103ee21144a1404982d605c400682ad034e01241d382af0e0a0e5c0f8845f069e004c50889a50ae223ba024c16b02e20034156802d034e0a5402482150212044c5a08571026e) (ReplayFast.packedGroup 6 0x6920cdc14b135104ae11d812a82ff23740e989d08257088c13b817f02561dac39b872707ae1d92095c17f044609dc14281a703360a9411184d102561f2c1c682891646210a095c22315c20a1c09588048337088c153886882ff088c13b821d02fe066c392871f055e1df20cdc223055e066c26c8bed0ec5066e0cd877d0eb5066e2698bec82ff09dc11182a9043a05fc0cd87c50446210411182890efa20e20cdc277050a069c0868a8305520434143822300ca04ac0b1810916ce24120bfc5150446043410e826715c205fc3e48a3b05120da41bd417f9672174c2c085c9019e0da40bf8106825704ac1d2819a8553088c10e82b505520fd215ac46d0e690aa61548ae110250aa6570865310190a1611d8284854f2b8440a4285854e088c13b8267050a1d8c39a82070e490a161538223050a0a964248ae111950a161538285021a0aa415289da85530434111810901320af442083f710050a160868a83054e088c13b82a9056a042404c8b670776019415e890510820a1440143bb857a219a153c2a704ee0eec3b287370c7a1c4a153c10d15060eec0068223043a0a542b783ed080209e415482a687db1c843a9875b09a60fb2200c10d020e035c0678b1d04ee088c236826704ea08741cf84010ba6160459b80c302b6024c00f811d02361122236c7150e622bfc39743bb852a15bc0868a83081201941dd8065021a0aa415a8b1d02122d9c23643bb821a11bc1528109020e2d9c1b8837506ee24d449b834d175a0eec053882088df29c45398ba3122111b64858909175a0eec054834c88d312ec58743a585520e921fac867101e0fd43e9446594a229fa22bc55314e1115604c82bc888b0b3448342a7854e299a0cdc12b03350e962228a3c833728e41d283ff16ae2924532819b12f911161d283ff16ae292c53b819b1309103e49e892b06ae236a13bc23b04460a3413b810d0b12103c1358a8307620f0c32c86870dca056400e84cd025620d403288fa80a720d4029806c88230194058440f843a04342c480cf081e09ac51d865c881f08ec111810d0b12033c10e826b14761006324865515fe196a135c10d150616241ba83710b2209ac1468b0d017a2084049815a842f134428984bb042e05ca1fbcac105162c4446a43f595820a2c2c186390bf50f8e2448b43147e2d2a1edc47d07350b3e16784bd17990ef626581ee876f117c315438b88da00b215bc45f118906960d284aa8147028c15b434b953e090c5294337823a045c0f4427184e221b217cc47914dd0af603280168577017c00b42b788ce0cda159c291039a189214ec4b5018607ba0d8c22f036100060a38000853307342ec429784560a62015c3c9005507b60e681ec83df07340f741e9839a07a20f3c1cd03cd038e0e680e284df073415d4115852e045205ec26f017906962c281a484ef2d5c09c80d7021509ce3bd825b86be1db2109c6670ba507360e68212840f0acc3cf41cd8716073415e820704de144c130825b15dd081e13b87b4839b0e2c28981cd057a09dc12d82b6839b0e2c1a5838b04e609bc13b823709be0734103826109ca144c23b825b0cc2198c3ba87af15c605a414e846508c6168c2d284e1041a248c2c084bf097214ac2b482f90f490e2e13782bd076e096c13b84af0edd09c63eb879d102507f6314866b0c5d07360e681fd04e209bc434427183fa073412d8273113e09c446441fd839a07f413b87b283fb09cc13b81cd03f90ade15b878683fb144c12d80f103fa1dd20e6c21304e614d41de826f04ee0f6c0e6838b0f2a11bc3dc438b90aa228430582890fc9073611b827304de09dc12d838b09be144c44a8389157a07342e984b5124616042858509071e101c43b82f980ce0be21edc51304b609dc137827307b6076407843db81e207f43b743bd857a0edc13b826f0ac21dea1dbc2bd04fa096c214438b8f2a1ddc1c4827b17650e161be8b4e86d70d5c4e741c7838e2caa1a5c27704de1e4a178c95b05e229d2193c92b11a60ca449c42f1865229a2173c14711f90b7e1c5853c857b09cc10342a39032089439d429984620894411424b91ba274c0a9899a8467019448a421b91ba273c17989d2842709dc2f8420784ee03c20e9c34900e5011e1028046836308a440f41ab85920ef20adc10d01f504461f18b6507f6092c02d811082670bbc1a8404f809e014a088c0590355043e0f2850881db08dc28440bb8c060412048c6030215020e01b8b5a80fb036c10d407186da0d1a002cae70009010e0288033008500061e783f50b3a17942f381e10ada04cc0008ab6808f081c1bc4043906a01c418083110ecd008e01180f713e900ae23c8b488047008c0158a9100fa298c0158a910106010c02383e702fa183a041c04714c628b44b080bb1241011e0158a910046011c03ec307152901260a3859d164a23ba023ca9900562a444b080230f5a298c516892105de2a541828a97009202b44c58599153611e447c402b94c600ac03e804715320fa40be8b62808f01f401182ef12c208cc54a8313152e0e4c2d985f507a601ec2af8079153616644c5402b94c62584011807d01062a6414c8a2d152a125c1898311152e2e9c5278091153600ac026804702a2051c5408a43023204e410280f4808f10bc087856b03c22b9c002815b1486066408c8b57151e084c07a402b9536))))) (q (q (q (ReplayFast.packedGroup 6 0x13341df86e308a214e42bf4015949629dc0cc8a66801f06043678181001a043434b86c700ce003c00a806f058e00b449582cd0db500b635b8067005a006c1648ba9093e056414188dd02022412016c02d126a122c4844181830200341c4810d0d2e0e6c2e785d307de248c0c686a702b21e7434086b3035a1a4458486af06ca14f20c6c181021a1a5c1c4839b0b9e0fbc2ed88d10a260564141852908b606dc04c864f0169060636886e1001e0054086869700de0b1c0c08067059a249c495837f120d060608686970d95043608686dd021a1b8c55e85db0b52043400686bb030205642a1875d098d04360c6810d07060e7c2ed88d1058e003c00a81f308b60f6c2038197016a02640d5806d17c5065e0c6810d070607cc22d83db080e065c0c082c700be019c3cd86c308821b2a0f9c197031a06dc04c82bd0ca2110432e4197831a04341c1839f0baa1804163847f08f6101c22d802d036e2f8c04c82ba831b003435b81810dce1d741348686821b1b6c09a86e107120e7c2ea86010bb623440c082c7088211fc23d840708b606dc04c80b5167604320c5c25d157d06061df83b917c20e2a0adc3ef0365043636286db00ce005c04c8351035504160e6818b00750036006803a81f7063401d40f181862baa01dc03b042903960e689f480e70df4114403b81ca00ec1be839b0bb616a42e9858100e603c40c0822b0dfa060401d8a9d0ed90396159803b06fa0e6c2ed85a900e603c40c080e504fa08ac14f40e5830203c4115891e80e70a545768072817b0df40cb4073844617c403981050b9e0fbc2ee80e5051a042404c826d0076056405e81f301f5041655e803a80e700ec55e803b0ba20834039877f01ca09b41be85f10a260434263828d15f21e2c11d81050a3617fc3c0410580760df457c878b071e175430084b5020a133c0df850d13de101c29141058b9e0fbc082410d8ba616f407287890f1613440b98231030104161db876c81cb0394082803b098e1dec55e851700e61dfc2e783ef0eda2c24144857909a214a43c1878b08b60d24297838f083e0d3c25085c50421041601d837d01ca1dec1cc85cf07de096a072c5f109b200ec1be8ab10c1901ce0728223007601cc2c985cf07de09cc255879f0edd0396146803b02120264033801680e701cc01d8913030101ce17780e5020a14bc0c0807300ca2392082c03b1576174c2c0803b098a2df43c540e580760df41cc85cf07de10842f885dd0eed025e0e680fa807708d43c980970f0e1e7c31f85a9007603c413e821f0301025e01d822d01e100ee1118787046a1e4c3cf86390b0200ec10a80c3070603940c0403b846a1e4c2f88515039a056c04b87ab042a0e0c1a982230f0e1e7c2db863705c6106410684690f6a00ec25a8b8f032a146c3d28619071e107c566831a807708ec08681cd0f5617c40ad81ef00761e5c3ba810502561bfc29787b2846b08d41598786846b060411a85f084d3144c0c9422d845a1ed411180f1166a088c0788269035a1e4a116c26b045a0602135cb8105661e4a134c4df046e0a540e685f104ba2a0428a827d05aa14d414d83690b46169410685810a5613ca11ac3f70ee906fe25a8519037d08ce4c58101151d084e03382130b25089e1c38b390ba616f437b42158f5e085411382b30f0908a611082810bed089e1c48b0b0be108563c88389042a03c411182070f09085610a827b0ee508561c484b1166a0a7a0fec05b008d051649b81451489074e53582f914d905fe28981fd0a35058e10481e8801b088c006407f818e05fc03f412b846a0d7a071c23106c61722009c28b0b2d003613a812b001a038c086858f098e004c34388310f8a2b1422f847b0bfa0fbc1af826b101d004e071827502560034086858f098e004c3e581d303ee2052009c0e304ea04ac006810d0b1e131c55d85d50c02074c10a844b02c6004a10ac80b03ee1f020e9c28d0027042422a8012834b0bdc1e682f482ff031c062854081c7003413a812b01c6069426c810d0b1e2014464828b08be05fc43485170a5a18fc2618ac10ec905fe0868275051a05fc08441a581c6003413a812b021a163c54181a503a608540b183f711aa18ec300876108961d4a10ac10d04ea04ac083801301ae08940368232834f29045a8891a81cb034407240e3801a09d409581a7021a163c10a816301c5085626c838905160854009828d056e2c8c435417f82fe004a0d3c27509b204345f6827901c506960868275051a09ac00983f702b105fe04c81a481c72b84009c12b0025003600680e31082232c40183f70ec5038e0068275021a038c0bf880f108620e4142877d04621c820bfc275021a038c11480d103a605fc40288690df218e42c184030ec905fe11481d30efa1ff41fb875a81c704ac146828704d10036071810d001a1a3413587c91026028c0fb88370842069c392806502fd003613380e3001a1bac135820704e10036133812b021a09d41cd85d30b022a740068b8b0571038e07182270d1e09ac3e5863d1029089e086812b04ea0a9429881a7057e0ae2071c10d04ce09d4095839b044e174c13c80e2854b04ac5ba85a713d9089e0958227050f2d1c15c422782562dd44f682270019065e2208197073102fe0f780bf03d10a1614382890f8909de5188a87029e24da0e9c28b050e1f4a0d2c28b08be) (ReplayFast.packedGroup 6 0x1f3c00383350e5502c600381930a2e09f412e8389115e2af42e785d307de160456180e70e9d02be003819307ae1fc415280ae800f003443d800d03261a94350851310e60e144378abd0b9e17442e983ef083208342de800710f2182c268820b0bc212ec1678baf0dea2e1428d84e9022a091421e83f30646177a003c00d032621cc55e85db11a2174410684190b9e0fbc43783850a261a9435086a307b6212c1038817177a08dc26f87db01460d7c1448b0907a621dc29484d709aa116c231817f000e12d4136800f06860d1c1b684350932142a003c3a90b660d4c1ae83590a36031c062832507260e540758547000e027c058417f888612fc0bf43db801a064c1c281ad102e1e743ed435f801a12ac1af884b035a205a04ec1ad032602742b08073115d02760c9882d0f7e2aec2ed85a905060cd404e43d787ae064c11787990fe5064e0068193116221d411788b317061fba0c9c00d07b620a443a81930a2622ca1edc3db035a21721edc00d10ea09f4459800d0a2e21d412e81690e950ad604a82b487af0f5c1ed82830fdd0f6e1178b6a87af0f5c113c4bb044d0f5e2688bed05061fb21e9c8a916fe0e6c00683d7115a0f4c42d88710b9e0fbc0d68123104d0f5e4558387115a0e6c2e985bd0b02229c25d80e30e910f4e00688711576176c2d4818b0fd50dae1488256858727641b58990806f243c1cb4033806600dc0c7423d801a08f20abc00d0e0a1c4c12e87068143028439340af850615da050c721001a1c5c2c680af1576173c1f780a1098e003438b81b30e0502be3928abb02ae003438b866f0e3d0286390809d801a1c5c55d85db0b522f2438f837d0736176c46885a90ba6248c2e884190b9e0fbc30680f906ca02bc04e87190a7a1c6a04ec09908b60df430684d509ae133c322864703521bcc25a871d06ba0d640bf80a1013a118406280c7178902be38f837d0c1a135426b84cf0c8a2dec38c81a9096a0f5c1ae835902fe02bc063842b07a60ca416143d7801a1c7c1c48717096a0d741e6c0dd053d0e9606e83a301de0e921e2c00d16b107364b4898f015a24e20acc1cd02b10cde0e68336858f073416342bf839a0afa149c1cd052509660e682588537073414d43c3839a2c82034c1cd00d108ce0e682328077073401d416d839a05b2127c1cd049d0f060e68448831f07340c743bf839a2f021ddc1cd13990ee60e68b0c82cb07340b24187839a061a1dbc1cd12390ec60e68a5c81f7073407d4061839a01821d2c1cd132d095e0e6825684ab073412a43a3839a272a1cfc1cd12ad0e5e0e6890284a70734129438b839a29521bfc1cd15290d8e0e68a9686b707345404351823a07b2097c221025d0c2601485e88593073453081cd06120b220d7c00d035d0c26006830915310b260e68a92850b073452f414b8a3228da089c14b0225050e14282c88227050c1a8811311d50d460a983a2869f29cc53a847914ed0cde1d983c108a20b1a17cc51d17b20a7a16ac1cd13e1052e0a1815102950b2648c85ab11d5098613087e30512214a02dc00d0e0d016602d805915a62e7a163c1170236018215fca2b093e28b215dc49d093e142215cc0b70ab6175455d414d9462287c0a688f08297052c0aa88e6856f073453142b58126007a157c1550d050aa60838397042105660ac8186854f232c0d68842846b0cdc11a429b8536061a152c22b0e990a5e14b86408537125407d4295895a1332149c921127a146449c427584ea04a2065c0cd0196007a146c1bd0479007606580cd00390a1e1c384e70c0906260c489c4850b19cc0a98a2084ef0ddc0ad810684eb260405689588183070c060829283a307445e64023839a008a139c56f114100ee58b803a82db05b401d4215842a00ea0b2c165007509c6541803a84db2b4401d417d82fa00ea093c127007505ee0bd803a8307060c01d4095812a00ea0bac175007505ae0b5803a82e305c401d416f82de00ea0b0c1610075024e049803a84d7113401d418f831e00ea12dc44f0075061e0c3803a82bf057c01d41cb801a073444d88c90a26096c43281930396131a12dc51304fa09740b487608477165c1b2835a846b087c286422d86da0dd41b982ac800b078400240a98a26145c434400f801e02a203ec00f00f9088e00788208177003c05d4091801e024210fc00f09b9085600785f88423003c30141f3801e211a06dc00f01b506de007853a8357003c1e2401f801e007a0cbc231042d064613b818d831a05440a9891a831b23645144189940206444f14181801e180c083415b89be0a4a0acc49701f5043627e853280d32e7401d4061831200ea009c4d9002500b61c484b10a850076007811b00c1006e0068532801f003c00d800d003a00b435f86bd0d661abc25d86090d4e0434034883e821b003401686bf001e1af435984bb0d5e0f0c1d884cd077e114429c857f0d7500b60ac801d021a1b840168abd0bb616a411786fc821b00b400e83870736173c1f7806f850617ea034c45b08460072016c01d001e1b7c375837d005a1ba41cc815b0b9d00b600e800f0dbe0df4375801b0736173c2ed83ef11a200b40db883f01321b24034865a805b116c28982830a510076007800d0db61b9400e83c307621334367802d0a66006c1638aa3059a2aac1a486c6805b1b3c00786e5003a1b9c00683c30762)) (q (ReplayFast.packedGroup 6 0xfb4032817307d2137c06c820709421a141d44207890e0ba41bc4173848a02a455d85d30b022a741f640dd88de0b2c3d68261053a0742016c08b012a024c0168bde80df01bc10380a902e608bc3cc87d900df037405482b11576173c1f7822700de1f42158c0dd015205ce55d85db0b521f5c19a873481bb0fd4268838d01522fb41cd82790ba6176c2de88d105620fa406c810b013211bc2f0817301ba02d2158c38d0736174c2de85cd08dd0a9624d81ae84ef127c0d741cb8f5a0ef456b41bf80a608540e5413b957a1754300837d01ba0ac40ed81bf0a3204ec0a6427385c62bcc17442458af602a639883db045602a4032800d03b30be414f83610c65072e13182e90529035620380d5042907160d78900823f0ba41a240ff829a0ba4003405383960e2407f83990ba6160402984c7153a1da2029c1cb07120e642e985810b9e0fbc02982b310d6145c13e8ac301ce1da207fc0ff098e047c0e282b30fa90716289805304ba09f40b4870e823f03fc26381cb00a62aec2ed85a903160a0c19a8bed053e133c10e82190e6503fe0e5856100a5030606082b481a7001c1f0827680a7034c22882e703b2072c1398389038e12d416d84c709be08dc136843d035e01941428397026606a402940d388a20b9c0ec851501a6072c1398abb0ba2176c10688d10a3612d416d84c7046e10f40d78065016e02d4045809907ae13b422b850881a7114428c84c305ce076428a81cb04e60a9455d835303a2076c30485cf0ba20c9419480c3029a14fc1f7824909e209142a682eb012e047c1bc80d901fe25744b184c901a60712175c4c3039609cc55d85cf0a7e0a94304814d09d2024c04a8223023f0b8c17484ad023e0d7a173c273035a131c0e582db95c210f216cc2e906810b5e08b8350855f0bbc16c42a985de0b6a003c31d000d0a5618a800684ef0c5c00342638692001a12ac305000d08b61838006843f0c04003421b85f6001a10ac41f000d082616b800683eb0bfc00341c18626001a0dbc303000d06a6188800683130c2c003416385da001a0a9c2eb000d05361c780068287050c49a4145829a05140a982e682b7276c24c824a80b3016409e4143954a0bcc550413b85e6181208ac3190a41043e0a182af0ce6242a081c13b0402058a06dc695000d01f618d800680af0e941c5403b80b6119c2534035831e0f942824011812e00ec01a8b67012e00ec01a8069002202ea01dc03b055601a404b81dd019a063c0c38473010e007415482b300ae08f44ed82030a06088a01dc9c911ba087404b80cd021e0aac034803b00fa26a40a48103010e09444e381f501422e6c06d81888207025c0c381d504b101f604b80550272007410482588077025c10e82ab0076015408c801d020a040c1da403b812e0aac01d81d5138e079410e88dd019a01a44d4815b03ea0524050807d0aae04544ed407d810e01f413b818882b70e8c4d4814902ad040e04b81b703aa05d412c81e5019a043c0348b6f0206056c26d81a9042a001c20d821a8207025c0db81d503ca043c1558069043e0e444e48297038208b410a84e302060de210fc097019a2dbc0db81d503ca01a410f84b3042a107424989da843f0dbc1b98baa836f025c066810f055601a40c38087003a015402b847304a207a41f281b7052a01f414b89c8836f061c155847304a207a41f28505086601a40db821f0836101424089da8313006c4ed410f8a4e04140c3810f08a6025c0ea825504c60aac1da88d707ae0622087c9c90776025c29381870f5a043c1318296821f061c0f2810f0b8613f414c4527812e03341558069010e0602087c105030e124c247810e8a4711dc0d7452185e6001a282c18f172e061a011c3d700450ba61748006888f148400343d187a214642f9844684c30f6c158846e8407080c27b823c801b0034130410d801a043214bc00d052d0a36006828c89fb00342e340c1801a0302139c00d04e509de006827682b700340ad42a3801a0a8a22ec00d08b906c600681b089e700345b644e9801a1ae2273c00d0e81138600686b489bb003441244d9801a1cea269c00d10f913360068884898b003440c44c3801a220a25fc00d0d5912f600686a88973003444044b7801a1aaa258c00d111d12be0068888895b003444644ab801a1f7a253c00d0e791286006884e890b003440d447d801a222a237c00d10a111b6006881c88d300344494461801a225a22ac00d1121114600688a2889f003444f444d801a2262224c00d1149110e0068886887b00343a14421801a1cfa201c00d0e891006006874687eb003442b43ed801a1ca21f4c00d10110f8e006884c87b7003442943d7801a14d21e9c00d0a6d0efe00687e8875300343e64395801a1f721c9c00d0fc10e1600687e286bf00343f24323801a1ef2167c00d10450ab6006889c854b003444a4207801a21620ecc00d10a906f6006881e83270efc55540db89be06f411b80db0559045600685350a66121408a83710869045600684810916041429983e30d1503ae18c8006816324cc00340af801a1f9a04ec105030e0fa4228402d81320242003c0af000e06b40584007800e00b40c9838904521efa016c0b1015e001c0d68193013a00b42638abb0b9e0fbc0d9882c8163001c0c980b103b202c4003819310be12bc3e740b1832602c455d85db0b52) (q (ReplayFast.packedGroup 6 0x1eb4000802b031e0564246849f17ba04640088251003207bc14684e5082e179c2b6812114660afc0a58088802311dc0f680110202269c4a88a13009226da015c7ad008208b410d8047007a00c400483eb04120004131808b01320b2c05985590ab616ec2ea839d0eae0cb43a9400187660eac0008093042202ec04880ef005607b202ec06104a20592015c2e100ba0302000c3ab08ee063c246849f01060734000813d02060672000c02b12aa25ac49f81a1000100ae02488f9148d0026020826308ee00f40238255045a1eb45c68ad7031e00240058021091a127c055807d010617a42ba859f0b3a00ac1e7841307e62aca015c3c9082600ac1f8813d148d00c601e87ad00622e340d7818e811328c451982fd1469020e4bc88f1015a254a018c3330082095401e83d7035e00c2040c7ff04fe20f201ecb71008200f413183e70f5a06bc282404d88620d1a01ec041045a0d3424b849316de0024005803d015613b2023c04104aa08b43d680810082095410d822d036e1eb402687ad008208b412a810f043606dc023408191e609dc0a2404d835e127c0c88047808e2e7a020c13300821eb402682af04b6063a020c133093e127424b87ad055e0fac16582a9055e15440048041075604f40f78145043a019c10982930ec901f64b3898d015a24da036c26300a500de01b890c80d3127c029403f89f20f7a00ec91b1202071424f89168023004405c80d70039006600880b901ae007404040118032033401f801101720224108811700d20a6c0d7403f802202e406b808303e60224065401181020044054803f01e602e406b837706ea0dc407e80ab04ae008c036849f02b2075404b824e80db002c03682d501a60aa404b829b01f6124403e409783aa07940ee80dd012d02a60d78010807f03cc00cc0ef03e6047405440118172035c00880ef03e60064084401181e602e406b8187007e03fc1a6810501fa0042082c107030d03fe0798187020a00fc05c80d7002203f40ea80ff0926041e036827481ff025c15b40f38172035c321808181e6042203ec08100f9026e0af8222812f025c04d40dd8936143400d40c9842a098c07f4097812e119205cc0f3020d020e08e811b0772008c1278083012f090c1208a4c8107047408d83b900461194127408182ee050a031c08105890146099834d029a0ba4111404382a6001a013c027137226a40bc894480630d3c2518052804b0dc41ba8294800b27440d789d1022a283401280dd008611dc24a80c9091628245818a050086268c0128a030062020c4e189b10f4600142b585e8804b0094041804300a201841528a0c80a30094028849113a1014601282dd11c6020c02189a3138627440c1894d015a25cc09f89b10c2628241fc816c804b27440218083004a03ec1f38b15012d00960128183140e014c502847914120ccc5c6404d807a0aa2012c0830086009414d8a0c804b020c0218477140a270c01e8183140e10b401280b900c60134028897313621e8c0e740b988ee010c0c18a07004a28144d18189017204ec3d181510272159c10289e88277010c4d18a0d0916282401585e70ada2eea05cc043134628141e7808313860134028897313621e8c2be40258106270c216804313460b54471802501722e3c505411589362832021c9d102f6020c16a809703aa010c12c802281bb281447181151405020e0418a0d019f11dc1eb408393a205ac04189d102e22834064ca0700a625344d1802905aa122c504842b0172282c21283550a22025a05cc3d50a32078c1ec408382de2742021c9c3048e2782013c04311ba121c01381c113a1010e02189a90292272401389d113b6140424c83d2809f013c0314043804e010c4e88bb90221010e01383fb1336010c4e4814f16a62372021c02707f62d945a9813d13a207f40ad830e804f020c4e9804303d626a40a3899b03be276409d80cf030a25140ee81c91322271c1e180b9004e06ec2c585490192171416140cf828e266c09d89b903be27641e583a313aa10b428c81c9138e0f0c25483d104ca102426040438106033c06e8201015204ec12580511696010c07480108087063c02180c68277059c00840dd819e0e8c0418b5107fe2d5c12582ab13ae06140b381df13aa0b941e189d908560f42067c08303fe07245a8824a8107033c4e989c902aa020c46e40cf93a6066c4e440838106189a063c1d3018b129402940a98782026e129802280df085402940238152026c032806f0e5e05cc0508237018a036426f80670e6e014c0a683d70046143c09d8a8503ea0de2062c0a9071201bc0b9809b00ca0284033814d01ba08541cd85db0e5e10d42d484b50e0a076c14183cc8137033c39680cf0e6e144c054838901ba0e6c2e985810b9e0fbc04d80e10e0a0a0c561409b819e02a406e87370e5e031406383890736176c46885cf07de19343258705050602d404f8bed01f205fc04d84d509ae118c2a340cf8152037403ac38904562aec2bb85d30bb609e42c088d101ce1b64067807481bb11bc037822701520f8c1c483990ba60fb4037817307d208dc06e82450bb62344491806509be03641d48685094209cc1bc814d0266182416684b50576241a122c0a907120e642e8841907da01940b983e900de09140018129046e09bc237424580de089e243814d01520e241cc85db11a2) (ReplayFast.packedGroup 6 0x1b404c8023004a00cc01c83c500de01b404c83890736173c1f7853f008617b400082e306ce1bc406d40438712008c255879d1612034c24240398712008c1cd85cf0a7e0d9408285ed094d00ce1c480230736173c1f7853f16321494016c105094d00861c480230736173c1f78021096e110c01282d90162029c22d84230a4a1334267813c8043001c0118005005a0b6417480b1023a040406582d700662aac1bf803904be040c2cd800f15ba008409383d9145d00e61bf80dd069500ce16b82e90196029c00d8047019204f4090803309ee1eb402e402d8712008c1cd85db11a2173c1f7802d095629c400d814d00de129c0328105023e02d40d18524805b028c186845b005a006c538402d8712008c1cd85d10b760efc19085d30b0208340a6806f018e031421c80a9008a146c195832f046a02b410e80df06ae0e4a003c023000e012404880890162009455483c50112024402480231552010c1c4802d09561e7401c8485007a02ac54f855d0332294a016c0890122233c1bf83890736176c4688023014623b402d817100ca2b8452980b50646093409c40078712008c1cd85cf000e01b4012802d00af0f142e58454805b01b404d80690712008c1cd85db11a200b4255879d090a00e40558099016a019425340398712008c1cd85cf07de2c2431e84cf00ae12c2016c0690712008c1cd85db11a2028c02d806515c202d414983230132087c0d480d906f2042c2678b86804b008c26980a30729001e003802505b202641c480230736176c4688193016a019420040258046064c22183c5061a1152003c3890736176c468801b00fa025c0a680b101f209e400c82d7005a001c02f80b50132042c41a80390049001e07580070f5a0dd40b180fb0c86042a07cc01b029a025c1c4839b0b9e0fbc07c811f87120dec082c4cf06d2143410e8a3a81f3008c01d80f90801020e011808281df008c1c284b9047611f2073c023015e028c25840e58046139c11882ac817f09cc1a340838806139c31e805a810301b408f407384d20282011c0bf07120e6c2ed85a9004601cc3aa83350ff101ce05f802300ea1d7c05f8075004602043b580bf00ea008c03984df01b20e241cd85d31246034c13e8b2306ca0b7c389814d01461d6410380c880e702fc0398082817f008c3b2802300e602044028283045601940ec8517020901ce01180bf00e6231c1c18805050222f40688221002623043db813b0a3901ce01180d107120e6c2e9858101ce01cc3af40bf8046020446582670736176c2d48543100d015e0a68506804709a401180a100ca08ac03a83af0a260762011c02304ba0442011c0810046015c55d85db0b520a841d0871080af1d8c4018513050605a2011c12d00ae2aec2ed85a905420e0c11b8abb0bb616a42e9892309be008c0e3818b04fa12d43848bed06ca0b7c0a6806f0a19015e11b84df00ae08ac05f835b0716121c04b814d0046143400683a680af08dc26f8bbd0cae015c38680e500d201f40fd87570046109c25a826d001e0d0a072c70d0ea608dc26f80e5004614540068427046608ec57184b501321d5c22d81070685015e15b8237029204cc04a870d0746015c0fd80ef072e1d5c0e58487024104ce1648753031e1eb40994149810a0a12096c23709be008c0968abb0bb601d42d48abf0e1504b611b84df0046145413e81690eb502064158080810701d40504081810618842a7861707de020455d85fb02220eba040c0830c4616a4117829f010618842a7811101022af41d740838222139411e814b029208bc088812d14b6020c02f81a7150a01d400080910a960ff2041c0bf1236019c5428a5b0002026c04880830a962a1c544833b1515052e272801a825b0284096870b0b9a1c4a0a4c22f09ca044400d80f7047a27b20a1c3b7010a1464494413f80de03aa09ec2e9029a03240908039044504ee02f80c882730264055413387620ca41cf40c58ba216ec2e7853f067217b422d82e3018a0a5421c82cb065504860a681be817f08ac032801c80bb0b1c0f480bf00ba003c597411d8202006206ac4771635014e06a805280a311dc028411b88ee04ca064c0c900a5046623b834c80470864011403588ee00d208bc23f1729045623b8504813b11dc04e4113847e055a088c2b30045043e1b58022801b08fc006410988ee0cda083c2bb00a5041615380228207070c01140ff88ee0442079c23f051d037611f8bdc81af11dc22c40d3835a008a065c46b00a5030623b83b4817311dc5af40ab863e008a052c477014902a613580528137127402940978936014a048c49700a5022624a8052810b124c0294083891a014a03ec48b00a5018624480528093120c02940478902014a022c25b00a5010e24880528083123c029403f84ae008a01ec291004500c609380448057139c0e88420802308dc0f781e7007e044a004c3fb0085000601e80470082095410d822d036e1eb4018847704c600241d583ad07660f1c1f58209000200440158165091a127c024402b83da07a423b8475005601265188363142e2ab449b8723155d00ae00c849f0406026c0304011805611dc0908571026e00441b18a17155a24dc1328723047e2abc2468164805728c4008c49f00c2063c02e808501ee0602000c0410062002410483eb078e0eb41d58477007a011c12a821b045a)))) (q (q (ReplayFast.packedGroup 6 0x29402a803f028102960b880e916a213b2051c021014500de3d48036814700dc3d480428143015c52d409f80ae242204ec09100020ba406d409b85d20242001c0d5000501460288002812f046c00140918232000a01ac0350005022608a8002810b02740014083825e000a040c109000501fe143800280fb18140014077817a000a038c12b000501be107800280db13ac001406b9596000a034c44b00050186205800280bb0b04001405981fe000a02bc5230005014e22e8002809308e400140478ce2000a022cb610005010e0d980028083035c001403f8182000a01dc0b9000500e62778002806f17bc00140338a3e000a018c1b9000500b6377800280570294001402588e2000a011c4090005008622f8002803f10fc001401d8882000a00bc43b0005004e23d80028023033c001400d88fe000a004c00303ee04e400b4007917a01d43aa4005836a000e00283890046001c1cd85d1041a000c25a800d00120044050812509b2034c015842105960b3408981210146129a008c0050046002400683890f3a016a004c00d000a0e24011839b0ba6160454e800908da00141c48023000e0e6c2e98581153a00242628003096a01942ed88d103a218241658121090a1a14191400980ca0024011800507120e6c1ca84bf097a176c46885d30b02173c1f780b7016a026403c809f01562c241b480e100fe04d2004c00500ca0e241cd85db11a22bd4002801100120364032838900460e6c2ed88d10ba6248c2e8820d0b9e0fbc00184b50156042c28a82790a360ca41c9837b10221a141b2845b095e0bd4040400980ca0022008c005000e01941c4839b0bb623442e8820d000612d40e880d30a2a146c19480b6801b00141c480230736176c46885d31246173c1f784430802019457084dd077e1a1405a8455013202ac144881108b602fc2264007800a000c25a8023001a2af42e985bd0b02001c0028003096a003455e85d10022004c28a81d1041a146c19485db11a2175c0414013800a003455e85d30b7a16040108111000612d401180a101c60b3a008c005001a2af42e985810b7a000c25a8023099a038c26c400d800a000c25a80231576174c2de84610aca11b4088863d0725002615c8004800f11240718400800b0014243800705d201b40118009055a0e3400184b5089e039419f845b160d002600380050006132c0048b01024100262438004800f008c23e84b9000e008c2278513022200340774007870a004c0de4005804611a4002844f0a2612e400184b50996139c03280530022002456b892b000e0b3406480db01de07e413c800d007d002603289370006132c066827101ee049c018818d028a000415784f5046e13fc00480768023008c00284e700ca000c08684fb003a08940de801f019a049c00880d901ea016200fc023000a139c0328003021a007411281bd177a12e425a846900a6132426584e115ae009406d813f02a6058c03080850356007c0b08436804b0194166802d124d001e01184b9000a139c032892b12760b34064847d08ce0e12002c02308d20394011844f000a036415684b909a20e3400184b50dea1df410b83810c3e09e4194855b0216026420884e6800b008c15681bd03621df414583848007001406c80030046139c23484b9089e00942438007055a039400d84bb032e13443be838104f20ca4085861512d90096001802309ce0194234844f004a0ab400d87ba804b0014001802309ce019423484b9046e001c166802505320004016c069120d0096011800308d212e416684e700ca113c1498045055e24aa002c003004606f4273844f07ee0e12001c025000a000c1c4839b0ba600b410e81ef018600ca016c067004600b2012c0050006019c0118025005b2b6410980d1005a1312012c38900460e6c2e9800500061eb401980c3004a019c09485d10832087414b82a3020e00dc035840108420b342078143032900de01182a300ce1114236403380ce16041c480230b2a038406f80d1054600b6166846c804b121c0024003800a121c012800500ce000c14c812903da08740784025805a0014012806700d200040428445004600dc226402d800a00940338023090e24d4000892b059a00b42268041052500b60338487126e24f401180ed09e6103423040258046110c25f84bd000a019c1c4839b0bb623442e989230b9e0fbc1ca802501b200b42668b7b0132042c0558279161220441b284d509ae116c23182f7034a101c0388104805b082c308860a80430e24011839b0ba6160454e85bd0802100c2e68420800f05340378434800b001c016802105b200cc00d80050202008c2898517077e2a7c145811109b900ce06485bf024100860108006805b001c03680218046144c1df80a308a9001e003802100da00cc016801b00460e241cd85cf07de039c2688525078a00e4255879d0c7a02ac24240398046028c1c984bb14f100b6011806d004a0e241cd85cf029a01bc02b838900460e6c2e783ef007212ac3ce8485015600b458440398046028c21a832315c2016a019c06d007600e4267837300de01b42b1838900660dec13c801903de1eb45b380da8077008c1c4839b0b9e0fbc07384d10a4a0f1401d84ab0f3a18f408884848077039c1c480230736026401285cf0a7e17b41b38af1007500e60a6806f0a1a00ce10e806f029a) (ReplayFast.packedGroup 5 0x1c00e839d0baa1804009845b001a101c2ed88d1001e007c048802900be02d404c834680470044538401f812e026a00cc097088e024200bc09700ce121c04f4009800e015c008801914e200242278385003e01c402e833d015500260038023002e00441c483990ba2175410686010012007428980690a3601f402d84b5080e2b840768322801310041df8ae100ca002426e4023800e1394268800f0802113c118806a803f001c0de83850bba008401b40198122014c0128aa8802f001c0078448800f005c2218007002f007c00b801904d220c200cc017003e0e742e783ef0032010c3e0401f8222007c3fb801704ba012200fc01704ba01d4214827b0e1100662b080178022136425c8023026a2af42ed88d10ba6160400f8017153a0af40328439098a02dc030823709be01e400c40238972133459c85d30b7a174410685cf07de0e1c09a84bb0059007e26c84b9157a176c468821d00de0af403282a3099a02dc26f80790032121c04b893480332af42ea86010ba210641be814d0a16143c25a840706b2003400f807a802f12e400c84cd026a2af42e98581002e08dc2628a9d09b1005e25c8135157a174420c85cf06fa0d4c1ad8a89150a007c00b85190122025c1ac835d151a0cc40178bef05a228a42d885af03ae04dc26c8a7b04be092403182bc803312e409a8b390ba616f425d806d09b1003e011800f00360282007c0330032003c0518802806708bc00cc00f055a006c01180390066006201cc01d151200ce11884e680330ab400d8469007612ec546400f801e006459c85d1041a173c1f783870ba616f40164019801e00e4011801b003a12ec1c984b51672176c2d4807f14b60a7c544817d04f200640f7400f8072008c55d85cf0ba20fbc106800f006602ba007c01d015e19dc28980450246146c3fd87c9096a2ef4055826d001d00e655d85d50c0201a2011c0390146008a01cc01d043a00e4156821708d100e600e8abb0baa1804009803900420e4a01cc0390a2601da01cc4bb004202ba011c02304ba00cc31885a9043a1e3a011c01d043a00f4025823710061c34268838d004600e2025c03d04d21f1201ec075022201ca01ac05714e100a604b809c801705c4538800114d205d451283cf14ee0fcc074895b00520adc0058055147a051c184856b0ae215cc2ba81e1026e16cc2cf804b130a16b401a8a7904ca025c16984bb0829002e0b88a7101d200f4005808709da02441a3836d06e6013c174403d82e229dc08b81f107e605d451280e912b600a401a8a7907b215ac0f080a5147a051c098819f007a299a052c17101d200fc0528b5309d902962d6811080ab)) (q (ReplayFast.packedGroup 3 0x140598bdf11a2201430380308007003c12a81c1080e022c02b80130006006421c80151432003200cc00700220bc200ac005011601041ee8433011200444888a7700b2009c0808abb002a2012009c00700ae004c007825505d225fc19480191305004e003808b001e09540e082e9013202b400982a5064e0066026804080270044276400f802200d2002c011000e0024002845b001e00d4048801f00260d1c02b89db01fa040400c8a6709be0eba002c007003a015c53a8a77007e10c400240138012001c00e8011073a17540238601001a004c0128a71154e05c40c1817d14a62594517842f011a023c0ae85e2804b) (q (ReplayFast.packedGroup 2 0x14010880515760e2411485db0f9616a400a829f043a08bc0098806802b002400280f3021d004e0a68634801b015c006801b01ee276a006c09300ae020404a808b0006003c014805f00a2137c00280090572201404188428007015c001800d0022256a006c093012a02042038003001a026407b80ba801b) (ReplayFast.packedGroup 1 0x1700ae0004048802280030044003800f00020034001805705e229cc01f8009010a00142188a76801300ac00540058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19016 : (runProg 6 (evenMask 217) (s19016,get4 s19016 0) p19016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h63 h64 h78 h79 h84 h87 h90 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u26 := (R u90 Z1307 90)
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
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5577 u87 87) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1391,(R (R Z7376 u16 16) u64 64),Z1391,Z1391⟩,(R u113 Z2616 113),Z3829⟩,⟨⟨(R u1 Z207 1),(R (R Z5763 u102 102) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u63 Z1579 63),(R Z7740 u64 64),(R u63 Z1579 63),(R u63 Z1579 63)⟩,Z2868,Z4476⟩,⟨⟨(R u79 Z758 79),(R Z6819 u24 24),(R u79 Z758 79),(R u79 Z758 79)⟩,Z1870,Z3096,(R (R (R Z5325 u22 22) u84 84) u126 126)⟩,⟨⟨Z1136,(R (R Z7112 u24 24) u40 40),Z1136,Z1136⟩,(R u43 Z2245 43),Z3519,(R (R Z5446 u22 22) u102 102)⟩⟩,⟨⟨⟨Z35,Z5668,Z35,Z35⟩,⟨(R u12 Z1419 12),(R Z7424 u24 24),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R Z2676 u84 84),Z3863⟩,⟨⟨(R u8 Z307 8),Z5783,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z7822 u40 40) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,Z2887,Z4553⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z6855 u64 64),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u45 Z1892 45),(R (R Z3184 u46 46) u64 64),(R (R Z5358 u84 84) u112 112)⟩,⟨⟨Z1167,(R Z7299 u16 16),Z1167,Z1167⟩,(R u49 Z2490 49),Z3614,(R Z5470 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5699 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1467,(R Z7530 u64 64),Z1467,Z1467⟩,Z2748,(R Z3954 u112 112)⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z5845 u112 112) u126 126),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,Z1678,(R Z2968 u26 26),(R Z4589 u102 102)⟩,⟨⟨(R Z988 u87 87),(R Z6917 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R Z2044 u101 101) u111 111),Z3321,(R (R Z5377 u84 84) u112 112)⟩,⟨⟨(R u90 Z1284 90),(R Z7324 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u113 Z2517 113),Z3684,(R (R Z5524 u87 87) u102 102)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z5726 u102 102) u106 106),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z7656 u24 24),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u63 Z2801 63),(R (R Z4349 u22 22) u112 112)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z6771 u16 16),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R (R Z1782 u102 102) u106 106),(R u107 Z3041 107),(R (R Z4688 u106 106) u126 126)⟩,⟨⟨Z1078,(R Z7008 u64 64),Z1078,Z1078⟩,(R u43 Z2213 43),Z3418,(R (R Z5408 u84 84) u112 112)⟩,⟨⟨(R u90 Z1350 90),(R (R Z7347 u16 16) u40 40),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u113 Z2551 113),Z3773,(R (R Z5545 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1397,(R (R Z7385 u16 16) u40 40),Z1397,Z1397⟩,Z2646,Z3833⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z5768 u106 106),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u63 Z1587 63),(R Z7765 u64 64),(R u63 Z1587 63),(R u63 Z1587 63)⟩,Z2874,Z4498⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R Z6823 u24 24) u40 40),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,Z1877,Z3100,(R (R (R Z5332 u84 84) u87 87) u102 102)⟩,⟨⟨Z1143,Z7134,Z1143,Z1143⟩,(R u43 (R u12 Z2249 12) 43),Z3557,(R Z5450 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5675 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u12 Z1423 12),(R Z7452 u64 64),(R u12 Z1423 12),(R u12 Z1423 12)⟩,Z2681,Z3873⟩,⟨⟨(R u79 Z344 79),(R Z5797 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1658,(R (R Z7841 u40 40) u64 64),Z1658,Z1658⟩,(R u49 Z2902 49),(R Z4557 u102 102)⟩,⟨⟨(R Z932 u84 84),Z6865,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1962,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z5363 u84 84)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z7308 u16 16) u24 24),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,(R u49 Z2505 49),Z3619,(R (R (R Z5482 u22 22) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5705 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1472,(R Z7570 u24 24),Z1472,Z1472⟩,(R Z2757 u22 22),(R Z4268 u84 84)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5864 u112 112) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u113 (R u65 Z1720 65) 113),(R u90 Z2976 90),Z4612⟩,⟨⟨Z997,(R Z6923 u16 16),Z997,Z997⟩,Z2081,Z3326,(R Z5383 u84 84)⟩,⟨⟨(R u90 Z1335 90),(R (R Z7333 u16 16) u24 24),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u49 Z2523 49),Z3733,(R Z5529 u87 87)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5745 u112 112) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1546 90),(R (R Z7672 u24 24) u64 64),(R u90 Z1546 90),(R u90 Z1546 90)⟩,Z2810,(R Z4384 u87 87)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z6781 u24 24),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u107 Z1815 107),(R Z3073 u64 64),Z4712⟩,⟨⟨(R Z1094 u87 87),(R Z7033 u64 64),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u43 Z2224 43),Z3447,(R (R Z5413 u84 84) u126 126)⟩,⟨⟨(R u90 Z1355 90),(R (R Z7356 u16 16) u40 40),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u113 Z2555 113),Z3797,(R (R Z5549 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5659,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1401,(R Z7392 u16 16),Z1401,Z1401⟩,Z2650,Z3845⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5772 u126 126),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u79 Z1610 79),(R Z7781 u64 64),(R u79 Z1610 79),(R u79 Z1610 79)⟩,Z2879,Z4516⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6828 u24 24) u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1881,Z3104,(R (R Z5337 u84 84) u87 87)⟩,⟨⟨Z1159,(R (R Z7176 u16 16) u24 24),Z1159,Z1159⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3575,(R (R Z5458 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5682 u102 102) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u12 Z1433 12),(R Z7482 u64 64),(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u113 Z2708 113),Z3879⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5808 u112 112),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1665,(R Z7848 u64 64),Z1665,Z1665⟩,(R u113 Z2934 113),Z4564⟩,⟨⟨Z958,(R Z6871 u40 40),Z958,Z958⟩,Z1996,(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R Z5368 u84 84) u112 112)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R (R Z7314 u16 16) u40 40),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u113 Z2509 113),Z3637,(R (R (R Z5497 u22 22) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5711 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1503,(R Z7611 u64 64),Z1503,Z1503⟩,(R (R Z2781 u102 102) u126 126),(R (R Z4284 u84 84) u102 102)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z6725 u40 40),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,Z1754,(R u63 (R u43 Z3005 43) 63),(R (R Z4644 u102 102) u126 126)⟩,⟨⟨Z1004,(R (R Z6931 u16 16) u64 64),Z1004,Z1004⟩,(R (R (R Z2101 u72 72) u102 102) u112 112),Z3372,(R (R (R Z5391 u84 84) u102 102) u106 106)⟩,⟨⟨(R u90 Z1339 90),(R (R (R Z7337 u16 16) u24 24) u40 40),(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u49 Z2527 49),Z3759,(R (R Z5536 u87 87) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5754,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1556 90),(R (R (R Z7677 u24 24) u40 40) u64 64),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R (R Z2837 u87 87) u127 127),(R (R Z4400 u87 87) u106 106)⟩,⟨⟨(R u78 Z709 78),(R Z6792 u64 64),(R u78 Z709 78),(R u78 Z709 78)⟩,Z1847,(R Z3078 u64 64),(R (R Z5316 u22 22) u84 84)⟩,⟨⟨Z1125,(R Z7060 u16 16),Z1125,Z1125⟩,(R u107 Z2230 107),Z3493,(R (R (R Z5423 u22 22) u87 87) u102 102)⟩,⟨⟨Z1360,(R (R Z7364 u16 16) u40 40),Z1360,Z1360⟩,Z2575,Z3813,(R Z5556 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5664 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1409,(R Z7399 u24 24),Z1409,Z1409⟩,Z2654,Z3859⟩,⟨⟨Z300,(R (R Z5777 u106 106) u126 126),Z300,Z300⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z7793 u64 64),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,Z2883,(R Z4532 u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6843,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1886,Z3176,(R Z5354 u84 84)⟩,⟨⟨Z1163,(R Z7293 u16 16),Z1163,Z1163⟩,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z3598,(R (R Z5465 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5693 u106 106) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1446,(R Z7504 u24 24),Z1446,Z1446⟩,Z2734,Z3883⟩,⟨⟨(R u1 Z414 1),(R (R Z5825 u102 102) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1672,Z2952,Z4574⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z6880 u64 64),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R (R Z2021 u40 40) u47 47),(R (R Z3316 u112 112) u126 126),(R Z5373 u84 84)⟩,⟨⟨(R Z1278 u26 26),(R (R Z7320 u16 16) u24 24),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2513 113),Z3654,(R Z5503 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5715 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z7648 u24 24),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,(R (R Z2786 u102 102) u126 126),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z6758 u40 40),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,(R (R Z1778 u102 102) u106 106),(R u63 (R u43 Z3018 43) 63),(R Z4668 u126 126)⟩,⟨⟨(R Z1064 u22 22),(R (R Z6976 u24 24) u40 40),(R Z1064 u22 22),(R Z1064 u22 22)⟩,(R Z2176 u46 46),Z3393,(R (R Z5401 u84 84) u126 126)⟩,⟨⟨(R u90 Z1343 90),(R (R Z7341 u16 16) u24 24),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u49 Z2531 49),Z3763,(R (R Z5540 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1572,(R (R Z7687 u24 24) u64 64),Z1572,Z1572⟩,Z2841,(R Z4412 u87 87)⟩,⟨⟨(R u78 Z714 78),Z6801,(R u78 Z714 78),(R u78 Z714 78)⟩,(R Z1863 u40 40),Z3089,(R (R (R Z5321 u22 22) u84 84) u106 106)⟩,⟨⟨Z1132,(R Z7081 u64 64),Z1132,Z1132⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3500,(R (R (R Z5429 u22 22) u87 87) u126 126)⟩,⟨⟨Z1371,(R Z7372 u16 16),Z1371,Z1371⟩,(R u113 Z2602 113),Z3818,(R (R (R Z5564 u87 87) u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5578 u87 87) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1393,(R (R Z7377 u16 16) u40 40),Z1393,Z1393⟩,(R u113 Z2617 113),Z3830⟩,⟨⟨(R u65 Z221 65),(R Z5764 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 Z1581 63),(R Z7753 u64 64),(R u63 Z1581 63),(R u63 Z1581 63)⟩,Z2870,(R Z4484 u102 102)⟩,⟨⟨(R u79 Z767 79),(R Z6820 u24 24),(R u79 Z767 79),(R u79 Z767 79)⟩,Z1874,Z3097,(R (R Z5328 u84 84) u87 87)⟩,⟨⟨Z1137,(R Z7114 u24 24),Z1137,Z1137⟩,(R u43 (R u12 Z2246 12) 43),Z3521,(R Z5447 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5669,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1420,(R Z7429 u24 24),Z1420,Z1420⟩,(R Z2677 u84 84),Z3864⟩,⟨⟨(R u8 Z310 8),(R Z5784 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1653,(R Z7832 u64 64),Z1653,Z1653⟩,Z2888,Z4554⟩,⟨⟨(R Z906 u22 22),(R Z6857 u40 40),(R Z906 u22 22),(R Z906 u22 22)⟩,Z1913,(R u63 Z3229 63),(R Z5359 u84 84)⟩,⟨⟨Z1168,(R (R Z7301 u16 16) u40 40),Z1168,Z1168⟩,(R u49 Z2491 49),Z3615,(R (R Z5471 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5700 u112 112) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1468,(R Z7538 u64 64),Z1468,Z1468⟩,Z2751,(R (R Z4260 u84 84) u87 87)⟩,⟨⟨Z459,(R (R Z5853 u106 106) u112 112),Z459,Z459⟩,(R u49 (R u1 Z1688 1) 49),(R Z2970 u26 26),(R Z4592 u102 102)⟩,⟨⟨Z991,(R Z6918 u16 16),Z991,Z991⟩,(R (R Z2046 u101 101) u111 111),Z3322,(R Z5378 u84 84)⟩,⟨⟨(R u90 Z1286 90),(R (R Z7326 u16 16) u40 40),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u113 Z2518 113),Z3708,(R (R Z5526 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z5733 u112 112),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z7659 u24 24) u64 64),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,(R u63 Z2802 63),(R (R Z4351 u22 22) u112 112)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z6773 u16 16) u40 40),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1784,(R u107 Z3045 107),(R Z4696 u112 112)⟩,⟨⟨(R Z1089 u87 87),Z7014,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u43 Z2214 43),Z3432,(R (R Z5409 u84 84) u112 112)⟩,⟨⟨(R u90 Z1351 90),(R (R Z7352 u16 16) u64 64),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u113 Z2552 113),Z3774,(R (R Z5546 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5655 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1398,(R (R Z7386 u16 16) u40 40),Z1398,Z1398⟩,Z2647,Z3835⟩,⟨⟨Z247,(R Z5769 u112 112),Z247,Z247⟩,⟨(R u63 Z1590 63),(R Z7767 u64 64),(R u63 Z1590 63),(R u63 Z1590 63)⟩,Z2875,Z4500⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z6824 u24 24),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1878,Z3101,(R (R (R Z5334 u84 84) u87 87) u106 106)⟩,⟨⟨Z1145,(R Z7144 u64 64),Z1145,Z1145⟩,(R u43 (R u12 Z2251 12) 43),Z3560,(R Z5451 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5676,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u12 Z1430 12),(R Z7455 u40 40),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u49 Z2682 49),Z3874⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5799,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1659,(R (R Z7842 u40 40) u64 64),Z1659,Z1659⟩,Z2916,(R Z4558 u102 102)⟩,⟨⟨Z941,(R Z6868 u64 64),Z941,Z941⟩,(R (R Z1964 u40 40) u46 46),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z5364 u84 84)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z7309 u16 16),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,(R u113 Z2506 113),Z3620,(R (R (R Z5483 u22 22) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1473,(R (R Z7577 u24 24) u64 64),Z1473,Z1473⟩,(R Z2759 u22 22),(R Z4269 u84 84)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5866 u112 112) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1731,(R u90 Z2987 90),(R Z4616 u126 126)⟩,⟨⟨Z998,(R Z6924 u16 16),Z998,Z998⟩,(R (R (R Z2097 u72 72) u102 102) u112 112),Z3327,(R (R Z5385 u84 84) u112 112)⟩,⟨⟨(R u90 Z1336 90),(R (R Z7334 u16 16) u24 24),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u49 Z2524 49),Z3735,(R (R Z5530 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5748 u126 126),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1547,(R (R Z7673 u24 24) u40 40),Z1547,Z1547⟩,Z2816,(R Z4388 u87 87)⟩,⟨⟨(R u45 Z638 45),Z6783,(R u45 Z638 45),(R u45 Z638 45)⟩,(R u107 Z1818 107),(R Z3074 u64 64),(R Z4724 u126 126)⟩,⟨⟨Z1122,(R Z7035 u64 64),Z1122,Z1122⟩,(R (R u43 Z2225 43) u47 47),Z3488,(R (R Z5415 u84 84) u126 126)⟩,⟨⟨(R u90 Z1356 90),(R Z7357 u16 16),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u113 Z2556 113),Z3799,(R Z5552 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1403,(R (R Z7394 u16 16) u64 64),Z1403,Z1403⟩,Z2651,Z3847⟩,⟨⟨(R u78 Z281 78),(R (R Z5774 u106 106) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z7783 u40 40),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,Z2880,Z4520⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6833 u40 40),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1882,(R u63 (R u45 Z3108 45) 63),(R (R (R Z5338 u84 84) u87 87) u126 126)⟩,⟨⟨Z1160,(R Z7180 u16 16),Z1160,Z1160⟩,(R u45 Z2309 45),Z3579,(R (R Z5459 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5683 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1435 u26 26),(R Z7485 u64 64),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u113 Z2714 113),Z3880⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z5809 u112 112) u126 126),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1666,(R Z7850 u64 64),Z1666,Z1666⟩,(R (R Z2942 u105 105) u125 125),(R Z4568 u106 106)⟩,⟨⟨Z959,(R Z6872 u40 40),Z959,Z959⟩,(R (R Z2017 u40 40) u47 47),(R (R (R Z3313 u112 112) u126 126) u127 127),(R Z5369 u84 84)⟩,⟨⟨Z1254,(R Z7316 u16 16),Z1254,Z1254⟩,(R u113 Z2510 113),Z3639,(R (R Z5499 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5712 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1513 u77 77),(R (R Z7622 u40 40) u64 64),(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R Z2782 u126 126),(R Z4288 u84 84)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z6730 u64 64),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,Z1755,(R u43 Z3009 43),(R Z4652 u106 106)⟩,⟨⟨Z1005,(R Z6945 u64 64),Z1005,Z1005⟩,(R u45 (R u43 Z2103 43) 45),Z3375,(R (R (R Z5392 u84 84) u102 102) u112 112)⟩,⟨⟨(R u90 Z1340 90),(R (R Z7338 u16 16) u24 24),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u49 Z2528 49),Z3760,(R (R Z5537 u87 87) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5755 u106 106),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z7681 u24 24) u64 64),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4404 u87 87) u112 112)⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z6794 u24 24),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,Z1853,Z3080,(R (R Z5317 u22 22) u84 84)⟩,⟨⟨Z1127,(R (R Z7062 u16 16) u40 40),Z1127,Z1127⟩,(R u107 Z2238 107),Z3495,(R (R (R Z5425 u22 22) u87 87) u106 106)⟩,⟨⟨Z1361,(R Z7367 u16 16),Z1361,Z1361⟩,(R u49 Z2576 49),Z3814,(R (R Z5557 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1410,Z7401,Z1410,Z1410⟩,Z2659,Z3860⟩,⟨⟨(R u8 Z303 8),(R Z5779 u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7795 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2884,(R Z4536 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1887,(R (R Z3179 u46 46) u64 64),(R (R Z5355 u84 84) u102 102)⟩,⟨⟨Z1164,(R (R Z7295 u16 16) u24 24),Z1164,Z1164⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3601,(R (R Z5467 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5694 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1452 90),(R Z7507 u24 24),(R u90 Z1452 90),(R u90 Z1452 90)⟩,Z2736,Z3884⟩,⟨⟨(R u1 Z417 1),(R (R (R Z5826 u102 102) u106 106) u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1674,Z2958,Z4576⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z6882 u64 64),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R Z2022 u47 47),Z3317,(R (R Z5374 u84 84) u102 102)⟩,⟨⟨(R Z1279 u26 26),(R Z7321 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u113 Z2514 113),Z3665,(R Z5521 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1519,(R (R Z7651 u24 24) u64 64),Z1519,Z1519⟩,Z2787,(R Z4304 u84 84)⟩,⟨⟨(R u107 Z558 107),(R Z6763 u64 64),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1779 u102 102) u106 106),(R u107 Z3028 107),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R Z1065 u22 22),(R (R Z6981 u24 24) u64 64),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R Z2177 u46 46),Z3395,(R (R (R Z5403 u84 84) u106 106) u112 112)⟩,⟨⟨(R u90 Z1344 90),(R (R (R Z7342 u16 16) u24 24) u64 64),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u49 Z2532 49),Z3764,(R Z5542 u87 87)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5759 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1574,(R Z7696 u64 64),Z1574,Z1574⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4414 u87 87) u126 126)⟩,⟨⟨(R u78 (R Z718 u77 77) 78),Z6804,(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,Z1864,Z3090,(R (R (R Z5322 u22 22) u84 84) u112 112)⟩,⟨⟨Z1133,Z7092,Z1133,Z1133⟩,Z2242,Z3501,(R Z5443 u22 22)⟩,⟨⟨Z1383,(R Z7373 u16 16),Z1383,Z1383⟩,(R u113 Z2605 113),Z3823,(R Z5569 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5579 u87 87) u112 112) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1394,(R (R Z7383 u16 16) u40 40),Z1394,Z1394⟩,Z2626,Z3831⟩,⟨⟨(R u65 Z226 65),(R Z5765 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1583,(R (R Z7758 u40 40) u64 64),Z1583,Z1583⟩,Z2871,Z4488⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R Z6821 u24 24),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,Z1875,Z3098,(R (R Z5329 u84 84) u87 87)⟩,⟨⟨Z1140,(R (R Z7117 u24 24) u64 64),Z1140,Z1140⟩,(R u43 Z2247 43),Z3540,(R (R Z5448 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5670 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u12 Z1421 12),(R (R Z7433 u24 24) u64 64),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R Z2679 u84 84),Z3866⟩,⟨⟨(R Z326 u15 15),(R Z5786 u126 126),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1656,(R (R Z7836 u40 40) u64 64),Z1656,Z1656⟩,Z2889,Z4555⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6861,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z1949,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z5360 u84 84)⟩,⟨⟨(R Z1173 u24 24),(R Z7304 u16 16),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u49 Z2492 49),Z3616,(R (R Z5476 u22 22) u112 112)⟩⟩,⟨⟨⟨Z87,Z5702,Z87,Z87⟩,⟨Z1469,(R Z7560 u64 64),Z1469,Z1469⟩,Z2755,(R Z4265 u84 84)⟩,⟨⟨(R u12 Z463 12),(R (R Z5854 u106 106) u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,(R u49 (R u1 Z1697 1) 49),(R Z2971 u26 26),(R Z4600 u106 106)⟩,⟨⟨Z992,(R (R Z6920 u16 16) u24 24),Z992,Z992⟩,(R Z2047 u111 111),Z3324,(R Z5379 u84 84)⟩,⟨⟨Z1306,(R (R Z7331 u16 16) u64 64),Z1306,Z1306⟩,(R u113 Z2521 113),Z3716,(R (R Z5527 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z5743 u112 112),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z7664 u24 24),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u63 Z2805 63),(R Z4376 u87 87)⟩,⟨⟨(R u12 Z589 12),(R (R Z6778 u16 16) u64 64),(R u12 Z589 12),(R u12 Z589 12)⟩,(R u43 Z1789 43),Z3052,(R Z4700 u112 112)⟩,⟨⟨(R Z1090 u87 87),(R (R Z7026 u40 40) u64 64),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 Z2222 43),Z3434,(R (R (R Z5410 u84 84) u112 112) u126 126)⟩,⟨⟨(R u90 Z1353 90),(R Z7353 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2553 113),Z3793,(R Z5547 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5657 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1399,(R (R (R Z7387 u16 16) u40 40) u64 64),Z1399,Z1399⟩,Z2648,Z3842⟩,⟨⟨(R u8 Z251 8),Z5770,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u79 Z1601 79),(R Z7768 u64 64),(R u79 Z1601 79),(R u79 Z1601 79)⟩,Z2876,Z4504⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R Z6825 u24 24),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,Z1879,Z3102,(R (R (R Z5335 u84 84) u87 87) u112 112)⟩,⟨⟨Z1146,(R Z7166 u64 64),Z1146,Z1146⟩,(R u43 (R u12 Z2252 12) 43),Z3561,(R (R Z5452 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5678 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1431,(R Z7460 u64 64),Z1431,Z1431⟩,(R u49 Z2688 49),Z3875⟩,⟨⟨(R u8 Z354 8),(R Z5800 u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1660,(R Z7845 u64 64),Z1660,Z1660⟩,(R u113 Z2921 113),(R Z4559 u102 102)⟩,⟨⟨Z954,(R Z6869 u40 40),Z954,Z954⟩,(R (R Z1965 u40 40) u46 46),(R u63 (R Z3237 u47 47) 63),(R (R Z5365 u84 84) u102 102)⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R Z7311 u16 16),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u113 Z2507 113),Z3632,(R (R (R Z5486 u22 22) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5709 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1474,(R Z7587 u64 64),Z1474,Z1474⟩,Z2764,(R Z4271 u84 84)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z6597 u64 64),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1742,(R (R Z2993 u106 106) u126 126),(R (R Z4628 u102 102) u106 106)⟩,⟨⟨Z999,(R (R Z6926 u16 16) u40 40),Z999,Z999⟩,(R (R (R Z2099 u72 72) u102 102) u112 112),Z3328,(R Z5387 u84 84)⟩,⟨⟨(R u90 Z1337 90),(R (R Z7335 u16 16) u24 24),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u49 Z2525 49),Z3756,(R Z5532 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5750 u126 126),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u78 Z1548 78),(R (R Z7674 u24 24) u40 40),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R (R Z2835 u87 87) u127 127),(R (R Z4392 u87 87) u102 102)⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z6787 u40 40),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,(R u107 Z1819 107),(R Z3075 u64 64),(R (R (R Z5313 u22 22) u84 84) u87 87)⟩,⟨⟨Z1123,(R Z7036 u64 64),Z1123,Z1123⟩,(R u107 Z2228 107),Z3489,(R (R Z5419 u22 22) u87 87)⟩,⟨⟨(R u90 Z1358 90),(R (R Z7361 u16 16) u64 64),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u113 Z2557 113),Z3800,(R (R Z5553 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5661 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1407,(R (R Z7396 u16 16) u64 64),Z1407,Z1407⟩,Z2652,Z3854⟩,⟨⟨(R u78 Z290 78),(R Z5775 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1625,(R (R Z7786 u40 40) u64 64),Z1625,Z1625⟩,Z2881,(R Z4524 u102 102)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6840,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1884,(R u45 Z3115 45),(R Z5352 u84 84)⟩,⟨⟨Z1161,(R (R Z7187 u16 16) u64 64),Z1161,Z1161⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3582,(R Z5460 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1440 90),(R Z7487 u64 64),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R Z5823 u102 102) u106 106) u112 112),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1669,(R Z7851 u64 64),Z1669,Z1669⟩,Z2946,(R Z4570 u112 112)⟩,⟨⟨Z960,(R (R Z6873 u40 40) u64 64),Z960,Z960⟩,(R (R Z2018 u40 40) u47 47),(R (R (R Z3314 u112 112) u126 126) u127 127),(R Z5370 u84 84)⟩,⟨⟨(R Z1275 u26 26),(R Z7318 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u113 Z2511 113),Z3641,(R (R Z5500 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1515 u77 77) u125 125),(R Z7643 u24 24),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,(R Z2783 u102 102),(R (R Z4292 u84 84) u106 106)⟩,⟨⟨(R u107 Z554 107),(R Z6742 u40 40),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1756,(R u63 (R u43 Z3011 43) 63),(R Z4656 u112 112)⟩,⟨⟨Z1009,(R Z6958 u64 64),Z1009,Z1009⟩,(R u45 (R u43 Z2114 43) 45),Z3380,(R (R (R Z5395 u84 84) u102 102) u126 126)⟩,⟨⟨(R u90 Z1341 90),(R (R Z7339 u16 16) u24 24),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2529 49),Z3761,(R Z5538 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5756 u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u78 Z1559 78),(R (R Z7684 u24 24) u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R (R Z2839 u87 87) u127 127),(R Z4408 u87 87)⟩,⟨⟨(R u78 Z711 78),Z6796,(R u78 Z711 78),(R u78 Z711 78)⟩,(R Z1859 u40 40),Z3082,(R (R Z5318 u22 22) u84 84)⟩,⟨⟨Z1128,(R Z7065 u16 16),Z1128,Z1128⟩,(R u107 Z2239 107),Z3496,(R (R (R Z5426 u22 22) u87 87) u112 112)⟩,⟨⟨Z1362,(R (R Z7369 u16 16) u64 64),Z1362,Z1362⟩,(R u49 Z2579 49),Z3816,(R (R (R Z5560 u87 87) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5666 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1413,Z7406,Z1413,Z1413⟩,Z2660,Z3861⟩,⟨⟨(R u8 Z304 8),(R Z5780 u112 112),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z7796 u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,Z2885,Z4544⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6849,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1888,(R (R Z3181 u46 46) u64 64),(R Z5356 u84 84)⟩,⟨⟨Z1165,(R Z7297 u16 16),Z1165,Z1165⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3602,(R (R Z5468 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5696 u106 106) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z7511 u24 24) u64 64),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,Z2742,Z3885⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5830 u102 102) u112 112) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1675,Z2960,Z4580⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6883 u64 64),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2032,Z3318,(R Z5375 u84 84)⟩,⟨⟨(R u90 Z1281 90),(R Z7322 u16 16),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u113 Z2515 113),Z3672,(R Z5522 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z5720 u112 112),Z139,Z139⟩,⟨Z1523,(R Z7653 u24 24),Z1523,Z1523⟩,(R u63 Z2795 63),(R (R Z4308 u84 84) u126 126)⟩,⟨⟨(R u12 Z579 12),(R (R Z6767 u16 16) u24 24),(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1780 u102 102),(R u107 Z3033 107),(R Z4680 u106 106)⟩,⟨⟨(R Z1067 u22 22),Z6984,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R Z2178 u46 46),Z3399,(R (R Z5404 u84 84) u106 106)⟩,⟨⟨(R u90 Z1347 90),(R Z7344 u16 16),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u113 Z2549 113),Z3767,(R (R Z5543 u87 87) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5761 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 Z1576 63),(R Z7704 u64 64),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4416 u87 87) u126 126)⟩,⟨⟨(R u79 Z755 79),(R Z6805 u64 64),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1866,Z3091,(R (R Z5323 u22 22) u84 84)⟩,⟨⟨Z1134,(R Z7110 u24 24),Z1134,Z1134⟩,(R u43 Z2243 43),Z3506,(R Z5444 u22 22)⟩,⟨⟨Z1385,(R Z7374 u16 16),Z1385,Z1385⟩,(R u113 Z2613 113),Z3826,(R (R (R Z5572 u87 87) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5584 u87 87) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1395,(R (R Z7384 u16 16) u40 40),Z1395,Z1395⟩,Z2628,Z3832⟩,⟨⟨(R u65 Z232 65),(R (R Z5766 u102 102) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 Z1585 63),(R Z7762 u64 64),(R u63 Z1585 63),(R u63 Z1585 63)⟩,Z2872,(R Z4496 u112 112)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R Z6822 u24 24),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,Z1876,Z3099,(R (R Z5330 u84 84) u87 87)⟩,⟨⟨Z1142,Z7125,Z1142,Z1142⟩,(R u43 Z2248 43),Z3553,(R (R Z5449 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5673,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1422,Z7448,Z1422,Z1422⟩,(R Z2680 u84 84),Z3868⟩,⟨⟨(R u79 Z341 79),(R Z5796 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1657,(R (R Z7839 u40 40) u64 64),Z1657,Z1657⟩,Z2893,Z4556⟩,⟨⟨(R u90 Z926 90),(R Z6863 u40 40),(R u90 Z926 90),(R u90 Z926 90)⟩,Z1953,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z5361 u84 84) u126 126)⟩,⟨⟨Z1242,(R (R Z7306 u16 16) u64 64),Z1242,Z1242⟩,(R u49 Z2495 49),Z3618,(R (R Z5481 u22 22) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5703 u126 126),Z88,Z88⟩,⟨Z1471,(R Z7565 u64 64),Z1471,Z1471⟩,(R Z2756 u22 22),(R Z4267 u84 84)⟩,⟨⟨(R u12 Z474 12),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u12 Z474 12),(R u12 Z474 12)⟩,(R u113 (R u65 Z1714 65) 113),(R Z2972 u26 26),(R Z4604 u112 112)⟩,⟨⟨Z993,(R Z6922 u16 16),Z993,Z993⟩,(R (R Z2048 u101 101) u111 111),Z3325,(R (R Z5380 u84 84) u126 126)⟩,⟨⟨(R u90 Z1334 90),(R (R Z7332 u16 16) u24 24),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2522,Z3719,(R Z5528 u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5744 u112 112),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z7666 u24 24) u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u63 Z2807 63),(R Z4380 u87 87)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6779,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u43 Z1801 43),Z3067,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R Z1091 u87 87),(R Z7030 u64 64),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2223 43),Z3439,(R Z5412 u84 84)⟩,⟨⟨(R u90 Z1354 90),(R Z7354 u16 16),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u113 Z2554 113),Z3794,(R Z5548 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5658 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1400,(R (R Z7391 u16 16) u64 64),Z1400,Z1400⟩,Z2649,Z3843⟩,⟨⟨(R u8 Z260 8),Z5771,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u79 Z1604 79),(R Z7775 u64 64),(R u79 Z1604 79),(R u79 Z1604 79)⟩,Z2878,(R Z4508 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6827 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1880,Z3103,(R (R Z5336 u84 84) u87 87)⟩,⟨⟨Z1147,(R Z7169 u64 64),Z1147,Z1147⟩,(R u107 Z2276 107),Z3572,(R Z5454 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5681 u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u12 Z1432 12),(R (R Z7478 u40 40) u64 64),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u49 Z2694 49),Z3878⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5805 u106 106) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1662,(R Z7847 u64 64),Z1662,Z1662⟩,(R u113 Z2928 113),(R Z4560 u102 102)⟩,⟨⟨Z957,(R Z6870 u40 40),Z957,Z957⟩,(R (R Z1967 u40 40) u46 46),Z3308,(R (R Z5367 u84 84) u106 106)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z7312 u16 16),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,(R u113 Z2508 113),Z3635,(R (R (R Z5494 u22 22) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1477,(R Z7604 u64 64),Z1477,Z1477⟩,Z2773,(R Z4280 u84 84)⟩,⟨⟨Z512,(R (R Z6669 u40 40) u64 64),Z512,Z512⟩,Z1748,Z2999,(R (R Z4632 u102 102) u112 112)⟩,⟨⟨Z1003,(R Z6928 u16 16),Z1003,Z1003⟩,(R (R Z2100 u72 72) u112 112),Z3339,(R (R Z5388 u84 84) u126 126)⟩,⟨⟨(R u90 Z1338 90),(R (R Z7336 u16 16) u24 24),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u49 Z2526 49),Z3758,(R Z5533 u87 87)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5753 u102 102),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R Z7675 u24 24) u40 40),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R Z2836 u87 87),(R Z4396 u87 87)⟩,⟨⟨(R u78 Z708 78),Z6788,(R u78 Z708 78),(R u78 Z708 78)⟩,Z1837,(R Z3077 u64 64),(R (R Z5315 u22 22) u84 84)⟩,⟨⟨Z1124,(R (R Z7056 u16 16) u24 24),Z1124,Z1124⟩,(R u107 Z2229 107),Z3491,(R (R Z5420 u22 22) u87 87)⟩,⟨⟨(R u90 Z1359 90),(R Z7362 u16 16),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u113 Z2558 113),Z3811,(R (R Z5554 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1408,(R (R Z7397 u16 16) u64 64),Z1408,Z1408⟩,Z2653,Z3858⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5776 u106 106),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1626,(R Z7790 u64 64),Z1626,Z1626⟩,Z2882,Z4528⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6842 u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1885,(R u63 (R u45 Z3121 45) 63),(R Z5353 u84 84)⟩,⟨⟨Z1162,(R Z7229 u24 24),Z1162,Z1162⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3585,(R Z5464 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1443 90),(R Z7488 u64 64),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R (R Z2731 u101 101) u125 125),Z3882⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z5824 u102 102) u106 106),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,Z1671,Z2947,(R Z4572 u112 112)⟩,⟨⟨Z962,(R Z6877 u64 64),Z962,Z962⟩,(R (R Z2020 u40 40) u47 47),(R (R Z3315 u112 112) u127 127),(R (R Z5371 u84 84) u126 126)⟩,⟨⟨(R Z1276 u26 26),(R (R Z7319 u16 16) u64 64),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u113 Z2512 113),Z3653,(R (R (R Z5501 u22 22) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5714,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1516 u77 77) u125 125),(R Z7647 u24 24),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,(R (R Z2784 u102 102) u126 126),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z6752 u24 24),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,Z1773,(R u63 (R u43 Z3016 43) 63),Z4664⟩,⟨⟨(R Z1063 u22 22),(R Z6973 u24 24),(R Z1063 u22 22),(R Z1063 u22 22)⟩,Z2175,Z3382,(R (R Z5398 u84 84) u112 112)⟩,⟨⟨(R u90 Z1342 90),(R (R Z7340 u16 16) u24 24),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2530 49),Z3762,(R Z5539 u87 87)⟩⟩,⟨⟨⟨Z194,Z5757,Z194,Z194⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z7686 u24 24) u64 64),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2840,(R Z4410 u87 87)⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R Z6800 u40 40),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,(R Z1862 u40 40),Z3085,(R (R (R Z5319 u22 22) u84 84) u102 102)⟩,⟨⟨Z1131,(R (R Z7067 u16 16) u64 64),Z1131,Z1131⟩,(R u107 Z2240 107),Z3498,(R (R Z5427 u22 22) u87 87)⟩,⟨⟨Z1365,(R (R Z7371 u16 16) u40 40),Z1365,Z1365⟩,(R u49 Z2588 49),Z3817,(R (R (R Z5561 u87 87) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5667 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1418,(R Z7410 u64 64),Z1418,Z1418⟩,Z2671,Z3862⟩,⟨⟨(R u8 Z306 8),(R (R Z5781 u112 112) u126 126),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7807 u40 40) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z2886,(R Z4548 u126 126)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z6850 u40 40),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z1889,(R (R Z3182 u46 46) u64 64),(R (R Z5357 u84 84) u106 106)⟩,⟨⟨Z1166,(R Z7298 u16 16),Z1166,Z1166⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3613,(R Z5469 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5698 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1466,Z7526,Z1466,Z1466⟩,Z2745,Z3886⟩,⟨⟨(R u65 Z440 65),(R Z5844 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1677,Z2963,(R Z4584 u126 126)⟩,⟨⟨(R Z986 u84 84),(R Z6900 u64 64),(R Z986 u84 84),(R Z986 u84 84)⟩,(R (R Z2043 u101 101) u111 111),Z3320,(R (R Z5376 u84 84) u106 106)⟩,⟨⟨(R u90 Z1283 90),(R Z7323 u16 16),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2516 113),Z3680,(R Z5523 u87 87)⟩⟩,⟨⟨⟨Z141,(R Z5723 u126 126),Z141,Z141⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z7654 u24 24) u40 40),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u63 Z2796 63),(R (R Z4338 u22 22) u102 102)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z6769 u16 16),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R Z1781 u106 106),(R u107 Z3035 107),(R Z4684 u106 106)⟩,⟨⟨Z1076,(R Z7000 u64 64),Z1076,Z1076⟩,(R u43 Z2212 43),Z3412,(R (R (R Z5406 u84 84) u106 106) u126 126)⟩,⟨⟨(R u90 Z1348 90),(R Z7345 u16 16),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2550 113),Z3769,(R Z5544 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5762 u102 102) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1577,(R Z7711 u64 64),Z1577,Z1577⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z4472⟩,⟨⟨(R u79 Z756 79),(R Z6812 u40 40),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1869,Z3094,(R (R Z5324 u22 22) u84 84)⟩,⟨⟨Z1135,(R Z7111 u24 24),Z1135,Z1135⟩,(R u43 Z2244 43),Z3517,(R Z5445 u22 22)⟩,⟨⟨Z1388,(R Z7375 u16 16),Z1388,Z1388⟩,(R u113 Z2614 113),Z3828,(R (R (R Z5575 u87 87) u106 106) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19016 ok19016)
