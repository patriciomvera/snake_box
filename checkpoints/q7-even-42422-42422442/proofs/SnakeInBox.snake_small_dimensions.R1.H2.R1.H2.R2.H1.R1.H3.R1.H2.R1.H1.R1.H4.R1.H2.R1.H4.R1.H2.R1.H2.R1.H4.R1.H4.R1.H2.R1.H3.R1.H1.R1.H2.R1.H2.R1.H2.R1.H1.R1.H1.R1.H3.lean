import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 936830091722522644) (lf 57349)) (node (lf 128104984289447) (lf 1008913531800387648) (lf 1099008063799459948) (lf 128104984289447)) (node (lf 1581241) (lf 12214255662) (lf 1581241) (lf 1581241)) (node (lf 778271) (lf 1099000918584492112) (lf 778271) (lf 778271))) (node (node (lf 110511187435657) (lf 3522847) (lf 882802288551657508) (lf 110511187435657)) (node (lf 61026184060967) (lf 927833891879370792) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 8855337980866691924032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 7674647250169005228040) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876933) (lf 3408225) (lf 936849888703545382) (lf 10268876933)) (node (lf 34638307680295) (lf 86871619387416) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 950373879711924232) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 134148203511820) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960982613777399830) (lf 878288798956634136) (lf 1062950678941237296) (lf 10551960982613777399830)) (node (lf 9224218816401005428890) (lf 8855337962174994251806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023647) (lf 950356289807319082) (lf 2023647) (lf 2023647)) (node (lf 132506789224625) (lf 828743704826249230) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1335443) (lf 17114800353) (lf 7010564470111323176980) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1080976073842098252) (lf 9003074060844199149628) (lf 90067113590792198824411146)) (node (lf 125908377215173) (lf 1008918473160097838) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 8781289765007005958152) (lf 843877) (lf 843877))) (node (node (lf 11476885643) (lf 3522863) (lf 129754720993316) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 139647641436206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 131954281152576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 8781496930589865377800) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12282224791) (lf 3309933) (lf 8707908129171172032550) (lf 12282224791)) (node (lf 135802505322675) (lf 7600959361861928157208) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579145) (lf 116011227922444) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567638062) (lf 1062942977795899404) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253521) (lf 878301993499017246) (lf 8560172052492199690288) (lf 1253521)) (node (lf 35738356211743) (lf 94569274638376) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120901657) (lf 116010826203184) (lf 8120901657) (lf 8120901657)) (node (lf 136355885498596) (lf 8781397854696597929998) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 26941055131661) (lf 1144037463741677664) (lf 8781695128555888640080) (lf 26941055131661)) (node (lf 15503843527) (lf 9371783759039157452854) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 855758700152127496) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431687) (lf 3375425) (lf 936856480001851428) (lf 113809185431687)) (node (lf 132503030833297) (lf 1080969473349779520) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523106831) (lf 113263388508236) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855486620552901755048) (lf 78067741605900) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14563877013) (lf 3539321) (lf 936849888971980842) (lf 14563877013)) (node (lf 864792845495894168) (lf 756691601904173086) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990867) (lf 950356288330924052) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 104465953177612) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3020234789) (lf 1144021519011135528) (lf 1044936280565940274) (lf 3020234789)) (node (lf 140200686117051) (lf 7600923341861002149928) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 950363986925699122) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 1044936278150021134) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1122313) (lf 3293453) (lf 1098969576328445988) (lf 1122313)) (node (lf 59926403915789) (lf 1008889889079164952) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 8855337977568157040698) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 828755799051681800) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026940553) (lf 3359055) (lf 8560054953404329705510) (lf 14026940553)) (node (lf 1089971177395601554) (lf 1008919575893114958) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 136354475212896) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 846758097832804364) (lf 15772246187) (lf 15772246187))) (node (node (lf 1532059) (lf 107212988088350) (lf 8707800044979138199594) (lf 1532059)) (node (lf 138001528627387) (lf 6863008537417445982238) (lf 138001528627387) (lf 138001528627387)) (node (lf 974937) (lf 122608163455012) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 1062953972912341004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1035920284480454790) (lf 139651063988270) (lf 936853188446388286) (lf 1035920284480454790)) (node (lf 1441187619047702576) (lf 11543101484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1663131) (lf 1004410481660166204) (lf 1663131) (lf 1663131)) (node (lf 136905641107641) (lf 8560226076996030562318) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 828753600833699860) (lf 1106053)) (node (lf 101716705222793) (lf 13087801408) (lf 8707718990081450033212) (lf 101716705222793)) (node (lf 1614019) (lf 927843783054671918) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 792708304429219848) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3309861) (lf 1098975073886666788) (lf 7379382255801213173892)) (node (lf 34637770743847) (lf 1144006673993547816) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 8265060184905422045248) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 855785093397463048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3514795) (lf 1098979475289178150) (lf 1237015)) (node (lf 11437512780695877238806) (lf 918817891967942680) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12396716473473078771784) (lf 116008409006092) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1957999) (lf 855775192826560524) (lf 1957999) (lf 1957999))) (node (node (lf 10671579279) (lf 900827138058944536) (lf 7231970450385677025328) (lf 10671579279)) (node (lf 35738222026797) (lf 8855355976573503766558) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023575) (lf 950362886877184042) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 765690004797423630) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 872488965) (lf 16712081633) (lf 846777894948012052) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 13826023502) (lf 8560226103384309628990) (lf 90068884532267569981440010)) (node (lf 125907840311429) (lf 1008919572671741998) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 6567707497755597504520) (lf 1892581) (lf 1892581))) (node (node (lf 1207006482449645572) (lf 3277107) (lf 882808885621522468) (lf 1207006482449645572)) (node (lf 62125695688745) (lf 12214992950) (lf 62125695688745) (lf 62125695688745)) (node (lf 130305886871749) (lf 112163608428616) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 8560145008904202862600) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1261021641035644936) (lf 3342703) (lf 6567833617236861780010) (lf 1261021641035644936)) (node (lf 7010591510958326464662) (lf 7600977376260437671960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 129756532932620) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 101166881308684) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1843345) (lf 918841536971112478) (lf 8560226095687728234544) (lf 1843345)) (node (lf 69823350956063) (lf 900812289283047464) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 950363986791481392) (lf 14564368537) (lf 14564368537)) (node (lf 136355885383892) (lf 6936768483318561112078) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 9003074038853966594068) (lf 2617319431)) (node (lf 59926403964965) (lf 16107724912) (lf 9003074085033454960744) (lf 59926403964965)) (node (lf 1646665) (lf 113261912113206) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1062924286098178056) (lf 7315726437) (lf 7315726437))) (node (node (lf 711647915559436422) (lf 3506497) (lf 1098986069003108388) (lf 711647915559436422)) (node (lf 1080969475564863656) (lf 918844284810657864) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100949364644900102929465414) (lf 136353133035596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 801718802353078284) (lf 1925227) (lf 1925227))) (node (node (lf 12416393353) (lf 3359103) (lf 7231970447087142141994) (lf 12416393353)) (node (lf 1116998273120665752) (lf 7822176178857304195102) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 102762974726248130400632900) (lf 1004417076045676564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 129754720993292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30239724216359) (lf 13087637548) (lf 7010609522600271380530) (lf 30239724216359)) (node (lf 140200551833759) (lf 7600959370658021179432) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827037) (lf 116011094704188) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 7010609502809062080526) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740061028098481635332) (lf 3293455) (lf 846770192460890148) (lf 9740061028098481635332)) (node (lf 130304812884139) (lf 756691608480841758) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107132035269) (lf 8855364999165921312826) (lf 128107132035269) (lf 128107132035269)) (node (lf 1099008067021611204) (lf 8560054936911655288840) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 10134659219) (lf 3539279) (lf 7674638259462424887334) (lf 10134659219)) (node (lf 4094058517) (lf 14228258900) (lf 4094058517) (lf 4094058517)) (node (lf 8191291231262545068174) (lf 116009886015530) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 91262015537164) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12550627475) (lf 105564056191040) (lf 828760199782613040) (lf 12550627475)) (node (lf 103916399583387) (lf 9371765731446508404766) (lf 103916399583387) (lf 103916399583387)) (node (lf 581655) (lf 127558314950692) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 1098986069003108364) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26940786663461) (lf 13087719478) (lf 936856486981271620) (lf 26940786663461)) (node (lf 12953575613) (lf 8265042159511796252716) (lf 12953575613) (lf 12953575613)) (node (lf 6510321749) (lf 1062972120223285308) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 8707908115977032499214) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1597573) (lf 17114783983) (lf 7010528441314304147476) (lf 1597573)) (node (lf 828759099802173576) (lf 927851487487967304) (lf 8707746011679214305340) (lf 828759099802173576)) (node (lf 46734412161093) (lf 900825483422728238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 882780298318807048) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399556) (lf 3227943) (lf 936846584397053988) (lf 7379454317793767399556)) (node (lf 61027123585067) (lf 102264245534766) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 8265069192104676802624) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 1062950676256882696) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691241495) (lf 3342691) (lf 8707709970787567370278) (lf 3691241495)) (node (lf 135802102669491) (lf 100065759117336) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595533) (lf 122606955347980) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 792726996127137804) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 105014032031887) (lf 1116999920173121560) (lf 8781496952580097933360) (lf 105014032031887)) (node (lf 12685107373) (lf 113260301500446) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 950373881993625642) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 846754799298052110) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 139654621561024) (lf 1044936278552674324) (lf 1409392645)) (node (lf 837764100167843978) (lf 14227767363) (lf 8781695118660283990078) (lf 837764100167843978)) (node (lf 8412670170696942895236) (lf 1117015860944044078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 8559955857719852957704) (lf 1876131) (lf 1876131))) (node (node (lf 1207006484530044932) (lf 3408183) (lf 1071960072789655588) (lf 1207006484530044932)) (node (lf 62126769446953) (lf 918836588229263418) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306960629957) (lf 116561655005256) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899561) (lf 8560226073697495678984) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1261056275853246472) (lf 3482023) (lf 8707655929791062081578) (lf 1261056275853246472)) (node (lf 9076653869361651826838) (lf 8855364980474223640600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855378520966094717072) (lf 950352989393338382) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773452495) (lf 936845484885409804) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1008911880251703440) (lf 10940039198) (lf 8707908134668730171440) (lf 1008911880251703440)) (node (lf 34638576082975) (lf 1144006672784932904) (lf 34638576082975) (lf 34638576082975)) (node (lf 16711885001) (lf 950373882396278832) (lf 16711885001) (lf 16711885001)) (node (lf 8523800691) (lf 8707655914397899292686) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 101166210138148) (lf 11208302727)) (node (lf 33538393350181) (lf 17046986878) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 131953610063926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 6494001586253917896712) (lf 7852630117) (lf 7852630117))) (node (node (lf 927828394254614662) (lf 3195205) (lf 1098992666072973348) (lf 927828394254614662)) (node (lf 3959873587) (lf 1117002668415320136) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 123159127523406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 1062927584632881164) (lf 16040960235) (lf 16040960235))) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 8781496949281563050026) (lf 7969822186296669536392)) (node (lf 33539064487979) (lf 94568603549726) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704738771093) (lf 122606955348004) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 882808885621522444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88859811120682653817520134) (lf 107215269134382) (lf 9002947954557074407474) (lf 88859811120682653817520134)) (node (lf 1144019871287689374) (lf 113260972589096) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810587) (lf 127558315606120) (lf 1810587) (lf 1810587)) (node (lf 16712130805) (lf 8707709957593427836942) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 9740205152083657170948) (lf 3424537) (lf 1044928579017981988) (lf 9740205152083657170948)) (node (lf 1062952877965025450) (lf 918821195066474526) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128106595131529) (lf 9371954898024021098554) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 7010555456314998652936) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 828760199111524390) (lf 7748434236364146507923)) (node (lf 7852154901) (lf 16107307120) (lf 7852154901) (lf 7852154901)) (node (lf 1712209) (lf 950352988990685192) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 12348325900) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12684845205) (lf 131954482741360) (lf 8707664940288851722288) (lf 12684845205)) (node (lf 105015911211163) (lf 7379562407478526738462) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 134155384815652) (lf 1827033) (lf 1827033)) (node (lf 16175177961) (lf 1098992666072973324) (lf 16175177961) (lf 16175177961))) (node (node (lf 57727649128487) (lf 918841538850160698) (lf 1044949475108126800) (lf 57727649128487)) (node (lf 1581247) (lf 116559775957036) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 1071979319612260414) (lf 15101305037) (lf 15101305037)) (node (lf 8523833403) (lf 747678904554389524) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597575) (lf 140204578824383) (lf 7674638249566820237332) (lf 1597575)) (node (lf 8560118009301034123400) (lf 13423370312) (lf 8781587031169715273788) (lf 8560118009301034123400)) (node (lf 97926681115943859833552900) (lf 1008916274136809518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 6493893499862860808200) (lf 15101305041) (lf 15101305041))) (node (node (lf 2885804043) (lf 3195179) (lf 104465953177636) (lf 2885804043)) (node (lf 61026049777679) (lf 123154966773806) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 8855446067257749012544) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 7231970428395444469768) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282175639) (lf 3342697) (lf 9002866883166711824422) (lf 12282175639)) (node (lf 101717107859607) (lf 7600923333064909127704) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858284177) (lf 14161477644) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438094895) (lf 855777391849848844) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1581215) (lf 756694358199435294) (lf 8560145030894435418160) (lf 1581215)) (node (lf 35738356244527) (lf 9371954882630858309662) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120967257) (lf 1071972721200316458) (lf 8120967257) (lf 8120967257)) (node (lf 7852564565) (lf 1062927584633061390) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 8707709960891962720276) (lf 4630683653)) (node (lf 1053944578863022218) (lf 15033172003) (lf 9002947964452679057476) (lf 1053944578863022218)) (node (lf 5302181895) (lf 16643981358) (lf 5302181895) (lf 5302181895)) (node (lf 1892515) (lf 792708304429416456) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3391803) (lf 1044939574134423588) (lf 43433863667727)) (node (lf 11216124835161333661736) (lf 900825488254632000) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1062970472298815690) (lf 131954818023496) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132506789159081) (lf 8707908112678497615880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12416393367) (lf 3408249) (lf 8707664936990316838954) (lf 12416393367)) (node (lf 136901614297257) (lf 131951596797976) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728595) (lf 1071979316391034894) (lf 1728595) (lf 1728595)) (node (lf 1144046262788341966) (lf 1098975073886666764) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 417827) (lf 900827139132686376) (lf 9003074054247129382960) (lf 417827)) (node (lf 69823216672815) (lf 9371765736944066543656) (lf 69823216672815) (lf 69823216672815)) (node (lf 761939) (lf 1062972119417978928) (lf 761939) (lf 761939)) (node (lf 17114800375) (lf 846777894545358862) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 936839987327189028) (lf 13355835527)) (node (lf 59927477755949) (lf 837753103238774808) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754491495030974873608) (lf 105565599039546) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517))) (node (node (lf 11879456911) (lf 3424585) (lf 1099008059235991588) (lf 11879456911)) (node (lf 133602945163411) (lf 1008918476381487180) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967751) (lf 131955623329876) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 747678904554258444) (lf 16846282987) (lf 16846282987))) (node (node (lf 3959676955) (lf 13086605347) (lf 9002866885365735079978) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 900806791724908574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8117540287063797563540) (lf 122607492284452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488242360368) (lf 1071960072789655564) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 127004935774343) (lf 131954482479150) (lf 1044938479991849020) (lf 127004935774343)) (node (lf 35738356260913) (lf 123156577386536) (lf 35738356260913) (lf 35738356260913)) (node (lf 1728715) (lf 134154580066420) (lf 1728715) (lf 1728715)) (node (lf 16712114409) (lf 8781505941087655018510) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 92918464454789) (lf 3408159) (lf 801737494051029028) (lf 92918464454789)) (node (lf 26941189349391) (lf 92368640786472) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 7527172407557188288576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 8707655911099364409352) (lf 16577798375) (lf 16577798375))) (node (node (lf 1677893637) (lf 3424599) (lf 8707664934791293583398) (lf 1677893637)) (node (lf 7852040213) (lf 7084261376612771282968) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412361) (lf 122607895642120) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 114354578292748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14832607381) (lf 1179715) (lf 855785096081817648) (lf 14832607381)) (node (lf 7010609527555859234970) (lf 105563719991326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728711) (lf 122607895887910) (lf 1728711) (lf 1728711)) (node (lf 16175177905) (lf 1071986461069115404) (lf 16175177905) (lf 16175177905))) (node (node (lf 57727112224777) (lf 12483584058) (lf 1062977067757174888) (lf 57727112224777)) (node (lf 12953559217) (lf 139649520484396) (lf 12953559217) (lf 12953559217)) (node (lf 1810637) (lf 1044951125180874820) (lf 1810637) (lf 1810637)) (node (lf 16846315707) (lf 101165002162196) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 1044916484390027284) (lf 90117)) (node (lf 101716168335497) (lf 1080971125838446656) (lf 1099009163311087726) (lf 101716168335497)) (node (lf 1581233) (lf 1144014369366392878) (lf 1581233) (lf 1581233)) (node (lf 1843423) (lf 1099008065611399276) (lf 1843423) (lf 1843423))) (node (node (lf 110512261177481) (lf 3178789) (lf 936845484885409828) (lf 110512261177481)) (node (lf 34637904994319) (lf 1008898685172187176) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 8707664918298619166728) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295441557) (lf 3440993) (lf 1044936279760633894) (lf 14295441557)) (node (lf 11437260579116744491030) (lf 7527028270378879615000) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 62128917192781) (lf 1004417075240370184) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 792724797103849484) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10551960982613777399822) (lf 107212584632344) (lf 1071957878195994672) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 109961766567966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826967) (lf 1004399485335765034) (lf 1826967) (lf 1826967)) (node (lf 16174948529) (lf 8559955861018387841038) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1597587) (lf 17114800321) (lf 7674647256766074994708) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 1117004870861127756) (lf 7674728344649111994430) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 1080976068271767598) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 9002650693891923230728) (lf 876645) (lf 876645))) (node (node (lf 13624500363) (lf 3178801) (lf 130854232637476) (lf 13624500363)) (node (lf 1450033) (lf 837769595913191478) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 136352327729216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 9002857859474782650376) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282159239) (lf 3342701) (lf 8781695105466144456742) (lf 12282159239)) (node (lf 100617327796375) (lf 8265042148516679974936) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912724066449) (lf 122608297689100) (lf 114912724066449) (lf 114912724066449)) (node (lf 110621361578709332299202606) (lf 1071950177184858124) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1581209) (lf 878304192522305566) (lf 8707746005082144538672) (lf 1581209)) (node (lf 69823350956087) (lf 819747494782418984) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 122607895969840) (lf 15101272277) (lf 15101272277)) (node (lf 136355885498580) (lf 6936741461720796839950) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 107762072748165) (lf 3260675) (lf 9002947938064399990804) (lf 107762072748165)) (node (lf 59926672416811) (lf 16107044899) (lf 9003056057440805912656) (lf 59926672416811)) (node (lf 13893165191) (lf 105565330604086) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 882780298319003656) (lf 1990819) (lf 1990819))) (node (node (lf 113810124972175) (lf 3408193) (lf 1044942872669356068) (lf 113810124972175)) (node (lf 132503030800529) (lf 1116998270368809024) (lf 132503030800529) (lf 132503030800529)) (node (lf 61028331806735) (lf 116561923440716) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150634525732254580904) (lf 747675606019325964) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715094446217) (lf 3187075) (lf 1044936280029069354) (lf 101715094446217)) (node (lf 1116998273120780456) (lf 6715371534432717832222) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728659) (lf 950363984912433172) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 107764488110092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6778363941) (lf 11543085091) (lf 1062950679075455026) (lf 6778363941)) (node (lf 105015911309471) (lf 8265006128515753967656) (lf 105015911309471) (lf 105015911309471)) (node (lf 614427) (lf 1004407182454145074) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 1062950676659535886) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 22541666164743) (lf 3162383) (lf 792726996127137828) (lf 22541666164743)) (node (lf 59927477723149) (lf 1080947483117223960) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 109963645616186) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 6936741458422261956616) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559497) (lf 3440975) (lf 828759099599880230) (lf 114910844559497)) (node (lf 1089973376418857106) (lf 1080977169931173966) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532717199) (lf 139653010145376) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 882786895388639244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671579283) (lf 107213927612460) (lf 8707908131370195288106) (lf 10671579283)) (node (lf 103916399648939) (lf 7084369466302363254814) (lf 103916399648939) (lf 103916399648939)) (node (lf 729111) (lf 122608297689124) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 936856480001851404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 1044939579503476798) (lf 8486322021408760414342)) (node (lf 175926223028272) (lf 100067101294636) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056347) (lf 1044951124644003900) (lf 2056347) (lf 2056347)) (node (lf 16712016089) (lf 8707800029585975410702) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1138821) (lf 17114816759) (lf 8560036929110215540756) (lf 1138821)) (node (lf 128105521225897) (lf 1144019869408149568) (lf 9002866895261339729980) (lf 128105521225897)) (node (lf 1630403) (lf 1008908577555300398) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 101164196659208) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3326245) (lf 101167015542820) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 1116987275252531244) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 882806691161735176) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3539297) (lf 7010609516003201613862) (lf 2080579607)) (node (lf 105015777091763) (lf 10200924184) (lf 105015777091763) (lf 105015777091763)) (node (lf 12396716473473078755400) (lf 14160265228) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574799) (lf 882796790993436684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546511) (lf 918841536568459288) (lf 7674692308155511570480) (lf 10671546511)) (node (lf 4094124077) (lf 112160789856286) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002143725928598) (lf 950363986388828202) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 792711602964299790) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 16712081601) (lf 855785094202769428) (lf 1409359877)) (node (lf 102815948431499) (lf 1080980471888609364) (lf 8707800055974254477374) (lf 102815948431499)) (node (lf 8412670172896167502018) (lf 13825065006) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 828743704423596040) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3391797) (lf 936852081955274788) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 1144014370574942262) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301381) (lf 7822347338732888768584) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 8781505937789120135176) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10330573011789929414664) (lf 3375473) (lf 828759099868315690) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 8855355973274968883224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085524113) (lf 129757338238988) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 846773490995822604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1843393) (lf 1008913529518686238) (lf 8707800048277673082928) (lf 1843393)) (node (lf 34638576148527) (lf 927833887449923624) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272265) (lf 1004407182319927344) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 7231916388498450808846) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 765703198936973348) (lf 2617368583)) (node (lf 33538124898317) (lf 1144046259834699888) (lf 9003083094431732973676) (lf 33538124898317)) (node (lf 57729796874311) (lf 8265096208204882935862) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1071931485487136776) (lf 7852597349) (lf 7852597349))) (node (node (lf 927820697673220230) (lf 3522881) (lf 1044949469739221028) (lf 927820697673220230)) (node (lf 1080969475564863632) (lf 927851484065415240) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 100948774286038799349235726) (lf 139651667968076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 101164599328780) (lf 7449976939) (lf 7449976939))) (node (node (lf 14563877001) (lf 3383707) (lf 7674692304856976687146) (lf 14563877001)) (node (lf 1531963) (lf 8264898036627138740254) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 1062965520469164052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 130854232637452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88858040197222780681601030) (lf 102265520603182) (lf 8560136024794692288562) (lf 88858040197222780681601030)) (node (lf 864796144299327646) (lf 109962437656616) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810643) (lf 122608164470844) (lf 1810643) (lf 1810643)) (node (lf 1693419988264583256) (lf 7231970431693979353102) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 9740205152082650513412) (lf 3326223) (lf 855777391849848868) (lf 9740205152082650513412)) (node (lf 130304812916909) (lf 86871082647582) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 116560715481146) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 6567833598545164107784) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3211601) (lf 8560081975002093977638) (lf 12013707411)) (node (lf 7852236851) (lf 1080987065535823968) (lf 7852236851) (lf 7852236851)) (node (lf 8781650092566125297806) (lf 116007603830792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 93461307228172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12550627467) (lf 107215269789760) (lf 7231925414389403238448) (lf 12550627467)) (node (lf 138001394393259) (lf 7084387480700872769566) (lf 138001394393259) (lf 138001394393259)) (node (lf 974871) (lf 129756532932644) (lf 974871) (lf 974871)) (node (lf 16175194321) (lf 1044949469739221004) (lf 16175194321) (lf 16175194321))) (node (node (lf 22542605918217) (lf 864793393975787578) (lf 1044942878038360132) (lf 22542605918217)) (node (lf 106115691389105) (lf 109962706092076) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 1071972722408276028) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 8781695092272004923406) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1138823) (lf 17114783935) (lf 8560054943508725055508) (lf 1138823)) (node (lf 1044936280432255142) (lf 954873085252239432) (lf 8781532987974186729532) (lf 1044936280432255142)) (node (lf 55530505183301) (lf 1008911876090232878) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348688) (lf 936823494652559368) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1138699) (lf 3309863) (lf 1062947375842476068) (lf 1138699)) (node (lf 61026049810447) (lf 105562780467246) (lf 61026049810447) (lf 61026049810447)) (node (lf 8634004080183119200394) (lf 8855365002464456196160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 1071957875511640072) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268893331) (lf 3178857) (lf 8781496947082539794470) (lf 10268893331)) (node (lf 105015777091751) (lf 102264782405656) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858316945) (lf 116010288283660) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324271) (lf 801734195516096524) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8191210140077751713934) (lf 10939990040) (lf 9002857881465015205936) (lf 8191210140077751713934)) (node (lf 105565801365676) (lf 8265096195010743402526) (lf 105565801365676) (lf 105565801365676)) (node (lf 8120901717) (lf 1044951123436044330) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 855761998687010830) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 139654084690112) (lf 1062950677062189076) (lf 2483134469)) (node (lf 1053944578930204834) (lf 14228676692) (lf 8560226106682844512324) (lf 1053944578930204834)) (node (lf 8412670172895966150788) (lf 15033172014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3424567) (lf 1098981670956531748) (lf 1171471)) (node (lf 11215908654132681343016) (lf 1008908580776837178) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8707854109071898132676) (lf 9150593976835685220424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108474212521) (lf 8707800026287440527368) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893333) (lf 3506545) (lf 9002803834970951778346) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 113259898847256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906966672) (lf 1004396184921784334) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1144046262788374758) (lf 1044931877552914444) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 303139) (lf 13087522846) (lf 8781695110963702595632) (lf 303139)) (node (lf 69823216705583) (lf 6863008542915004121128) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564270233) (lf 1044951123838697520) (lf 14564270233) (lf 14564270233)) (node (lf 8523800679) (lf 8781442890692871716878) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 846767993437601828) (lf 13355786375)) (node (lf 26941055082509) (lf 17047249022) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 139650191573046) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 828753600028393480) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956873) (lf 3227973) (lf 1062977062656868388) (lf 9731956873)) (node (lf 92487031319406406267060242) (lf 13422952520) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114912858300615) (lf 136353267253326) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846266603) (lf 1071934784021839884) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 3506559) (lf 8560145027595900534826) (lf 1269787)) (node (lf 33539064487963) (lf 819741997224280094) (lf 33539064487963) (lf 33539064487963)) (node (lf 134705007206597) (lf 116010288283684) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510992464) (lf 936852081955274764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88859811120685952352403462) (lf 109964249595950) (lf 9003074055346641010738) (lf 88859811120685952352403462)) (node (lf 1144019871287656606) (lf 8265096200508301541416) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827019) (lf 129756533555308) (lf 1827019) (lf 1827019)) (node (lf 136905775554745) (lf 8781496933888400261134) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 92918464454791) (lf 3490073) (lf 1062942977795899428) (lf 92918464454791)) (node (lf 129754989961386) (lf 1008893187614048286) (lf 129754989961386) (lf 129754989961386)) (node (lf 128107668971721) (lf 131953878499386) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 7231916385199915925512) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3391829) (lf 6936777503711955402790) (lf 1220629)) (node (lf 4093943829) (lf 16644178040) (lf 4093943829) (lf 4093943829)) (node (lf 44535523156041) (lf 950356287525617672) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 103358119837708) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1548437) (lf 136352529252472) (lf 8781451916583824146480) (lf 1548437)) (node (lf 138001528610987) (lf 7527136360068471586846) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 950352991003951142) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 1062977062656868364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 57727112241161) (lf 1080971125435793466) (lf 1062963873617641552) (lf 57727112241161)) (node (lf 106115557171377) (lf 123156845821996) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843421) (lf 1098994320306765886) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 765693303332306964) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 9002803822876323872788) (lf 1204363)) (node (lf 1044936280432255112) (lf 1144024269602144328) (lf 8707908141265799938108) (lf 1044936280432255112)) (node (lf 117111747322053) (lf 13422362670) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 828740405888663560) (lf 1843421) (lf 1843421))) (node (node (lf 10403045515) (lf 3244331) (lf 107764488110116) (lf 10403045515)) (node (lf 61027123585039) (lf 131951059927086) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162573) (lf 9150593972437638709312) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 7674692286165279014920) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671546515) (lf 3178861) (lf 7674728331454972461094) (lf 10671546515)) (node (lf 135802102669479) (lf 8265006119719660945432) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573265) (lf 14966784012) (lf 123709085573265) (lf 123709085573265)) (node (lf 110621361578709332567834702) (lf 882798990016725004) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1843359) (lf 878294296917508126) (lf 8707718983484380266544) (lf 1843359)) (node (lf 35738356244511) (lf 131951999451166) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288921) (lf 1071979318270083114) (lf 6510288921) (lf 6510288921)) (node (lf 136905641320661) (lf 1071934784022020110) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 9002857866071852417044) (lf 4630814725)) (node (lf 1417261) (lf 15033720928) (lf 8781695121958818873412) (lf 1417261)) (node (lf 13893181639) (lf 17046683694) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 801715503818375176) (lf 1990891) (lf 1990891))) (node (node (lf 9961448981879698046982) (lf 3506491) (lf 1062953972912341028) (lf 9961448981879698046982)) (node (lf 97318390276241) (lf 918839886764146752) (lf 97318390276241) (lf 97318390276241)) (node (lf 1062970472097464516) (lf 136352864600136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835670185) (lf 8781695088973470040072) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 101715094462601) (lf 3424633) (lf 846777896424407082) (lf 101715094462601)) (node (lf 136901614297241) (lf 136349643374616) (lf 136901614297241) (lf 136901614297241)) (node (lf 696403) (lf 116008409137172) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 1044932977064558604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1368227) (lf 918841537642201128) (lf 846777896961278002) (lf 1368227)) (node (lf 69823216672799) (lf 102265856147496) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 1071972721602969648) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 855785093800116238) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208417415) (lf 3178765) (lf 1044926379994693668) (lf 11208417415)) (node (lf 59926672416781) (lf 900803498022076440) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 9371810782835944980538) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940559) (lf 3457353) (lf 1099009158747635748) (lf 14026940559)) (node (lf 133603213598867) (lf 1080976070419546188) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858267791) (lf 136353669906516) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 765693303332175884) (lf 16040943819) (lf 16040943819))) (node (node (lf 1302683) (lf 89620399390744) (lf 7674728333653995716650) (lf 1302683)) (node (lf 94905178124558541550600218) (lf 1008893184392413214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406036) (lf 14161477668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312604388730732592) (lf 1098981670956531724) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 127005875298439) (lf 136352529055790) (lf 1062952878501363772) (lf 127005875298439)) (node (lf 1441187619047702576) (lf 131952670539816) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056403) (lf 134155385372788) (lf 2056403) (lf 2056403)) (node (lf 16712114393) (lf 8707745986390446866446) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 110510650499205) (lf 3440927) (lf 101166881308708) (lf 110510650499205)) (node (lf 61026184060971) (lf 864783497096069160) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 7600959383852160712768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 9002803816279254106120) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704458261) (lf 3359067) (lf 846777896155971622) (lf 5704458261)) (node (lf 1387172460931465252) (lf 7379409281792660979736) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 62127843434569) (lf 950362884595482632) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 127550328438796) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120958896783508) (lf 1597584) (lf 882806693846089776) (lf 120958896783508)) (node (lf 9224227824150620029098) (lf 9371810767442782191646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023635) (lf 950362886608748582) (lf 2023635) (lf 2023635)) (node (lf 132507057660081) (lf 1099008059235991564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57727649128457) (lf 1144016570873266234) (lf 1071984267011932264) (lf 57727649128457)) (node (lf 1581245) (lf 837769590141796398) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 1062965523690389572) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 846758097832935444) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544365527102) (lf 1062930883167944724) (lf 90119)) (node (lf 128105521160359) (lf 1116999922857476160) (lf 7674701321951836094524) (lf 128105521160359)) (node (lf 1597507) (lf 864793387331960878) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 74769206706184) (lf 1827023) (lf 1827023))) (node (node (lf 110512261243017) (lf 3195173) (lf 1044931877552914468) (lf 110512261243017)) (node (lf 61027123601455) (lf 1080956279210246184) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302231115) (lf 9371846814931498893376) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 9002812823478508863496) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295408773) (lf 3473761) (lf 1062950678270148646) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 92369177608216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 62128917192777) (lf 1044951121154342920) (lf 62128917192777) (lf 62128917192777)) (node (lf 1067481769849749676) (lf 101166210138124) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777367054) (lf 878304192119652376) (lf 1098979475960266800) (lf 10551960982613777367054)) (node (lf 1548349) (lf 9371846796239801221150) (lf 1548349) (lf 1548349)) (node (lf 2023623) (lf 950357389318963242) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 8707529813608332689422) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 7158066364012550996100) (lf 17114734817) (lf 8707664924895688933396) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 13691805772) (lf 8560172060188781084734) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 1117004865827602478) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 666607514057605128) (lf 876647) (lf 876647))) (node (node (lf 909820593553129611) (lf 3211569) (lf 134152767569956) (lf 909820593553129611)) (node (lf 35737416622125) (lf 918834389206007862) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 139650862661696) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 7231979435594699227144) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6715326495144419672198) (lf 3162479) (lf 9003056034351061729318) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 8855337958876459368472) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556881) (lf 116011630624780) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735787) (lf 1098971775351734284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1843353) (lf 878307491057238046) (lf 8781532981377116962864) (lf 1843353)) (node (lf 35738356146207) (lf 837761893560336424) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368585) (lf 950362887279837232) (lf 14564368585) (lf 14564368585)) (node (lf 1117027414004498644) (lf 8781415869095107444750) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8707908119275567382548) (lf 1105927)) (node (lf 33538124898341) (lf 16107462768) (lf 8781713142954398154832) (lf 33538124898341)) (node (lf 15503777927) (lf 9371810780636921724982) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 936823494652755976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3440961) (lf 1062957271447273508) (lf 113810124955787)) (node (lf 132504104607889) (lf 12886081600) (lf 132504104607889) (lf 132504104607889)) (node (lf 61028197556239) (lf 123158993305676) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579047833768) (lf 765690004797243404) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 119307280490633) (lf 3219847) (lf 1062950678538584106) (lf 119307280490633)) (node (lf 1116998273120780440) (lf 7084306415907579953182) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1744981) (lf 1004407180440879124) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 114361557975052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88255274378863047984037892) (lf 11544059948) (lf 1071957878330212402) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 9150449844055423057960) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007643) (lf 950367285460631602) (lf 1007643) (lf 1007643)) (node (lf 17114783927) (lf 1071957875914293262) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 40133852209157) (lf 3211535) (lf 801734195516096548) (lf 40133852209157)) (node (lf 103915728511147) (lf 10201727000) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455614601) (lf 112162668904506) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 7231889363602151653384) (lf 15906676933) (lf 15906676933))) (node (node (lf 14027202705) (lf 3457359) (lf 6936768496512700645414) (lf 14027202705)) (node (lf 8929061901273685835922) (lf 1117005966950203470) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532684431) (lf 136355548954736) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 1044916484389896204) (lf 1941613) (lf 1941613))) (node (node (lf 10671579275) (lf 13087408174) (lf 8781713122063677227050) (lf 10671579275)) (node (lf 103916399648923) (lf 8264961087021922041886) (lf 103916399648923) (lf 103916399648923)) (node (lf 778263) (lf 122609505796132) (lf 778263) (lf 778263)) (node (lf 16175194345) (lf 1044942872669356044) (lf 16175194345) (lf 16175194345))) (node (node (lf 1035927981061849222) (lf 918841538581725238) (lf 1071961177267748926) (lf 1035927981061849222)) (node (lf 175926223011888) (lf 102266124582956) (lf 175926223011888) (lf 175926223011888)) (node (lf 9224371956932425629850) (lf 1044957721713770556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712016057) (lf 8781587005880947834894) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1204357) (lf 17114816751) (lf 6494019607249497178132) (lf 1204357)) (node (lf 128104984289417) (lf 1144021520621748288) (lf 7674728343549600366652) (lf 128104984289417)) (node (lf 1663171) (lf 12482723886) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 846751500762972168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793297612932) (lf 3162407) (lf 846774590507466788) (lf 7379454317793297612932)) (node (lf 61026049810471) (lf 11543904300) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 9150503900445091135552) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 936849886690279432) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1677910023) (lf 3195235) (lf 7674692302657953431590) (lf 1677910023)) (node (lf 101717107957927) (lf 1143997876691910680) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858317001) (lf 14965571596) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574767) (lf 1062940778772611084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12819095703) (lf 1008913529116033048) (lf 8560136023695180660784) (lf 12819095703)) (node (lf 4362575917) (lf 8265069173412979130398) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 1004407181917274154) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 801718802353258510) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 16175079617) (lf 882806691967041556) (lf 2483101701)) (node (lf 129205167038635) (lf 14227767331) (lf 8781587032269226901566) (lf 129205167038635)) (node (lf 7822338331541218279556) (lf 14227767342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 6936642379230459625480) (lf 1990885) (lf 1990885))) (node (node (lf 1207006484530044938) (lf 3506485) (lf 1044938474622779428) (lf 1207006484530044938)) (node (lf 35737416605737) (lf 864793392700719162) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 113263120072776) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 7674728314962298044424) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1261056275853262868) (lf 3441009) (lf 6936768498711723900970) (lf 1261056275853262868)) (node (lf 9076653869361651925142) (lf 112160387203096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178546321) (lf 134154579509260) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735759) (lf 855780690384781324) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12953264273) (lf 1080971123556745246) (lf 8781587024572645507120) (lf 12953264273)) (node (lf 34638576148511) (lf 1008898681950552104) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711950553) (lf 950367285326413872) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 7674638246268285353998) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 792724797103849508) (lf 9597689991)) (node (lf 59927477723179) (lf 16644333688) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1098953083654012936) (lf 7047258181) (lf 7047258181))) (node (node (lf 927828394321764490) (lf 3547567) (lf 1062963868517138468) (lf 927828394321764490)) (node (lf 1080969475564830864) (lf 1008916277358231624) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644900102929465358) (lf 8855392031758801862734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 846754799297871884) (lf 7315742763) (lf 7315742763))) (node (node (lf 14564139161) (lf 3408255) (lf 8560136020396645777450) (lf 14564139161)) (node (lf 34638710399027) (lf 92369580261406) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 122606686879780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 134152767569932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811120685952419553314) (lf 107214866432046) (lf 9002857882564526833714) (lf 88859811120685952419553314)) (node (lf 1144019871287689398) (lf 7600977385056530694184) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1810635) (lf 122608298688574) (lf 1810635) (lf 1810635)) (node (lf 1693419988264484952) (lf 7674692289463813898254) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 882798990016725028) (lf 79791760605869319544422404)) (node (lf 103365905588394) (lf 819742003264143390) (lf 103365905588394) (lf 103365905588394)) (node (lf 128107668906181) (lf 8855446063959214129210) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 828759097586614280) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3244369) (lf 8781442903887011250214) (lf 12013723795)) (node (lf 3422855189) (lf 1117015862554853472) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092566125265038) (lf 122604673597448) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429720636300764741676) (lf 96760244764684) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269909) (lf 112163273441356) (lf 7674647272159237783600) (lf 1269909)) (node (lf 105015911276715) (lf 102265185058846) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038938879508502) (lf 129757338239012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16175194289) (lf 1062963868517138444) (lf 16175194289) (lf 16175194289))) (node (node (lf 57727112241189) (lf 878307492936286266) (lf 1062957276547874884) (lf 57727112241189)) (node (lf 12953575601) (lf 112161729380396) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 1044957721847988286) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 9003056021156922195982) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 17114718399) (lf 6567833605142233874452) (lf 1204359)) (node (lf 1044931881915957384) (lf 1008916278633300040) (lf 8560226102284798001212) (lf 1044931881915957384)) (node (lf 97926681079912863791333380) (lf 12885426222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1062924286097981448) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1006739467) (lf 3326247) (lf 1098976173398310948) (lf 1006739467)) (node (lf 34637770711055) (lf 109960827043886) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 113262583201856) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 1098979473275912200) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10671562903) (lf 3211625) (lf 8560145025396877279270) (lf 10671562903)) (node (lf 105015777091735) (lf 7379562404179991855128) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 122607358050316) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 101166478606348) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302681) (lf 13087473688) (lf 7231979457584931782704) (lf 1302681)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 1062965521945559082) (lf 5973385241) (lf 5973385241)) (node (lf 7852679253) (lf 882783596853886990) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4630618117) (lf 1144050660901912768) (lf 1071957876316946452) (lf 4630618117)) (node (lf 1053936882281627786) (lf 1080987068958376032) (lf 8707800059272789360708) (lf 1053936882281627786)) (node (lf 1630279) (lf 1144037459110920238) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 747672307484622856) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3506487) (lf 882809985133166628) (lf 43432789794827)) (node (lf 91882494649641645491191848) (lf 12483428410) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 990906280989769924) (lf 123158724870216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803273) (lf 8781587002582412951560) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 101715094462613) (lf 3252619) (lf 828760199379959850) (lf 101715094462613)) (node (lf 136902151184567) (lf 116558433779736) (lf 136902151184567) (lf 136902151184567)) (node (lf 8855446076609906933904) (lf 950363984509779982) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1080995317913796814) (lf 1062946276330831884) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 319523) (lf 1144003926154002462) (lf 9003056039848619868208) (lf 319523)) (node (lf 69823216705567) (lf 7600878305864728363048) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711884953) (lf 1044957720908464176) (lf 16711884953) (lf 16711884953)) (node (lf 8523800631) (lf 828760197500911630) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 855775192826560548) (lf 10134610055)) (node (lf 59926672416805) (lf 756688309945958424) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 7379562422871689527354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 6936723444023752441864) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015049) (lf 3293509) (lf 1071984262045827108) (lf 97316511015049)) (node (lf 102816619585683) (lf 1144024266179592264) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967755) (lf 139651802185806) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 1098956382188716044) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080595987) (lf 3539327) (lf 8707718980185845383210) (lf 2080595987)) (node (lf 67624059232307) (lf 837756396002197534) (lf 67624059232307) (lf 67624059232307)) (node (lf 134704470204565) (lf 122607358050340) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992432) (lf 1044938474622779404) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 100616656707719) (lf 112163272884270) (lf 855787295641944124) (lf 100616656707719)) (node (lf 1144019321196298398) (lf 116559507521576) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056415) (lf 129757338861676) (lf 2056415) (lf 2056415)) (node (lf 16712130793) (lf 7674701296663068655630) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 110510650499207) (lf 3522841) (lf 1071950177184858148) (lf 110510650499207)) (node (lf 129754989985965) (lf 10604380190) (lf 129754989985965) (lf 129754989985965)) (node (lf 128107132035209) (lf 136351925076026) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 7674638242969750470664) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677893651) (lf 3473749) (lf 7010564480006927826982) (lf 1677893651)) (node (lf 7852236837) (lf 1144050654458658936) (lf 7852236837) (lf 7852236837)) (node (lf 53331750412365) (lf 1004399483054063624) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 104457765683212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1810581) (lf 1179683) (lf 9002812845468741419056) (lf 1810581)) (node (lf 102816351084699) (lf 7600923336363444011038) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023641) (lf 950356289538883622) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 1071984262045827084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26940786647049) (lf 1116994973108994106) (lf 1071971072872398928) (lf 26940786647049)) (node (lf 12953559225) (lf 131952938975276) (lf 12953559225) (lf 12953559225)) (node (lf 14832804045) (lf 1099000917376532542) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 792714901499183124) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 828760197903564820) (lf 1335435)) (node (lf 1400875) (lf 927853686511222860) (lf 8781695117560772362300) (lf 1400875)) (node (lf 125907840344261) (lf 1144024264971190318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843417) (lf 6936615357632695353352) (lf 1843417) (lf 1843417))) (node (node (lf 11476787339) (lf 3309867) (lf 114361557975076) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 136349106503726) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 8560136001704948105224) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12282159251) (lf 3195245) (lf 8707745999584586399782) (lf 12282159251)) (node (lf 105015642841255) (lf 9150449835259330035736) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595473) (lf 116011093688332) (lf 132505178595473) (lf 132505178595473)) (node (lf 110621361578709332567834670) (lf 936842186350477324) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12953313425) (lf 878296495940796446) (lf 8781505959779352690736) (lf 12953313425)) (node (lf 69823350956091) (lf 136350046027806) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901705) (lf 1098994318964588586) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 1098956382188896270) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 7674701299961603538964) (lf 10000343173)) (node (lf 26941055131685) (lf 15033172035) (lf 8781713136357328388164) (lf 26941055131685)) (node (lf 15503794375) (lf 7084387493895012302902) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 101164196855816) (lf 1925315) (lf 1925315))) (node (node (lf 9961593105863866925062) (lf 3162431) (lf 1071961172301299748) (lf 9961593105863866925062)) (node (lf 132503030833321) (lf 927847086018904128) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062970472298815684) (lf 139651399532616) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150666052579048063176) (lf 9003056017858387312648) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268876937) (lf 3449251) (lf 855785095679164458) (lf 10268876937)) (node (lf 136902151184553) (lf 9372062965723380514840) (lf 136902151184553) (lf 136902151184553)) (node (lf 1745107) (lf 122605478903828) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 1062947375842476044) (lf 1974385) (lf 1974385))) (node (node (lf 1400995) (lf 11275624488) (lf 855785096216035378) (lf 1400995)) (node (lf 69823216607263) (lf 9371783751342576058408) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007709) (lf 116010826219570) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 882806691564388366) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13356032135) (lf 3195149) (lf 1062940778772611108) (lf 13356032135)) (node (lf 33538124849165) (lf 918817896531591192) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 7600959380553625829434) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559503) (lf 3391821) (lf 6494019617145101828134) (lf 114910844559503)) (node (lf 837769598262853778) (lf 13691387980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967695) (lf 139652204838996) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 792714901499052044) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269907) (lf 107212585435160) (lf 8560172049193664806954) (lf 1269907)) (node (lf 105016045559987) (lf 10603577374) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 14966784036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 936853181466918924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 819747502366670982) (lf 1335342) (lf 1071960077756121148) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 139649252048936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 1004407183125233724) (lf 1728667) (lf 1728667)) (node (lf 16712114361) (lf 8781532962685419290638) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 92919001325701) (lf 3473695) (lf 846773490995822628) (lf 92919001325701)) (node (lf 34637904994343) (lf 900812294115098664) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 7822320312737077985344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 828760197098258440) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425477) (lf 3318163) (lf 855785095410728998) (lf 5704425477)) (node (lf 1387172460931465236) (lf 7822131139562495524888) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 62128917192783) (lf 1004406080123928584) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218402152652) (lf 129749620129804) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1302559) (lf 139648916652158) (lf 936849889374634032) (lf 1302559)) (node (lf 9224227824150620029082) (lf 7600959365160463040542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728663) (lf 1044957720237375526) (lf 1728663) (lf 1728663)) (node (lf 16175145169) (lf 1099009158747635724) (lf 16175145169) (lf 16175145169))) (node (node (lf 101716705222823) (lf 918841539252813888) (lf 1099005864776204392) (lf 101716705222823)) (node (lf 12953526449) (lf 864791188308672558) (lf 12953526449) (lf 12953526449)) (node (lf 778319) (lf 1071972722945146948) (lf 778319) (lf 778319)) (node (lf 1144052310303654074) (lf 855765297221894164) (lf 1144052310303654074) (lf 1144052310303654074)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884494345342271550) (lf 1098959680723779604) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 12886237248) (lf 8560145037491505184828) (lf 128104447402121)) (node (lf 565315) (lf 900822184887795758) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 765686706262343688) (lf 2089183) (lf 2089183))) (node (node (lf 6198790635083801870468) (lf 3227941) (lf 1062946276330831908) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 11275468840) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302214667) (lf 7600977398250670227520) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 846777894142705672) (lf 15503777959) (lf 15503777959))) (node (node (lf 954846693886673028) (lf 3490145) (lf 1071957877524906022) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 94568200896536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12396716465226540220488) (lf 1044957718224109576) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080994217999302828) (lf 846767993437601804) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86441664369572064459407374) (lf 878307490654584856) (lf 7010609521500759752752) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 8265060166213724373022) (lf 4362575931) (lf 4362575931)) (node (lf 1630359) (lf 116010826154026) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 747675606019506190) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 17114734785) (lf 9002812830075578630164) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 1144026468625399884) (lf 8781532989073698357310) (lf 90068884532266470469812234)) (node (lf 117111747289221) (lf 13690830894) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 6493920521460625080328) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1206988890263601156) (lf 3309873) (lf 855787287454646308) (lf 1206988890263601156)) (node (lf 35737416622121) (lf 1008906381753581622) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323595) (lf 8855355999663247949896) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915945) (lf 7674701293364533772296) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1253401) (lf 3211631) (lf 9003074048749571244070) (lf 1253401)) (node (lf 135802505322663) (lf 109961363914776) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178579089) (lf 116012436029452) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090831) (lf 801737494051029004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1581201) (lf 900827138461597726) (lf 9002893910262034235440) (lf 1581201)) (node (lf 69823350956079) (lf 864783491727212584) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711885013) (lf 1004406082808283184) (lf 16711885013) (lf 16711885013)) (node (lf 134706416615636) (lf 828759097989267470) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 8781713109969049321492) (lf 1006706695)) (node (lf 24741897609229) (lf 16107044931) (lf 8781713156148537688168) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 109963377180726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1044909887320260616) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3473729) (lf 1071964470836232228) (lf 113810124955783)) (node (lf 864788446778294416) (lf 1144019868133081152) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028197523471) (lf 131955086458956) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052578913616040) (lf 792711602964119564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 119309428007061) (lf 3416479) (lf 7010609518202224869418) (lf 119309428007061)) (node (lf 9150449853405433495704) (lf 7379454321087469649950) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 64327135043605) (lf 950367283447365652) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 127555697704972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1368103) (lf 11543273516) (lf 1098979476094484530) (lf 1368103)) (node (lf 140200551866527) (lf 105564391079976) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608356753915930) (lf 1062965522482430002) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 1098979473678565390) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 101166478606372) (lf 40134926082057)) (node (lf 130304007577771) (lf 1143997877900525592) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 8265069188806141919290) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 7674611221371986198536) (lf 16443547845) (lf 16443547845))) (node (node (lf 936845489248256136) (lf 3490127) (lf 7010555472807673069606) (lf 936845489248256136)) (node (lf 4094058533) (lf 13825605710) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092566125297862) (lf 139654083887216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 1062930883167813644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12550660251) (lf 107214598701110) (lf 9003074050948594499626) (lf 12550660251)) (node (lf 138001394393267) (lf 100066161770526) (lf 138001394393267) (lf 138001394393267)) (node (lf 974919) (lf 127557509644324) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 1062957271447273484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1384489) (lf 12215148598) (lf 1098982775032021054) (lf 1384489)) (node (lf 106115691421881) (lf 105564659515436) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 1062965523153518652) (lf 1810525) (lf 1810525)) (node (lf 16711884985) (lf 9002947934765865107470) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 1335429) (lf 17114816703) (lf 828755799856988180) (lf 1335429)) (node (lf 128105521160329) (lf 918844288233209928) (lf 8560172059089269456956) (lf 128105521160329)) (node (lf 1613893) (lf 1144016568389681198) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 855758700151930888) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 3211559) (lf 855781789896425508) (lf 7379454317793767399558)) (node (lf 34637770743823) (lf 100065222246446) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 112163071557696) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 1044936277747367944) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3691192343) (lf 3309923) (lf 8560136018197622521894) (lf 3691192343)) (node (lf 101717107957911) (lf 8264961083723387158552) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 116009885581324) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856700463) (lf 1098969576328445964) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12819095695) (lf 1080971123154092056) (lf 8707709976285125509168) (lf 12819095695)) (node (lf 12953559227) (lf 8855364983772758523934) (lf 12953559227) (lf 12953559227)) (node (lf 6510288981) (lf 950367284923760682) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 101164599509006) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 139654621692096) (lf 936849887495585812) (lf 4630585349)) (node (lf 129205167022219) (lf 14228414548) (lf 9002947961154144174142) (lf 129205167022219)) (node (lf 8412634141899923931268) (lf 1080987063388209198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 7674512142180183867400) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3359031) (lf 1062952873400696868) (lf 9887797121270128132100)) (node (lf 62126769446957) (lf 900822189719748666) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960662733) (lf 8855392028460266979400) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 8707745983091911983112) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1261056275853262856) (lf 3457393) (lf 7010555475006696325162) (lf 1261056275853262856)) (node (lf 9076626847213796245654) (lf 8265069170114444247064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966728) (lf 950350790370050062) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773485263) (lf 882802288551657484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15100747921) (lf 1116999920575774750) (lf 9002947953457562779696) (lf 15100747921)) (node (lf 69823216705591) (lf 11274666024) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272217) (lf 1004410480854859824) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 8560081961807954444302) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 801731996492808228) (lf 10134560903)) (node (lf 59926403964941) (lf 16644595832) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 6272640657369000624136) (lf 7047258149) (lf 7047258149))) (node (node (lf 927828394321764486) (lf 3178821) (lf 1071971067906097188) (lf 927828394321764486)) (node (lf 1466419) (lf 1080973871396290632) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 116562057658446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 855761998686830604) (lf 7449960491) (lf 7449960491))) (node (node (lf 119309428007049) (lf 3441023) (lf 8707709972986590625834) (lf 119309428007049)) (node (lf 34638710399019) (lf 9371702681051725103134) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311307415701) (lf 116009885581348) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 855787287454646284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811084653856798556166) (lf 105564055535662) (lf 9002866889763781591090) (lf 88859811084653856798556166)) (node (lf 9371810785588751548574) (lf 8265069178910537269288) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056413) (lf 127557510299752) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267224) (lf 8560136005003482988558) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 9740205152083657170950) (lf 3408153) (lf 936842186350477348) (lf 9740205152083657170950)) (node (lf 129754184655018) (lf 900806796556959774) (lf 129754184655018) (lf 129754184655018)) (node (lf 119310502109321) (lf 123157785346106) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815079) (lf 6936768480020026228744) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013756563) (lf 3293521) (lf 9002803832771928522790) (lf 12013756563)) (node (lf 7852154917) (lf 15033565280) (lf 7852154917) (lf 7852154917)) (node (lf 8781650092016033906830) (lf 950350789967396872) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 97859890610188) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1548443) (lf 123158389719136) (lf 8560090987698906873904) (lf 1548443)) (node (lf 138001528610995) (lf 9371783745845017919518) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777875) (lf 134154579509284) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 1071971067906097164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26940786663433) (lf 900827140340645946) (lf 1071964475802632260) (lf 26940786663433)) (node (lf 12953575601) (lf 113261241024556) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 1062972120357503038) (lf 15101305045) (lf 15101305045)) (node (lf 8523833451) (lf 9003074035555431710734) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1335431) (lf 140204578889967) (lf 828759098391920660) (lf 1335431)) (node (lf 1044936279962468488) (lf 1008916280780783688) (lf 8707800054874742849596) (lf 1044936279962468488)) (node (lf 97926681115941660810297348) (lf 1144019866924613678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305049) (lf 639585916293333000) (lf 15101305049) (lf 15101305049))) (node (node (lf 2885787659) (lf 3162411) (lf 103366441533476) (lf 2885787659)) (node (lf 61027123585063) (lf 112159850332206) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 116561118134336) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 7010609499510527197192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3309929) (lf 8781505954281794551846) (lf 10268893319)) (node (lf 135802505339063) (lf 7527136356769936703512) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595529) (lf 116010422517772) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438291503) (lf 846770192460890124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302673) (lf 1144021517937393688) (lf 7674701315354766327856) (lf 1302673)) (node (lf 35738356244535) (lf 123155906297886) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 1062972119015325738) (lf 6510288969) (lf 6510288969)) (node (lf 8121131093) (lf 936826793187639310) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483200005) (lf 136355549806784) (lf 1098979474081218580) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 1117015865977405536) (lf 8781587035567761784900) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 16107044910) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 765686706262540296) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794823) (lf 3359035) (lf 936853181466918948) (lf 43432789794823)) (node (lf 11216124826914795126824) (lf 1144016569598197818) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1062963875027697860) (lf 9371954905720602493000) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803241) (lf 9002947931467330224136) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268893321) (lf 3375481) (lf 8560090984400371990570) (lf 10268893321)) (node (lf 101717107875993) (lf 123155503644696) (lf 101717107875993) (lf 101717107875993)) (node (lf 8855446076609772716176) (lf 1004407180038225934) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1144046262788374734) (lf 1071953475719790604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 352291) (lf 1144021518340046878) (lf 8781713125362212110384) (lf 352291)) (node (lf 34638307647519) (lf 100066832859176) (lf 34638307647519) (lf 34638307647519)) (node (lf 9150593986187708924056) (lf 1062965522348212272) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712130803) (lf 8781451897892126474254) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 882796790993436708) (lf 11208351879)) (node (lf 33538393350157) (lf 83572547764248) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135164195684672269221896) (lf 8265006138411358617658) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 7010510420318724866056) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059465) (lf 3342661) (lf 1071986461069115428) (lf 114908697059465)) (node (lf 133603213631667) (lf 927853683088670796) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300559) (lf 123159530176596) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 81366276538380) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080595979) (lf 107213658325027) (lf 8781505956480817807402) (lf 2080595979)) (node (lf 34638576115755) (lf 864777994169073694) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 116010422517796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 1062952873400696844) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 127005875314855) (lf 123158389325870) (lf 936852088934760508) (lf 127005875314855)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 130856045183086) (lf 1826971) (lf 1826971)) (node (lf 16712130745) (lf 8707718964792682594318) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 92919001325703) (lf 3359007) (lf 1098971775351734308) (lf 92919001325703)) (node (lf 26941189349415) (lf 1144001176435408926) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 139650460008506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463))) (node (node (lf 46730922074131) (lf 3359063) (lf 8560090982201348735014) (lf 46730922074131)) (node (lf 7852236821) (lf 17046831230) (lf 7852236821) (lf 7852236821)) (node (lf 62127843434573) (lf 116010825875464) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 107756703219724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810621) (lf 1335440) (lf 846777896827060272) (lf 1810621)) (node (lf 138001260109995) (lf 8265006123018195828766) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777815) (lf 1004399485067329574) (lf 1777815) (lf 1777815)) (node (lf 16175177937) (lf 1099005860212703244) (lf 16175177937) (lf 16175177937))) (node (node (lf 57727649128485) (lf 1116999922454822970) (lf 1098992670636671056) (lf 57727649128485)) (node (lf 12953559225) (lf 136350985551916) (lf 12953559225) (lf 12953559225)) (node (lf 1810645) (lf 950373883738456132) (lf 1810645) (lf 1810645)) (node (lf 17114816699) (lf 801722100888141844) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597579) (lf 17114800369) (lf 6936777493816350752788) (lf 1597579)) (node (lf 32438747504683) (lf 1008918479804039244) (lf 8781713131959281877052) (lf 32438747504683)) (node (lf 112713432342661) (lf 927853678659469358) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843409) (lf 7674485120582419595272) (lf 1843409) (lf 1843409))) (node (node (lf 13624270987) (lf 3326251) (lf 127555697704996) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1179694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468941) (lf 9371954901322555981888) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803303) (lf 8707709954294892953608) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671546503) (lf 3244397) (lf 8560226090190170095654) (lf 10671546503)) (node (lf 105015642841239) (lf 105563317338136) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 122608163454988) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 1044928579017981964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15100797073) (lf 107212987285534) (lf 7674728336952530599984) (lf 15100797073)) (node (lf 35738356211759) (lf 139648580960286) (lf 35738356211759) (lf 35738356211759)) (node (lf 5973286937) (lf 950357389721616432) (lf 5973286937) (lf 5973286937)) (node (lf 1117027414004498644) (lf 6936723447322287325198) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 9002866873271107174420) (lf 13221568645)) (node (lf 33538393350187) (lf 15033983072) (lf 8707908152260916215888) (lf 33538393350187)) (node (lf 13490512007) (lf 102266795671606) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 846751500763168776) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 3350935) (lf 1098982770468175908) (lf 113809185431691)) (node (lf 106114751766673) (lf 1008911879311720512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 9150512914241415659596) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 666610811518697484) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12416393365) (lf 3506553) (lf 882806693443436586) (lf 12416393365)) (node (lf 136901614182553) (lf 139648178307096) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728707) (lf 950352989795991572) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 103366441533452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1466531) (lf 13087604776) (lf 936849889508851762) (lf 1466531)) (node (lf 96114251527134608856891438) (lf 7527136365566029725736) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 761883) (lf 122607895986226) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 936849887092932622) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7305658333200028598407) (lf 3244301) (lf 1071947978161569828) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 927825095786348568) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645))) (node (node (lf 11879456905) (lf 3457357) (lf 6936741474914936373286) (lf 11879456905)) (node (lf 1089973376620322978) (lf 1144026465202847820) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717255) (lf 131956428636256) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 101165002031116) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269899) (lf 89620802043934) (lf 8560226092389193351210) (lf 1269899)) (node (lf 105016045559979) (lf 1144001175226794014) (lf 105016045559979) (lf 105016045559979)) (node (lf 729159) (lf 116011093688356) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 1044939574134423564) (lf 16175194349) (lf 16175194349))) (node (node (lf 1035927981128999074) (lf 1597486) (lf 1098981675520393276) (lf 1035927981128999074)) (node (lf 175926223028284) (lf 918828887084220460) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056395) (lf 950367286131720252) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 9002893891570336563214) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 110512261111941) (lf 3490079) (lf 855780690384781348) (lf 110512261111941)) (node (lf 26941189316623) (lf 918826692624613416) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 8265042170506912530496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 6936777487219280986120) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295408787) (lf 3375457) (lf 882806693175001126) (lf 14295408787)) (node (lf 1499191) (lf 8264852997332330070040) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 1004407179635572744) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 130849265975308) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10551960965571011592206) (lf 139651064135806) (lf 1044936280431722544) (lf 10551960965571011592206)) (node (lf 9224227824150619963546) (lf 8265042151815214858270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827015) (lf 1062965521677123622) (lf 1827015) (lf 1827015)) (node (lf 16175145137) (lf 666610812592488462) (lf 16175145137) (lf 16175145137))) (node (node (lf 97318121824393) (lf 954870336271843392) (lf 1071986466035187820) (lf 97318121824393)) (node (lf 12953526449) (lf 1008906378532012078) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 1062965524495695952) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 882786895388770324) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p36880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c75b93331c8a0d2c0d988cf1cce0d8c17a8e9a919f225c44682230442189400281ce9133225c73a81bf1c8a03ac71788cf1132391448d933384a208f495d491b869639140d982232665233e72280eb112e223472c8e75036618940e78005119e0d2c48d93339cce0d8c958491b836608f411048cf9c8a03ac71781bf11330b7c3c582f91d6d0d5e39e86fc83c739140d982ff061a39640f481cc826b025c72280331d4e06cc4418135044a088431186cd06960d3c1ab924f1d663a6c74081e704d606fc73a81f703d23ac47468e590cfa0c340f1883d802a0b72180c30f01da0b8209ac1351cb2226441e888f1236220c10e8e4500663a9c6808d0306023acc13782730d9a195492781e703da3a3475883f30e0e3adc17782f925fa3a047178ead0fca051e330834306920c3c18881470d874a5c2c5867b0d851c1e72c8e45110600cc32a924f03da3ac474681e70fbe197c1a183490232233c740833305da1f1c3e08e2f0e0e1e942aa8eac919f197c99d43019c8a06cc4678eb70cc64cd492786210c9e0734758830126663a0299dc78b266f1f7c3d053358cc639146808d0303ce07a40f68e751d1a3ac43ba826b0fbe3a6c95886bf0d8a0b9c31a86390cf619e474092510f4a0c3c996c5a50b15233e722865905ea493c74d81e904d639d209ac8831c8a00cc09a8eb1265a3a0499a924f03ce4cda383c4071c8a220c019924f03ce246c46786cd0e0e127497e873d082a3adc224865f0d814ce694b86c0a66f19f40dd8e8d061a077a99ace450c8e196475b93338f161e843ef8e8ca65b04d4758867d119e391417682ef1d1a38bc75b87df040a197c3618449265a3ab42aa87a8a65b391401984070cb6105c2a287a8826b06ec48d888310b6025c72280330c9e493c0f381f71cea3a34995826b07e63acc09a873f1d6a1a0c0ef830d01563a0424a849d265a3ab209ac6cd037639146808d030dd61c1c24a8ead265a3a041868343068216d49988eb705f238bc92881350fae18d42c5805d03c54cc618681bb0f161f4c170801501da078c997c6870b154cb672282ed05de38bc75b928b80824a2a995c1bb1c8a3a6c95882e705ea3a0475b830d0f164942994c6d10dfd4c9e0b58169004921764a2885ca64b252c49b53138cee1d94989483b9076001a991c78b1d6d4c8636f85e4a63f101c32b854708314c7625884a90bc921d6097884f909e21d298dc5df09714c6602c858aa62f1024219531580ba162a989c8150e654c4633b86c0a61f19dc35f4bdf896e12745ef47078d9a06dc04b849d0e0d4c3602b81e0a6172174984c94511494c1e04e8738a60b07740ef80130c6608e2981c1df0cfa3ac2383c70704494c0607592c29097212c49152ff9286223297ec651093a1bb297dc6770fb21afa41cc8391119224624a80ae9083210444849118c4e212c48852f9881601642728681088d4aee95d8e66a5ef1b3411152f58dfa4bce36986d50bc94bc60bc85e4914722344a188a2a5db191401281db25d94bbe7098eb308123ab425b849d13a94bb632280250f8e048c19852eb803608ac17148399072228c15b52e98fb21e82973c88f25cb251444c52e38012002c0f0863304694b867598e6725731b5c11a48a985124ae47334845908a22a296fc16106f94ae614b829525714b7606c80c8a5b74b5c42d52d986da1ce296bc943112d4b5636b8700897b15dc19844b7897a173425b52d3881210cc01285f9091a12e2968c015087e041c2d9847ea59f4a140bd52cd92424b2e47e8860a5931694963c5f70ab54b1642f88d3926a234a961c78b05c54b0648f92bf926a221a95ec6e1014608da95dc3631d354ae670f8eb5256f027495ac6dd04691c1e37588971286246a381c7030c561c1a959c1b700960a2c0e740cf929621da066c0cd0026033a958ce451d360bcc71752afa5624abc28084f315c54ac69578acf09ee2b2a957cad715b613ec56452ad809219cc0e752ab8d7a4aa632e8272a54f057c952c0a30bc94a8e04f85e4a543027436b8238a53f0f8c94ec93b127a231246dc93111b51b1e72c8e7504ee399a362c6c70c521b1294dc78305994a66301853d0b46162a719c1f103d2391a712ce251c660bb47264e2585e20bbc712527b8c0a49ea94bc46d08be162a6d7c6dd0e6936b66d78dad0b1534866908d230b154a5636f8234a5274a4c3a8874f23f14a4e8bf874b23014a461c0928f8ff61fe4322528da4ce064c0b28024890319cc0e8447b890215cc23d528b881215543338432a513204c41a46d98db61b642f252878b660542942c15d02be0092941c9010d3b251c479469b8d3a188434d528182ca029293fc4850945239e303858b10161792426c84d11cd15962b58565100549f6302843b09121434274527b887613b293cc7f70f1e0b8a39cc6dd04711cde39c86330e6d49de43b894b10d949d63e283d0a4e7200c938c87f1212254a937c58b24db1f1c322526b846208d40b086df24d31b842f248eb86d2028411b437b91a22514475437986f6178c1bc52678236058c0c952658cbe1af2931c38707bd4986168830685fb0b441c382fca4bf101c2828503082949762d087caa4b70e8492a52598e8a1d0490d52578bf6163c2f48610a4ab04440c052538b361832928c0eb05c1493e0d981c4a49b4934019802d1c21493677b80291c85) (ReplayFast.packedGroup 6 0x18cc02881e091d706f447592a50469235649f8873921221ca45ed309110922a63318704913702842f248998b62162a09ac1351d19225e36b8232912318ec37f4887837e4c02430c6d104e51c1e367829301320892376c67d04024c32361c09f09c21206064843380aa162a20cc6770e650fbe04c828b044908863b683ef0599078e3de81d38b621aec3f541cd80ba07820a3c09d046904d60f183ff04424ac41108e9b0d860c3472c830b1d4e0bfc0f18e450366051c0e6823b04ce399c709828903a6250c09a41d3911a225c98141cd837e1b0c1868e590616073445e8ea711522f820a3c2211d361b0c1868e5906163a9c0e682d5037e3914759825f1c26051c45481d317be3ab20e9c04103a604fc08341d39d361c1c72241479c8a06fc0e686c3061e0c2c16a830d1cb2088475981471106250c4468e13006606cc17f8e9b04be225c75393031cce222447e88d50caa0c446808d030456074c14a8e1f0866151420c8ead081201042a79319004910ce72281b30d860bfc1108e9b04be051c4418943112e0c3472c830b1d4e22349818e67039a08ac0df82d51c26221c49a885f0902125424e8ead08120104219842d004a198496844819c8a00cc05841d39c8a06cc36182ff04423a6c759825f028e220c4a18897061a39641858ea7111a4c0c73381cd045606fc18782d51c2600cc44488fd11aa221c49a885f123e195418892ef10c21204756849d015e0014376862503a5120672281b300820094022848103a619843398eb090c339140198eb30caa3a6c2a284191d5a1c1e2aa933c828f391444c82211d36391412f86550d86073416b81e30366340468181c525c20bd40f38eb11d6e1f7c32f81470efe1e9435f86c50aa219ec23c4419880e127420c42218d860c3472c830b1d4e0734188830f0696078c0df933306c6399c14492bb04423acc7098e4503663a9c72c828925ee227c45f8923113a23f4430889b126a221c44b89430d9a0fcc6808d030066025c0e2870703da3adc75882f925fa38bc756840900824a5c3308891085d088672281b31c2600cc9958221113a4c8e47e8861014d4aee0e688bda66a384a361c1cd1c8a22f475986c304be092495d46c3917a3acc72286c3267e3adc32c81cd0696078c0d98e1300664c8c74d836307e6399c3668097044e226c17c89351c5e221c0e281e7027e0d02991c6c326454cee96b8882917b073499d816111794cfe0df878b05c14cee3619331837e1e3c17048bd8d8607340f181bf1c8a340468188bd092a4c747568e130cb600ec995933526614cde47e88d4a66b3914123825d25754cc61a581bf1c8a06cc057885f10b624d44a18887112e07140f3932305c23a6c31a836306ba399c75382210512077c72c532b8126025c7338267257122f636181e3117a09ac74d9323837e391417a932305c14c1e97f8882a5c3391432781b3038a4cac75a48bd8d86078c0df82e10c5a18ec3bc87008d870734722801b0d8622f474d8363266d22f611d81bf1c8a091412f92e08d8703ac9588e4501d638bc01b81cd05b603bc00a834b03c606fc0d98d011a064ccc1b1835d06ce0fcc7338ea70d860be475b88bd1d664bdc44d8935110e07140f383430fbe1f8475893311d6b07b472c48bd84d6198c3d087a70fc217dc2ac85e5263a1b5438246c3851239640fe81dc839b078c1ff9335037e39140d9933b05fe0c2c1868ea71cb222f43618eb10c9e19cc0f681c51106250c44681d1039a012c14482971c3e399c9838eb48d874cec188830f03c606fc6808d0304164cfc75b878b25861f7c32f80eb0f4a0d242fb85a90d86156299fce4505ea0be474d81731c5d4cf617a8eb6890339140d98d011a0610cc2188495252e3ac40f68481000a02bc709533b837e391416f82dd0f1603ac75b82f91c5d4cd699a81e2a66f399c1238e12a66b08ec99a8e9b07e60e4a99ace4504ba384a981c289069e088c1108625000a074a96cc6790c890fae1f582cc919f10fc012483d812e02ba15ac4070a8e105a0f1ce751c8a078c0f48e5903ce0c340df81f72605078e73a81e3107a0d2c18681bf1c8a233c96c81dd03ca08143418eb11d6a193c3a393351cce0d8c1b68e9b1d4e094414282b4a66b06fc72281b3047a09ec3678223113624d444381c5006e494471752d9861a246e0df801505c1233e1a5830d037e18d43c581e51d6e015c70f88cf1cce0d8c99548cf9c8a19640d98279047a0264110889b126a221c48d483d83c60c340df88cf0c6a20f40f248cf837e0c3416f4301837e18cc31d81e5002a0b9215ac30107b2221498482b48d8f06fc009801b03ca18d417241e39cea06fc72c81e304fe1b1c140827d1c3e3ad4753809d25b1078e73a8e450366078c4a18883119e246c999ce450cb23adc3c58e450c8e193c99b8eb0860339140d9838504a20bd475b83011d66195448dc89903890c060df878b060239140d98d011a06198c45e81c52562196c32792511d5a3ac418884090082155494b8430917b391444cc0331c25078e72c8e7503c622621dfc095014d078e45e8897111a06fc72281b305fe078c18581cb0cd6188431286751d4e0004002804b1d6a387c46781c5044a221473389450dba0274452823906960d8c74d83d9056a0efc39e87ff0e65233e72282531c25226672c8e75037e391444c82dd05c2)) (q (ReplayFast.packedGroup 6 0x105a265c5fd0995153629d854c8a9314ec2a446138bf6184a2ffc5ff1005061e300818682ff18040bf41858c020612402c5ff100920062ff8800901317fc40444d18bfa1342267c5fd099d13262fe84c8899b17f4266483f926a20fa42ac93510a921264a288489077251441d48d1928a2342442c945110924364a2891c91bf24c446f456d927a15b247ec93d127523764a388dc9157251c45545c79296171a45bc94b116d22fe45f892891f722fc48c48d7917e235a477c8fd11dd21a647e886890af23f442b48f992862492431c94310c5189e48786269093243431345c791f6171a2b6c8f90ad9001e42480069087210c003483f907e001a9ccc7ad0fe205649cc53e98ce607460da81d08c1b17ec30652e98cbe4ba29f3c111030318040c053e58b36183e2fd860ea7c70db4119863b0462006c17153e18f1603b418782e08aaf16942fa8556900f17fc40353df8f5e497292dc60124b54d860df93609c3f14f470f531f80724c7a383c1b70e0d051e0de814683c70ce40f1530d83764c32950c1bd25414b0e0df92c2a52b1a0c6d75279837a4a52740c1bf24f11ce60de8738885710242154431881210c23c8c5410f2103c62a180f083cb06ec0f24231837a08c20f0c1bb03c1077e0dd81de83bb06ec0ee455d8a7a15722acc53d0ab1124e2068492885b1024216442f881210ba274c60509d1111e2058446847306f411c4233837a08ca11bc1bd046d08d60de823489d7181427544e78c0a139a276c60509d913be30284ee903b181c40e4135826a3a02171c1bf05c50b960df82e485c306fc17042dd837e0b7216fc1bf05bd49460df9250a72f0f0c9cb53478f7e4d1a376c1bb0dd94af60de92bca4cf182493353dd807e12d29edc5b10d6a1faa0c9c60903254f660b0817aa7af03ec09653d5887a162a9e9c43b0a3211fa9e8c015020d4f3e08792538b3617ec097938124a54f3624484b890eb21d4485537382164dca9e5c2f91c554f26070808e90df03ec43753c78c0a10ec2c553c585f2425a9d8c8b910f124b6233858a91b324b446c46938b42019c34993b08c2317ec30853c38c02042c0c0529da53a0f729e0c8c107c14efe49e88d8a77b4e0409453bb8b3e04ba438c871127a23141ef53b1a76204ba9dcc7f10bfe0ebc3da8802a69f4d3c9dbc5630ac249ca9dac7af0f99152e29d854aa7674e941f2486f8f2e21ba9c9c60127254ec62b587cca75f10dc22d492d927a24b29d6c41108a9211e00388fd108d4cce3009332a56b06f495a53ab8cba19129d4c10b02594dde17a909ca4ab18041dd9254a57310ec9bb4e5f9d76392c0f68e5e91c3252c4704131837a4ae2094c1310ac604a29d3c8af11814e9609693a3a6fe23122abc53d0aad340e29e8d02a743242c46583e4a2330a9c1cf83da925f24c449750f5a1ea44641779054a56f1f1495b936c919b0a9c1d383e291432334450539f8a2e49ea95dc60125754e761cd810b27370f7c9589308a56f1fdc1e28167256e4e5a9ccc3b524e717fc939432b8b420caa49cc9390f954cbe2ff932ea72f1824090816703254e3624485e491ab4e343e5432b825a23543e54329865216241955273a4e606029cac5cf0ba20df29c9c18125620f8a9c8c4dd019924e634e89389163056445852c98a7a4b22458c30706b222c445cc94711714c969928306915f252c4575325a64a22ba47bc94b11ee15b29c7c7bf0f8619129c6c2f702594e2e9a483e2a58f14f496353898b8a4cd2465c8cd11954e1e4a888e5926223929c2c7af24c14ade95b837e8c1b165c282860ca6b315042f249098cfa1b02483c5430a7a041a43bc8c11192252c4848877120e4d640c05333a666042c48581811103233444048b3927a22ca9c1c12d2703240c9bfc93d10e14df63dd87b70c894dee2f9936aa5ef252c97b52bba57606029bcc8c11192252c4848877120e06042df8610a6570bac4a588af060d3ade1d1932b2681252675b8948a6ef1cb42735375821e0eb49b953518bf6056430788ff1296042c1d89350a6a74d4c43b53738b3617ec0ac935f03014dc626e8734a6df1fd43f98644a68f15043f9879090ff21fc9a383e0a6db181c3fb83c71039156e29e85f50ab54dae29e855a8aaf106c2ab53698bf2144c24484b4a6cf197437f53658a7a155a9b1c909120d4d8607582dca6bf49dc096535d82164c22048c11f087e162a047c08f001202429adc7f707254d662b18610a6af0aac1f153558e4a1ca4322534f8bfe4d3a9a9c94b11fd4bde2ff92f6a6a321dc0c0534f8c2223fc4a592f790ee252497b486f8b2a14ec437534da4ae4d2e1ef9349920e4d1e48488c8a68b23fc9a1c94b12914d062ff87b50746200a99ec8ff24ad4cd62ff87b50776200a999c59b0c214cbe401932b9292252c46083dea63310ec23f52fd8b2a14ec2f492fca61318041cd815903014bf607d92fca6070b441ac53018a76163c97ec54d11e74a0c92b486f8a9a04b4479894710dd4bde0c0856b10054bbe29e879d0db21912970c90910fd4b464838909127d4aee1ef92b190ee3ade4a588c09cb310dc22b41c58076071270fc5a50bee1562681c5f508361562680c5a1025d2236035888d12862142342c6870d0a162a5efc6dd0e6507360dd8bdf0636162c34381cc97bf06ec0ef83430f764cba491c63b0c7e03bc171491f8c7e) (q (ReplayFast.packedGroup 6 0x42ac7a98253231554fe1309068aa7b3c0486c825b211144e636e8232a0cb07cc8264f139e26419412482471e794196849824f1ddd3c4e89c906504c23c4aa9dd1c7203a0be48455539aa723bbc11e8f26aa73091c1209078a2533c4c894825320c9516e341945aaa6f13342dd860eaa6b03cca8b55338bd6183aa98c5eb0a06183aa97c0c7018a0092a96c6370c7a1cd2a95c62b0e6952f60f287c30d062072a4fc5f726c9340ea4f8610861316942ab8d030f2603cca5e41b9836a06e418454b78b4a52daa94c5a1025952f63d794bcaa4f1e2ca92c6630f41548e3d086670ab1548629686b908fd547e29a95170a655476933951b032624f42f0844309d1546e2c3811f09d254662488024aa2f169468155158daa124aa89c65d042954460af815d00f201cc012550f8b361842a86c6972a1723ec44555098aee161c23e55078886030427455058c761e92a72c08329c9540e9a993e4a8f7184448188fd26fe23529d8d3b106b123d62f488f4a7db51ec20a416382c64fb2a80cb1105a22c4aa7fc69700d653f642b8916a9f7137429954f9890a1332a7bc72d166552863c9832aa70b4e14a509448a6574cac43653fd823e4ff2a7ac5ab0a5611faa79c8fd0f9953c60308478927324e42a4538582224e12a77c15d09261792a50d2e11169061ea508186a6bf04449af93e6a9db1fd440e51339e72091c89954eb84625382a74d2bf10bd539e13692a104e9539635c852d08f55386a7094e729ca44b412e8f10a9cf08f412982511e2d539612282471e555386a70907d1dda092c83154e1a9c23bac12b9068a9c70914124918ea9c3090411f8ef2a9bf08f41298f24824b03a409253d180124f42a6ec00b0036041aa6dc10b26be4f0aa6cc041262d535e2de8610a9ab201c9a2860e88e717b42a6446388e6118c2c554d38cf619e42c554d18b1e16542c88b22a99f0b4455354cd8c12181c1ea543f8bd250faa65c10f025953260758106a98f1e5c2f6943ea5a31f2c968860ea98b168447e937f0f9a15ac09654c38f164942a60c37d24f20de2a5fc22d0c8952f6087832a90e721cc09654bb8f2e2cd2a5cd2e5114952de21d851708fd52d61d08111296717ec1ef54b182c2521270fc423020a387aa57d2d7036d52b62d886b508ed52ae33e81e4a9530ef438694952785529e16b87a691bf164446f54a5813a0092a51c4dd0a695286a1584cea93f4e2447f549d860e22bc436549b881a1792a4cc5e90c1d525e39684e6a92b49c440354938b12064aa48c6e1014608d2a47c8b511664b8492ac94f24a94d3e0ac83b50fe24d3aa46c7ad0f95522e3688644a9132f9ca43c1a71519520e0059482a90b1fdc1be54838bf24b3aa40d2c5082951fe2fc85e4a87b0564a1e547d8bf212d2a3dc8d7111551e6398872f0c8951de332842ea8eb111c2c553f582224fd2a39c70f0ead507ea0f8878a8e318d43d0546fa6c61842a36c7890f4151ae3fb881ca8d3161423f54678876139a08bc077022e513aa32c52709711e463db8790a8c7178425c54618cce10c2a2fc43726094ffe2f4858f09fe10449ff48f591ea1532a2ec4310cca12e2a2dc05703c951661e2881ca8af0b5c3c854558ae6161c0a854538d621912a28c48909dd513e2da833f02a151364728904a89713d49825449875a05649f354478f6e0b7a9c2c3ad27095116207879326c9510e4728951100d510633b8734a87f24e42a6543d876a4f0aa1dc1210f8a0f241965439881e03cc2ac54378ad204baa1ac1d70f8e1a22a19c5a50f3a10849b254318f8a0f2440e542f8ace1f2a9fac15927e950b60268088a857239443e5429825a509e2b587caa84b00fc25b542389161912400c8e1268613242e08800a84317142ff5389819e4d0c92ad38924a9243636586490d2e1bac4868914a83f1a742a4541d807a0222a0dc7f70bc9506631a879ea82f027495a54158f5a17faa09c6d909c6124aa08c43b09d1503e24684b4a81b043c09748498d2a212448a540b8aee064aa04c6630dfd501e24585e4928f048c4a35405a5c20612941d2830a91500e2a588f58d3a240430848df8822152c25088df11e94fbe2f493eea803071c10a53ff8a961a74480860e909b213449953fd823600929fdc59b05a54fe6333842ea7ef122427347a98e1e133a3d1c7a90c5a1e8a9fac7f1075a49ca45ed24f117a0ae29f9c48509954fc6327924ea7df183c480869d26014fb608d80f08b8f1b6439a435586aa171a313c8470c4d4f16330842ea6a323f49a893c5081e1e4c2ae53eb82164f5a9e2c68d0f9d4de606788ff05a54d469df88fd0d1a11542b387cca60b121426453018f2e1532977c041085d4bae25385e4a5c71aec23d52d38cc210aa95cc83f10bd4ab63de87ea81ef00ac07b806b1076214a946c43b08ed49ae01e803f0ab138ce091805380a6162a4a5c42526c9251e08e8024928b010496949438f364bba2fdc5fb26f121de2fd8876927b1824946493b837a49aa49ac59b26a124c62f4930092530bdc9e249258a2e4ae20e2c65b038902463048090923b06f49824897837a225a1f7c1b507dd24660f78e32921f0074975480383e64ab230ac1bd25c5060e3008182839706d40e542d38bf61852112c1b905a5073e0da81ce836f06dc1124227836e089a111c1b7044508a60db8228882b101c20a4417880e) (ReplayFast.packedGroup 6 0x504ab1fc4090c8218bc2fb963eac8b14fc20585b50f72162a46cc06711b1590e90091db05ea42824e4c9c9144a1b9c5245641881210342fc8527096958f62d3949eac7717e4b1e55618bee5582968c5a30bde4d9228dc40d0c7a102c31b851b2c75417e204840b0c6e18bc2d5852b08ee11e404186be9cbf4b4472f81f303f2417ab1fc7a126c958f6204840d0975490691f91a90e8649029f7c59927dd58ee39984e6ac73148c25a55578e6613ba968cebb224607ac86a50eb8bd64b4272dc52d2c55246672890eb1232416c0fa8e5aaaab555caaa563782b258d61da96338bfe58c62b58180ac5f54fc12f955086e30dc42f2562d81f640dab10c6070a7e102c50ec7c52c41284650e84f509fe284250eca1d09f2283aab0c5a92ac158ae204840b010216cc23c54978a3a10342059496a1d7394473b908503d643aaa56c409081652b2b14c5a72c4f17dc2ac56258b4e1562b11c5b50a7e102c3de96218232162a9d7c121066147168e290a305ce47724ffc9fd082227fa46cc4fb275e23643ad40bf817e1244274528d8a2e4a32b08c5ef0ab1514e2aa8430a6671a9ca294db98b7a17149994d6dac2235b4128825f1b7135b66aa82591ad9587eb038cecac3b181430495f38012002c06849dd93ba277c3224df1852637c2695d5f31a3e343412f8d2aac374a2c23b55ef837e06f41c048038dc619120dac1b5100533b667695eeac3318cc11a56178bae175430386092c120df2b0ad50b0d2925261f18949100d584e2fd83e2ac2337a46d382551ac10d561aa8dcc9bdf4e8492b4d219ac615fc2c085830ae237bc6904d979b2e34441248d2a9b2f091c1308d96ac1f34346a8824f1ad958366d1825b1ba9582e06c80ccac130c4c1e956078cfa077ab01d6031a2a347c1288d0cac07580c6aa82571ac158160098234ac07094c12e8da6ac0319f418981deabff05649e155fd8c0e180c41895fb8d6e20caafcc4f92add57ceaf9826104ba37a2afbc06b2beb215c44455f39ac2098c6b64def84c237baa5cc241297135a641888330efe1faa683c6070c061de44194ced99da341c0fa8d6899db07dc67655f1806a0efaaf7cd5519ea07e46da55cbab962deaaf6c3b5187935e66d18d7903d2357262dc6092b82316c1de83b316d5316e303860916f60ec462d4ced83f633b2af5c70b185557a634181dea95f1b3c14694aeabc3015c0ee55c1ab825782af3c3bd18b5579636586eaabc70ea41dd8bfcabc3181c30495e1181e0ea45aa55e18c0e18241cd839d16bd577e01e808a9ba337446ae8da303ce07a40fa8d791aee33e26cdc05103c135f602881dc9aef01446a6c67d03c134ce6998d771a9a07dc6be4d7783e207a46b44d339aaa36d40f68d76969f011c0344b438c122d3c5a18b4107762e8a5a7c6070c122d3c6998bb09a732d0c5a78d33876e2ee25a1c3bd07722d0a148c2911a660a6c6cd429185220a3c69c55dda5fe56ca9fac7b527e9372e3ec879e8a5f112429743559b96368a1a9c35306a9576e1d483a3073a2d82991d3231111576630386031065575e0f080190c8957562f4934eaba70eec1d78b6aaba3181c3048c0516ae0ed460b55cf87a20cb2ae6c0492b59572e1d68c5aab931fac41855c783fe0144ae2c68303c1570e303860907a157063038609074e0e941cc8b6eab7f01240e855bd88a61a5aaddc6050c0e1cda6e5c3d91b9556e636781b6ab6f1d1cadac66d0d2d56ce02582992b5956c614695acab5f014401255ad8cea073aad5c607154156a639e957aab4f1bcc32255a5813a1ce2a4cc58f29312efe5e18bc109ea2efaad1c1cf0d2e568647d8894ab3f1814303873d0e6d5676341930cab371814304809d00ae03426e8cdd11b4607dc6ae4305a14a47f40fb918486070c142b58302ab3307dc0fc8e6cab2f16c42da808cab2b00d420a92c50151564e016924eab231b5c1338146ab1f1954ac4958da5821baaac5c66d2b1552e604b94b8ab17193ca869588a6e31b44341876126e15626019924eab0f10bc01f821aa9731b3c13d82b7297206da451c04b0ce609fc15b88a3039d561646b8858a03b561480e82f32115561617482e71ff1560e38c8804ab0310dc27c84ca899b1c3c27e84cca37f40bc84e82ed237d55fe85082ed238555f6076831f05c155ee36886fcaaf31cac22084e6aaef17d424485110dea55d621284b2818b0314940557388e2198401f8430aae3165c27c860eaadf165c16948018b2e10dc27c871905a6200447f556d80ae52f2ab5c55f0ad2183c9a98180aad317e40bd495192a2254c47293630992157c30755679e5641f4130918eaacb09d41195563807e1984238842eaac3040c2ac555f847209b2aaed09f1d1e07ac8815065925e2412653c44d194d394672881f703e207ec71a4e51a0ca07e40f68e50a0cb419471c555ba112097479c4f339e6642b47aa825323193cceaad8f3304a23beaaadc25d04ae4212aacc03d0119555eaab90ab048e3d4aaabc24b048a3be2aaad14b1e3a0974837555381d60b92a9fd5532a7e3c5c1248ef2aa7f093ca9f55539eae42bc123914eaaa35544125825d20e5554679082451df94b462cc850325a1553e0f681f120f955360c4809b0191552e09e8086aa93005c00c938eaa8f05b42f2554583da07c483f4ee3806e00ec0198ee2aa87141427f8a20aa83)))) (q (q (ReplayFast.packedGroup 6 0x1b842495717a51e1792a13c8fd284d2c361d28b0ca3375c5cb8897290f92466c1a2919b2e5e17cc41281a902c2042cb9883a505560f8c462937f2a5203ccb9984952e6e1c0c1659180a337466c0d48a9ea3370f14b9785f3104a06a40b0810b074a0aac1f188c526fe54a4079919b2e670e440bd519b892a1c0cb9982cb23355cde373932517c55cd6187858aae671b9c5465731a64a2a3a9bdc5a326f55cbe412972d83522bc2b94d7292e215cae23b88cf8816233ab94c8d52e4f06a457b5725855e0e341f25723874a0a941f15721874a2a82b8fc173258d5c763d6935eae37199432e8476ae33082c1a4544590ba214a3e7c8fd277e1f3ca228454ae2f5c44b3d81a915695bf62d087ad07525bf260bc3b1182d5c460d48ac4ae0f20342f252a5a54a24eab81c65d0d795b7e0da8049111930be42b806a97af2f5c61782b117592f5e15382ab17ad531e2e79706a93b0ea4b8853df8f862072995c5e102f53b3e7678b36a64b0e84085970f264a0f7a767cecf26565c0a992c7af02164c9417b82eb293a54a2992c7af02164f7c99296dea65705847eb94c702165c5466b8c4f0bee1ebcb8783df070a05ec079932b2a515c561d283a117fd3b3e7678b36ae2711143444ecfad7a1f247678836ae230e9461a4ecf9fae5c0c46a94c702c25c4466b8ce31866181c1e287c50fee51ac3af876b0e5a334405c8eceae230e946194fd7ad7a3272767c4952c923f5c7ea849b1d9d4cae99596deae1f1ebc2d088c1118a22bc47e937f060e4f7c178812cae1b146493d568389ee02e4b41570b8e725bd4456c15f0bc921ce43988acae075af4b8156c38e5a5b0ab84c6310c861e82b83c5e302f55c161d88c12a8e318a4a3856f3928e5bca80ed01d212e46ec1769028ae072cdc637967b19395b9e31496e6aaaf18dc205863d081a555ab80c2ed239d4c961749324adff0134064548fa91e0eec18356fd8f9624dc067934328424f0ab7dc0eb05c55af60d596bcadf307740ef805b0d0958462d1937b27f25842b7bc1e100b60cb2b7ac0a304715bce21f932cade306f413656ef85ce4292b60c1bf05aa4bb29e2d6cb2d8111a623493c4addb05843fb837eadd7199436a86fcadd31b5c37e56e78c661bf2b72c6d704715b8e2ba857706595b863c487fcadbf042c19556dd8c5618ec3d056db809a021ab6cd1f9214207e474856d7a3be0bcc85256d586520cc408e82e2ada746048fc874723fd5b461099693043555feabf9032ad9f0c8418f858aad9b15c42f256cb8cc619942ae56858c5a18ec37e553389ea54ca99ac3bb266921be43796bd2d5616640799684ad93240c9bf93a8ad8f08ac1bf56c58ad2134210cc1d704315b0e28e84eaa4ab21ec92a56c1a59210bc2ae56bf8bee1792437c86f2d7b069c57756bb8c0a10ec99656b98bee548ea9192c6ad6b13fc52d486fad6a21bcb55c1a714c94f662cc85eb2d5521be0d396a92d1223fc067886f104e4f6457b943d15694f662fb93d8ad6f0ec4aff53d9871e4f62b5ac1a714e95a863e086432d415ace20794e490df042c4378ae8ad6324d455056af8de2191225ec57509795ab627a8c92ad571e5c94154298b32184448188fd26fe50a2b54d69119415a9e33294d8817f10ec05f56a58f5e1f2ab51c05101154a0e27f84112506183ab50c43b278e02fc4a3569f89d613bc21d8536ad3b198cb4dd57b29da1bf2b4cc6070fee4a941bf569780fe010ab4ac53709cd5a4e02881e4ad23069c578568f89fe2b3ab46c5a92ca95a2e1c5821f06b517fe6dc85fead1317aca8756878b365a162f593a927034e04a8755e385562a7a620c3a107363102aedd5db2bc62dba426c70f2d0621343ab54c7a98e15ac437494985561eb438683a712915a0e38794f8ad03002400580c8acff16ac28a9318acfb50ac26553a7a74e0c1ab3dc3872739235608587ad07522354b39c0cf268659ca9afc3a9257617149975335821e04b49af886d0b8a4d0c99a567982b20e6c9c9567785c60cca46ac8c111aa0f7a437c5ed10dd59d607f8105004923562d0893710da2352b39c3a9282a17149e156718c3e485ab37c39b24ef042caff92771a0159b6067934303061714a0a566b8dce31cab34c6a30d5e4dbaa71d08729c644c2b33c797192d5996205853f0b1553be00d854329dd598e3738756acc355842d493f92ca9044e08980f09dcf3b9c76b82551db9597e0df81bb065d59762bd854105c60cbab2dc43f00bd578e1cd95e2acb311fc23c8ae18cc24c5a038c50309ee2b82037c06f000201c2b2bc9b11366009249cc59d0bda10443cb8938acab040c96355058c565412b29c519282159463e287bf05c1531e2d080fb298d578e1cb839d16d1575e0dd95d6ab1f0984ac748a383e2228aa09c5cd2825574e1d195d2aba30ef4af14c5b98b6574297dc65f25f5552e01e954aa9c708f4a7153b58b424ed2a32c5f928c950362d0940cac8b181cb2254538cce514a062c491018958de04e8230924b17e4a0748f18c0e24920e2c1b30389153607d859b0bd2153447880cf27851e363c6863b0c6a1cd43c7881cac23168cb08494d8fe20e74a0a48bb86b222ec45c92e1129a58dab27c87f0305546627684eb08865462b26c60d0a0a2414497875aa65b14f4996564b89f210dc26444df89be1cd2b24c53d0bee591e2f29413813e) (q (ReplayFast.packedGroup 6 0xe14260974913ce311c9c684f9189113065038c83271a13e464a444b821652840b085f90c0205ec07993a929b621b44278395019e23dc4a097a702fe1f349c684c1089632b23e5c10b02c252842fc85991206242c47e937f11964ea4079817b070a1f2c52f83de8f9704bc3e687cb024e1f241a28c8308a60be484e48018b324ea49bf890324ae325c9928c4c8783069c0d18a65034e0f040d188010c160f5c0be873d10de2b7256fc6b908ed2ac6a148c4c9003069c1e08ab1285e05842fc810b0f5a25dc4bd8adf271a2b9ca508ad310022a7aa17c10b0ffe50f29c6c53d0c0a122428895792e2d4b26302938c8ab3109c2ac50eb83462992558c1a715ee209c1e04aaf81722b9a1e0c3c12d212a5e244850d2f110f061e081a32d550f060d383c115be2abc1c785f7021616643058ab10f5a4b249a8942f152e14dc56485eb0a0651ec20091d6952f16648758a96a85f042c0d394a115294b263d685992f2652a4bd689529563069c57b4aafa85e17dc08585990f5a4e649a88aaf29422ac4875d7cd21d6240c3c9937f2ea64b22a50d5170aae03cca50542f8bee042c2cc8ab726a22b54a178ab10bd6140cb58542faa2e03cc9d497c510da0ec4067942ea6a3166434697c90a0a240ca62935095bf069ca148ae895632ac49cc8adeaed749f435e543d956a4e6457b542f954250f454851e191a224521e0d7f1071e0f04a5882cf0346069c5328af10216478455487af2ed62b74a1797ccaed7069c0d18a650f5e042c2cc97f5285f23fc4578307076e2a7a8f0c1a3034e29940b0838f0fee0f041bf860728b2100420187090dba50a4574853d0bee5a642f2942f15ba5924249850309aa2a7c8f08fbf050645f2a17c48328522ba42fb85992fea122447f890315ce238447e976b09fa13243c9942eafe3068c0d38a65034e2bc4bf88ab515ba17ac2818935153d5fc6bf881a70b325fccbfa576ba6fe1664a1493a915d203cc2ab976b15a55fd692b82d32f922ba427884fd15a62b9c2449788afe7056447f80cf27860ec454f57f1834e2ad2bf7d3dd02f55fb6a128088afd712242869466afd312243989358afcf1814abc9358af9f177c25c85210bc6177cbe7817aae2f55dcb8b53598c8a4a3c9ac57e58b7e183abc4c5f92f114f9647f93e4afc705640c1817f0762042c585553790fa033c47288ff2a6d54d6a9a93a8a6574cac25a57e185aa03c2649c50519255f7e75890cb03d6447abeec68d2c995f6e27e8c7aa88711042c553058e16510c98257d9808211e2b56c5032d595f5e9a39354afab228448554298bd203ec3cb942898f314142818c78992713e464957d38cca4c5abe8c1612bdd51663e29458af9f12eca29c04128a55f36b448eceaf9723249b1956eaf931414169577f871a3ada49fc9372efe24fabe3c8ff2add5f16a6d93a90b7e4e02be1c38d07bd5f0645f8894af7f15649fc936aa9e705641cd94f2af7b10dcab788ff11c2512abddd46f119153ce1c39263257653cc46257b38b325ecabdcc11107420612bdbd7252f6b4d2492b57b391822324bbfd34326c65dfabd8c1bf03760cca5fdc3a117f55ebe15383e298830ea462057ad8b7e51babd5d0650eb15ea60f795ccaebb242c465974ca4b716641d094b52eba0bac92d468f8d1e0ac43ac57a7837e06f41bc57a5874a4d5a46dc8db1209506e246816b28355e8e37c82c104e95e8633086beaf3f1f141e2946b06664a541c1579d8cca198c9b2579b89725e6633286feaf2f033cbcad5ff07623052642cc85077a3042bc9c7ad077a17faa7cc4f5017253e2666c7c5078a4d54a354c69a6de1792630c6330dfd317662e850509f231a262ecc5d09fa3182655ccab0a0a13e46664cab995e13f46555791a71e162a9eec5f90bc24f74942578f8c7e1bfa3d4c4370f515e362fc85e1250a109c25a578b8a465e2620d84b48867016421957878efe20dabc2c10b02222c42bc1c29304515e065748ad308222b72bbfd4d728295df615282ad175d5176a2e84b4aef72a7c1558af0aef30a9454f5777854e0ab45f04bdb97b65dd615582b1175d2f6e61b82a717b55dce63982ab18195dc61528b0aaedf149c25b46eba59a1baa5fdc3a517f55db6244851309715dae2829350a98b03cca62576980ae0322badc87f0301517e279945eace716641d487ad021659cc6dc88ff2eb649cabb3c41b2ac15d962bc85e4aec7106c2d29761919e01d423c575f8836545c49296f39c3e5bccb3a525b8f5e044418388b526c64b8492d575dad4a24dc49f80cf26c6496e92d975b8b7e1842bacc3932eaf1be425c476b8ed620da52fc3a50742300252dca5b09f6297abaac5bf25755d4e07993a8a9e715aca795751874a3032ba7c2b107c95d361cd9262a7e713d49f9574b8ebe51aaba4c59929695cee3969740abdb0eecaf64ecfae760694767572fae5e1792ba3c76d05995d162fb810302f55d0e3e393d48ed720c43b597418f8a0f14a35573bae762bbab9fc665085524e63d78938ae7b046419b8150ae770684767565988761464b2c57398232021419b9286ad7b1e5c66b56558b5259543c9942782b20e6c1c394270ac64aeaa13c39b02b20e1c93192bb284e2312767d6bd2e723b3a420c84110bd5ce68cd973783522992b98c38502224d7a94fd29f0f952c361d48b0cae5f1fdcb4c837f2e53) (ReplayFast.packedGroup 6 0x306cbe688ff1206033c470937f1a020184a148c69270a039c2fb80b3185a512e1d2818498d32f84a7c8bee98372fb4a1493850bee330a604c10b04765c8c6138c2b0bd65f34a14838d09ea5ef447f8c2d07ca494c60d88e12eee01842d2944b175e10d4a904ab18216496c2cc8a5f18022ac42fd85f72e464e145f14c07ace6042c2cc8c3b074a50a42fd8cdd2e4617dc9c28bf897cb23ac0d082d5078216643e4844b11fe240c06788af11c24d0c47e937f191e2c7c60a810b2f263294b5b8c5927522f9462187af2d4a0edc178830697cb1fdc3059459106e1c2439694f9192927161d88c3c91d70b541e085990c1605f40d88ac5153e2b741d285eb0c22242c46597af150e5d7492d8ab507be2aa40b083852e725d1456993d915d11a863c9968d2ccd180635086448b6f0e841f1444b8c2217ac64742d591d6068430094c50f8a181c22585f9078216643e4860b05aa03cc0b9816d17ca10a40ac839b29b65d744c98b0b132a184492b82d32e9a16f44e284f111825d7c45b85b72d165fdc5834be5af2a20da214c59916265d44be242d591d60684a62844b07820b54214975d24ae16dca8b89c5acf62cd22dbc5992cf653cc59c868d164d10a61a585f9138a05ec1c297f5273a2ccc585974d0172230406797e285ab23aca62844b0bf20f0416a85df0bc61fdc0bd83852caa16dc214925718d516de2cc951708520b4c639850518c510a648588cb2ea20f7a16ac3c10f92182c41b88eb0342531422586010bf20f042cc85272c822f941c2816f05aa184492b82d30b7e31a408592bb074a3034b9e8c2c85ab2f9429387c90c16240434e8c070f460b541c986f9096e103cbc68c6a85ab590429387c50c0e17e41e29459270a515c3b6875f28ca12dc2ec848d254a0e0c0df82d5199a107421485b7128e0094719858b25f2039a603cbe5070a590429386070bf214f4a8b85e509061224b9e839305822c4c48588cb12064dfc47f88e10b32042c09783df00c20e940738c07181202ccac0573d8a7a181c2fc83c528b24e143af92a5096e0e0c21281bf05ae33325f2c5270f8a17e40bd815302c25cf4bfb839517ca3034152838d1626042cbad56558a4e5d62992c48d014923ae22588eb02fa182c1e081b12eba495cb2a8ae891d705f430583c10362531430085990f924c9455a88370c16058447581732f2b5fccbf848eb8bf20b4c27887c5078a51ac3af84b90bb21c943fb81610c0e05ec9c288eb07060b5cbca9398a64b182c1e087c9264a20da9f7d30118d54c9648588cb0c0205f430583c10362531422585f9264a03cc081817302da5eb4bf997f709e24fbc63557f78df212e424596f504e55fce37c87c5078a51ac3b68274af5b1f24bd697f18f8a181c2fc83c50fee1daca35837f0ebe4a942ec84b8a64b242c465817d0c160f040d894c5089618042fc97f102f60e1499283912fe62a42bfac4890a225d62992c5f902f60e1448588cb12021a743e286070f92182c1c983c50fee1daca35875f097212dc2ec848d081e24ec1c182d72f2a4c94bf9c3a507bd4c962cc932518595fc60b08ab4af5b2a44b918be4af2b16a4b5c578d8b324c92b61c3892f29526e29f949aacf3545c5935577821659e2a83cb3301722c2a634c9930c0e2cd4a83853d091255dcabc8c68aa0f2cd4599951709f22c9a4e2d6410a4e0e6c2cc85e128ca1be4b6180cf118223fc169950724ae2712a83c38907bd27162f08bf1138a545cbc68beb2a0e13e45f756c382b257fc0c18b0b016602e4b618b32af2b0a941f0575382a61f2ab9ec5e10bc651943af881ca943068457b5399a4ae2ba29a8d76715a54c963cb85488b73264c9c68b3288970f04a9a844b0b324d4492b8601078216e464b87c50c0e0b4c2788a09140e3284baf93248b7305f430583c103621804225859926a20b4c92b8c972c821f1430384f10a7a281cbaf8c8309f232549b484892af255dca83842728ca4dbc942931c88970f04a9a93510782112c2cc8ca519421eb4be494a0889705f430583c1036216649a886110b7216fc16992570bf25904225817302de2c7c64b8ca50216545c9cc84c118b1112eb208599163e325c652810b0f5a4e642258c58ad235a4455c57338d021cd2b8bc4bb096e122429a56b189f22af2b55c38b18b101de03b973cad231414560553583422b12a17c6670975044e16a8112a6a34d440d083c115894d4630083c10c1605f40d894c52a6a240c9bf88fd11fe238406785f90b32282458f8a072852042c3498c97025e4d445e3806119420b0c293942f01ce316405981610fee51640bf938d0e12170cb258c94aa6b0f04481937f0b32320c58f94292a6a325aa62c3c129531f243058830a943320c58f94290216528464b547b850e0612a1ec48909d550bebca8b1ea64b5f2464153018bd24c02300c3c10c024c929c2c1612e654c963058c498f9220da5fdc10b2a5115262f4854892830e6c5fd486f89125d9427746018782180443781a11622496c58f486f87822b14427d25b155118061e0860b02fa049c0d88601109e4c94b3d8c3e909f310c9c28c588c035904293810b0bf216640b086010f5e310c52f88018bf65f141ef87cd81e61f2e1c2817a8c0305842fc85990c02200455880f302f60e14a5a9429192d18060b0810b0bf21664a5087cb0c220b4c2df85b90896))) (q (ReplayFast.packedGroup 6 0x2a32626d57115a530269c48aa89807310c64184c127125f1a47ac0f311ea152c3c9840f0fd61df43b884b68f9b05841c895688b730e841d28c028ab710f423b44cd85aa16e4266855b166a495c48588cb0f9a5cac59c8801af4a2c2a3e6d383163d16e62ad972b0bf2058426687f70c0e526c085859b2e7a069c2dc83c528b21f3407981732bde52c41bf80eb05ae1b74083803d00824da4096937f1206495c16984f1195612dc23d865d0cee19123e6c7f728b2166c2fc93852d821f34400925705a6336427e8cce9003166c481890b26fe232c9d480fb19b25c945f847cd821630246509745192916e62cd810b02c2200407985b90f9a04b49bf890324ae31322dcc10b0b7120060858161270a16e43e68c4d17c65edc62845b98b36325ca7c8c088ab75cac2fc8161099a1fdc303949b05aa182c29e85e509061234245848910024e0c2dc87c5078a5164384855b02e657bcb798b3916662c9cb258597289a5f222dcc2d5099a5cac400938302fa182c0d88b1f1676169cb3c87f70bf20584303853d0bca122459c8b3316225e142dc83a10b2e324c585567982c217e40bd9679070a2c44b36c59729694e0e4118b3a900313343fb85f902c2181c29e85e50912122c246972b2936182cb9e81a727061f3440083952e9a1f14a2c855b02e60414af794b106fe251c16b9295066220dc2d387dd26ca162c21286810c89156e0b085f9270a20dc2ad96250f3a1e6c3ee84272cd95d362cd87f70bf20584303853d0bca1224ba6817329621e34928574d8bf24e14a8b8be3188e3144b9293492f914e0eb9e81a70b36042c26687f70bf20584303853d0bca1224b95974d01e6166c6508c9509fa4e0c169574d8fee17e40b086070a7a179424495171942325464197c92e8b23fc0bf8c14ae7b133416a860b02fa06c44118af2ae5713342fc82d5104e5cac40f8b3aae575cac0b08801074a207c61c572b903e328ab60c5f90a264da4244872f2f3559b6b6092b5070558c60679343100a201c2e296308b7303fc0828993132a2c9c291841b124a5d84b3a44cd899a16e41eb95808b731334b368b3f099a59b42dc8b350b1e13340be860b07ae06c4b3685b90bf25cac0798b3524ae240434e85e90752149cb91854b081e12dc37c973cae570ea40b0817b270a0e145838b350b1e5c8cbb883e08b7313341d4817d0c160f5c0d885272cda17e416a85b902e6041407f8b3b1326169cba28597164e1ad4bc5841b091a5caaba2c3a92e465e8cb9ed7c3160d5c8e1d488c1119217ec9a193632d93535c2b245b9ac8205842fc817b2a2e0e142dc8b270b2e13e4b59d34b05a55a2e19c87eaacdb17e40b0880107520e9461d48018b36042c40044cd899a59b458f564d8d225932b39c25b1de559b60d384cd14c94fbe16a8b3a899b4fbc26681a72b03182c41954f385aa328a266d4f327de1334ac05655a666086aac0c0f30b365b249cc44cd82e603cc2cd810b0bf2041407f95210b4e04b4be2937f072a240cbd382d309e21334bc494330836155c206848d09161e6c32288cf0d4a11daa90c2d515e553e607d9382a9e74fbc30594f3034e20caa7bc6630f4d1336569850515e105fe47080cf017205fc2e184cca9e717e40b0817d0c1606c41c7817aa9530b5cb6053ef821605842fc94f3034e149cb208a07194a30541de8db927de52a464a54f385aa182c0be81b110562bcaa6dc5430a820b82a62c6070fee526c25c84b50cca4d623e6d4050f9a166c1d097c4a89702e4a2553efa7de560aa54d369091224fcbf3866528c950162cd94b4a7df254c05c94049a0321b49bf80cf12063402265d44d09954f6622084e8992713f405c870f2a6e06125e0cba701722f02640d3d9192632029ecc5052fb54c062f48cdaa5c30ef43868db9100a254c939d36325c23406a8785bf278531a62cd810b07761ed46818db90b7e49ca60dc7b524e5156e2d3855a9813495c64b4c078fb2086a5f2c3bd2b0524fe3fd87270d4123ae00c801f08160324274484f82160612350c60509121444bb293f6878302141e046018b3224fa239c5870661112e05a87150c4d02fe28c80be88531ab430043c18b6654240a842d585aa166447580f308e60f04214810317ca240434e975d27dd10a62cc84290c2217ac6038b2c88535d7421443c191d603cc16a83c1089511ce47580f305aa0f042cc87c90c1611cc35081a10206213c5f288ff1202238434e94a90fee516441b87090e5a4c046618c2d29f2333a5f2c61124ae17ac6614ab18f2e2ba2350c5990f92182c92d86a1165a2c442f5861111fe242c47088cb15622cfc3fb87c5078a20743848837161653e4a7b4ab1a6861eb41d4966d100e0f8c1438b0a8d43166408595292f8a4dfc1d2890318d111ce079844b8b32112c647890112061a749bf8ab1163e040c3508473192d2ac62cc93a891d70b542cc88eb03422f945588c09165a2c4c2f5975d0c21302660397cd11fe242cbae80cf119650a46358c0d0bee0e949e1975307bd301eb3d8c6495632f9447581a105aa0f042cc8ab1165a2c2c2f583a50c222404485869d11965e94b9197af16722c1c58293850bee2cd4a5d93d90a925acc5934ab18b321f24305810b180e1fdc558876b28b220dc384876d0e5a306c60488c90bf64d8c1d28c69ad12309a60dcc070fee2ac4a2c87090216) (q (ReplayFast.packedGroup 6 0x1144733582188a24302926c02f24994f7e0ef95e927bd5fa638697e92f49607e16a8eceb03b197437e581b8c0a17e443755fbabf61faac0cd4db24a21e3c2f256c387325b0a9ded3bd0c21605e40785e4a5b7005c00e80ca8d9b0e1c5b640af8d9a025c05792db036d60562a082e2b027027c0654b61973a1e5c5ca42e58c760b924a0c94130262d841cc8b52b0270e5c1cf8b54a58b4b140574a1d8c0e2872c08c24f20c531863148c6095632ac45795667acce328a5fecc0516ae0eb45fe57338b161b64b99580f823204541e5580d8f060b2ac05c59f29955ecebd983e0adaf19e4a6992970862169c36248998d821afc3de8898a4b35b5c92c92150e7e485ab6bd219243a1d2c90f5029a05224a4b6b580985ea422ac03c2eb238d601684b82ef23755b1e01293272d8d1c9e3939466b00717649e3560b831e582a8f0d1e10d3104e60a681390b155ffe0a197fea60f00b4adf9307249d60060b0836b25495ffe01e820901aa5b6a0e6c1cd2df15ff632a82612b110cd619a87bd06595fee08c832caff3140c30957f78c5219f43d387ea91771fc40ac83b51175254638c848512a2560abfad7bb07c151be2b0946ea697166c9a58610afe70e741ef5399a7424e62bf8c56709a15fa6b1888c0afcb501c32257e380ba0782bedc39f07b64ac4bb157cd85560e641f057c78a8251e2be1c33f03a54e6e1c3939aae472304b918877268650862b09420af6f165c282875b12664d8cbe453b7a76e4d4447f56b38b365acabd6c1332f3f03a40835493a53e0f8c2b593a4a7cf524c40e53c1875258c49e0487f90fe4f9abcdc6f50c895e6693597beaf2b58d43e2959d0665473640a8736a12b19f498648038a7e15042ec85db100540ee3308430a04f125c2278414a00f1d042618506839b0c640e64ffb8026002c0454ff79fee473480f82f505ce409a7fbcff71ff642cc178908c9ff70ba417b90949fef3fdc7fd82eb200d407e8e6901f05de40ea8e6c2f905e60bb48e6579389862b5aaa8c0130016021aa9fd53f2aa2098c1268eeaaf1b1d04af255f5805e57d4035578b817a21a444e5789824258d42f18192aec702e40888184acfb148c70f95170836249407f97632ce955ae0ad8192a99f02e41d281832ad659f2a47c7b5291d0f9e1f383449567533c55957858b6216b429b577f95360ac45495777802a006c065530589ee4c12bb2c09d04d957d6afa81c4ac3f587cb7c5585ab0a1052babc78b05bd14462fc84890a225d5abb0c0472ebb00a4035572f8c9219cc229874b0d2d5bbe1048149010d59ce04e8238aadb0134044800b0195559eab39672a97b1fdc303972e88b7158c2b4845aa3bf52f4ab6811f0325471e8e396ef23bd4d16304815b29352536ba9934512995d4e2cc82d2ae9b139c275844301915d1695a801303c15cf601880a6ae5707dcac44fff809609fc0e74ee39dc63ffc76b80391ded3ffe01880351ffd5bde83d909f03e24142b7acff905e24292ab3d6f52ace09441298f56aacf5bd479a825d2acd5bd612f826104aa3caab39d6f52ce63bb41319566ace70964b3956f5a10e3bf412b90aea8eb1a14a3a56f387ee1f741a456eb8dbe08ca264c92b126623849b1861305a616ec2af84c8ad8314f42a087a6acf30e7c9ab56358f8a20729c3c30d042920260c281830ad215ac2e185c509a24e1c40455f988a21052af1c36d0e71576e16e82df002a18d40f25029a05240dc17a8ff8ab831b5c0a35581865218d43e096f6aa6f048c196551b82b20e6c0c14c4d87523132a78c1190f7a0cecb2f53b782b21fc49db82d2989b4d0c0678c4ca94f06140c185632fc951660098238a8af21f4a9b88e50abe133a4a5c79d0b4e252a9bcd3792bfd1006200834498833104aed54138bc2504a089c169022515262c78548a89b1f04a2b52fb89525baa62dd5c118b51b863b292fa8d8f1b84b7a4301863a0db43638301047150fe08d951a8b27164ca1f5389af3212d2095c41b1c3e545c2d2892501e603fc46794f102554e0e3c587a6a6a305649a180cf0fe258d2649c6072fd1306e3418bde899b044460d44c1813a5da20bfc4cd034606840b085f905aa13043fb938315e62b14578817f259214f457492571216232c0c3d7a5153d05fe57895e312ee1ee42da85f902c2181c3fb949b15ce13f40c38709192624140bf892f15521d6408c83c506765e7c34583310fd61a0c4a1952b294d324e92b956f26a22ba20bfc11111fe05fc54f418789fa1fdca2c946b15520e540888a9f192605fc05c870f0abe23fc0c385bf0c254e0e26084cd03420b5497bc81f15e5396639686a098130b5456144c1899a068c26095809807080416648f58df212ea260c4cd0346068430588311806130457b46ab8d561faa260c4cd0342068c2609399099a06840d184c106761ef42da890112161a744658e5907522ba42c785e911ea1f346044e59899a068ca9a44c186761ef408c965f0b6a05842fc956102065d9c204840f0f9a05449c6806115ce1304afc8ad298a70ea497b44c19206242c9df88cb09820ea4604ca8d071a5de41f044c1990613042cb8e589807300c6048af6989b060c0c285c50ac9302660488ff2731300e0b085f92ac2040cbb384090f9a31346018ae712ee4e32626cca5197a2fe4629838d2cd9300e6018c0911fe31342de8aa92efe) (ReplayFast.packedGroup 6 0x16ac17e85290e75261e2d98a1c92d70674527483f873a20fa1a8c965033a20dc1a88965835225ea1a8ca1912d60d4451485eb090a13e41f8819d12f625944c3899d832e26ba4c3c159299e276a4b2c197303e26ca4b1c1212ad50d464c3896d12d6261c51484f90b2e0fc41a8896305a6242c46596c312c9261eb208a2492d725ac8528a1e92d706744b78a3711eb3b3c0cb89aa8e77021c23c43f192d60fc40d48a0087e306740cb89a505aa28121f4c5a52c7d0f561e4978886a317e4204840d11e90bf6204840b0b5614a456f42bf8b1e4a0a0ced261033a44bc411897e84f32fdca9d82ef2de9068e204840d0bf258e20cec2fd033a25ac0d181971349087e47f95328347068c17e819d130e40dc13c8a00833b067410f8199133d087e10f819d206e275c13cc3b502b2166c9e180cf110223fc4aa8a29180e30d4169421f833a068c4c1419d92f61ffc31b863d0e760d2c00f823914521c641d98019033a03441ea821f1fb23e941f483ed1fa63ecc1a882771f6e0c747d0421f8c7a0d2c00f82390172087c1f89156843f087c1458279133a0afc8ce90ed07d20c748c8835122e50f5631e801f047218dc00c81e507aa3f6488b828b22ad4b06b17953e97e32fc483f906b04823bd295cd1c7301260120d1c1a324c149fe206853f24db05c49785261a25e0bf44b5512f85fa069c504503785fa06ac0d4896a85fb40dc17e912f03522572897c1a5206f40dc51f50a5ac8225ba81bd037136642948978a532c8a042498480cf11fe495c2049561146544be1cd8a29276e13f461acc351491429617e8994a06f0bf485290371329429630482fd069618f43208a53132a1ff4b1189e92772254c9b190a50bce4d12852ca292ae2286430984f109fa30d4b158af0a06f0454b224c35945213e427894ad1431254629694ac85fb28a417e834b0c7a1904b3d8c350fe20e744d987fd268a17cc2fc8a3f144a25444ef4c7189f20b4a61ac2fd14a5301e3f8870b10092fe61cc899e85fb0bf4b3d89b285fb0bf44f48bf58792007c00c812117f10bf61cb819b05fa28fc1c3934c85fb0bf4519487385a20e5c8de42fd8c0e1ee42d3966502122fd460380f30812066cb1e8793147e27a417e859b10e5301e204962697f3065c065956a97ef54ec81b82ed21492fd630481212cc92fce2ed85d50b151ba636586550dd24b04ac94bf197e2094c123912e97e33cb411e8f1897df3bc478a82491e911c8e61a839918e11c8639086250e452fb637b96ae97d722fc44f48358f7a1f1441a486b8d9621aa5f1d2f326cd00e6325845100712f863c5975725865b54011926c96a3063cb7f4b078e061b4437f86290cca4da439a4a8d9e523bc411e8f14938f530411a863b05c122d63c682e091670844a55821a907f166c1ef88c1118a23249a1937f26c65b240964797a772253c45983af0f6a1e5a251c47f08f6107c46740639c6649ac043402b8056018c5f9402b894620fc583948717ce22d40158bf517c2166c08583a50bf65e9245acbf730a222d23cbc10f24c1164e3cb87af0b25270ec1e933c916b0b545a8483f83422a32015c81f0055128ec288b50867b043c2cd82d32d66060647f8903115e4dfc18382e9299500ae5f08bf900c62fcc1d3985100562d42031c1a9151900ae2cd97c501f62fc42fb80f501e661acb12840f067a00ac5d094890b36042c680812f00c217ec1f182a3180d00ae2cd810b1a0204bcbe2802b01e617ec4e389c300ce018c5468beb2a2e2fb42f5968911fe240406788dd030206142e18157107620fc0d3886510be2f9c05383e309460a9c27a80bc867b166cbe280fb17e2169c0858d01025e018407a802b01e649cc45a85fb138e270c3ef833d1742019c0318a8d17d6545c9e98bed17de17acb4484f511fe240406788dd030249fc0ab92b9014d0cf619e833917ce2f8c1ef83e305d20a8ca008302b0d703cc07d8bf130d3169c9635475a62a51d2c33c7bd0b1549a69348382b0cb081c6bb50f1a0a20bb487858639cda394c0f48e3cb0c31efc16f55f9805e57e2c2fd10303ee438ac2ec3b72ec5616e29184b8a777019c9dd585983ee4152c2bc03d020d4e362fa938cb0ab145ca33566f80c259baac7c49b2b1d22c616888b0b0a703cca655851832e2a32959c65d0eba1bfa653c499194d02ee145804b256602ec43488928e031b443b1940883231b443b187008137064404d978bae9a0332114c0990526130cbc58228b09f19b434b891325fe0a340da486b8e8219d426180bd0e3e22fc435584d8f0620da15ac8fb0d2d00e601c82b483a3012433981f303a1612e027813b010d568e0f686730096568a484c2011211612610587df0691611e01f9476b08b18ec33183930f4e17dc0b092f2b08718ec3d3584189322b22c1fc78f05c553e62ca810f29f2495ab87c10f2e1d60f61d49630b07716940475839a7fa162abf8c1030b520542474c5c12fe1228645088e8af975f2c1f155878436020cac3583782ce1792c1ad3a3025160ce35d982ab0631ee40e9582f877a060ac16d4d30d815fce10b82ccaf6b5ed41c397f2a78f16c49e349518bd613d44a8582b8b6211fac14c1bf03760ca2afcc64d2bf10fbe97f92d7256618941f7582784161b02c12d82520b207ccbef582583f25f7aad0c1cf2b421a52c11cfeb1fba11447104e67a2b6))))) (q (q (q (ReplayFast.packedGroup 6 0x82c106960b0b9a185cba68619036217e40ba92870a6d185e2e5818f01b20274064805500b20fb450f960b0c0a19dcaf18bdf1036162c30b81b102ea16d42d99265203d287e1f680d9059a082c84b4a118c0a138c1b895a4941b1b4498941b78d9e0a340db4a058f7a1ee41e94a038d9e0a3404b81b7ab9a4b9c0db49f788d240ec28797f103610dc61b9837090d7012c43548ed9382113c46988ed200d27c6005800925b921ae14c809510d51f063e092d893df0c74aed49ed951a27b483d824120cd27b61298247225527a619c82de93cb059ca4249e1955e2a7a4edcaf7158a2a7c53a89d987525fa220bc451082d275e3b794fa93ab0ea4b9149d392822ff231bc03b0c6d27460148b4e939b02745a849c18ca6409a4dcc0df2ddd26ce129972a8347068cb3e42bf8bd60afa46fc54311bd258600f8960935f17ac51f49ad8da24aca4d5c06124991c9e247872693470814b0048eb881a23aa4cfd55700c9146e28d8064933b1764a0940a381465ca24a5c5f51295266ea4b806493234c3431981468f9f16743e749858e5e324a4c1d82925d925fe36e970a92e71504b5049718b9e5f3a426c4f7109921be302886e92df166cbe2496d94b6298a4b5c111291d259e0b5969891bf15f4b2e45ed8bda237a4b0c01d290523ae475806492bb165cbe449598b364ea24abc3a92bd925361098149042923d63ac906529311ceea6681e500b64c5238ac7f928991c4680682471db91c2e2fc85f7262d18de32d93ed038916be2d785b5106d189e32a924e8bff0d94a7497fc86cb00cc24d80aa81df0d9407792c28ab3427c0f990508a7707bcc3144c98bea1562263c4c70992420c0f890ca899307b40f491a8898f447c87481f720b11316850825b1de1121e26284872ded1316c2f9050890f07a40f6917e88971b5c45444398c56610a209c4f515c51016b5a8a6086a71954ac942fd9e063cdc14c8ec682cb059439c419d85da0be48b497572309060e05c83a5030501960328965147d019603282d51366065c4bd40f7832e2ba205bc719074e201a032c97b0352019451f40b58b3659e49a4953080cb25ec0cb82fd033a01944d980b513aa28a451084fd01ee27c438783532a5a289c05c87b92e8251ac4f28395080902d60ce8065136603dc51485eb09ea02dc05a861311fe2384b4189cc816b067403280b7016a26cc3dc8a2909ea54b4ba0946b072a277c4f480b90e1e1016a2b9762816f02d451484f50bd626cc07b89f31046280c30988ff019e54b44ec974101725ee462840b5945213d44d980b514960d4c4ec40b5945213d42f589b3016a184c47f88e12d06278205ac6410c5e18f431b8a2909ea14ea032c97b05fa0674514895114221324032881f090e26da032ca29033a0bf44bd8951142213240d3881f12a21cf4202870b0b36042c39d80b503ce189c1a987150e220ea46dc82d324e6340447f89011206254c6268c5311ba4efc2ff80b7098e13142df81550f62274c4ac89d5025e10e403284550826112a313ca272a6623fc067944b13c102d608580b5144e286c4e085eb00ce494a05ac10b0b3610141a987150e220ea46dc82d324e6340447f89011206254c6268c5311ba4efc2ff80b7016a131c26285bf02aa1ec447a89bb1372255c21c812f00ca189c209845491eb04bc03389d28e7728341a989d08e17207c0d0899706a6260a264c73b11ea5ef4264870a91eb254440f8a1b06a6274a39dc95113525ef44d3470b903e289a2fed56f307a23fa10fc59728be238410f453b86a62772264c35313a9121e38c899e88732124326864909410fc62d8847c87d30e7c1f1435381721c641de945710110bf64bd81a705fa03dc4f682fd01ee06844c29641034627bc62e956f11fe0d4c085819713450d4e06780f71452065c4d1944b13990bf60cb81b905f90d4605c982e85fb28a4204840d034e5904b1d85f90dca12d40bf84f1136e26944d6870b09921d5c155899e833b25cc4ce819d12e603dc4fb81a902fe28da0dcc7f70c0e103429f816128fd06764b981a1144628a44b981a9146e26442cd81a7032e54cc50289af11fe042c067944b13b503de4b580f705aa067207bca3f035603da0cec9b3033203de07b82fd12d60d441f8819d03720d4c4d5819712dd0d4e82f819b12c106e6204840b1d9e06e42d5905f12da147c0d284792cde25720dcc96f0346287a07bc2fd12d60d441f8819d1452166439d88f512e203dc0ca82d311fe2584067944912cd03de4b8859905a6112407b83e9146503de202899513d217a429d890b1196240c9bf88fd11fe22bc2cc85fd0f5e0e5c9da810f281a532c47b934d07c606e418381fb08720d4c24380f68e770bf44b5835107e228a439d85b32c4206844b8894d12fd1cee47a899512d616641f88a2905fa25c416988ff019e25349ae873a92e313f44b8473b85fa29244b5859907e228a427e82d31216232c39d899f07e225ac2cc8a2909fa0b4c48588cb0e762fd44f048f592d616641f882fd06a20b540d18197135a26a4a98890b1196267c39dc39926ad0bf651483f106a225ac17e897b0812590472d94e5032e0b544c089a90b3254cc5fc890b119623fc067935d07c6266c153899e85fb25ac1a8873b05fa275cb2088f5143d275e1a8873b05fa25ba39dc351034a396c4b742fd83521024008840b0032) (ReplayFast.packedGroup 6 0xfb4165801d0722089a30cc4971e85138e00a801b019112ee30c84910191089e1f680d90596007413582cd04160834376818f2d02582c1e882230976138c2bc822689c7063cb0583ed003a088c1e8860502de05dcc0b44bb87a20f2c30281b102de05cc0bb9455301e5ce4bf888df2076179425d88192d29088e0c783ed10360f4406c960b0c0a176424884e10192015430c858b0b5e06c200ec3ed01b20b3410582cb0dda582c302818f0c4605d40b684e3003a0f2c31082730cba088c2ec848925e9088e32e881b07a20f2c0b681750c0a18940d887c10af2088a3e0c605302d18960b68175028204cc46f96212cbe1794a69936e8c4305b40ba8605013a08e436386df0373237c2f2401d8c4605b40ba81b907da0364166820b05961bb40c7960b0c0a18941e9801d037a02741b9836d045a0324a4d8055065e26143e0401d831e0fb431284e30c46036416596812c1609cc32e89f1106605b40ba81a5120e0fb416582730cba18142f292f50a1e1884475974d0882007494749f1831e0fb41e9816d01b25a04b0586050bb210342ef8491091e1384be88381128e1f0407596cf028206c494c81068c4b188c0b683ed01b20b2cb0583c50fee189413983810d661224247981c8d6705b40ba860530311896271862302ea0fb406c82cd0596063cb40960b04ce027406480590d661aa44f8853d0bb240ec31284e693e30154b05860507da03640c794d30c3205040d846b3831e036404e80c900aa01641f682cb045a0db413387f72fa2582c302862302ea05b4a4d84e303720b3435985d90c3206c40a09791130b082c32f8861b00e4ae230cc05500b2187430c46b38c0a1fdca4d84e726b2198435986258976187c29b44e38c4605b40ba81b907da0364166820b0596582c302818f2722138c33b88eb0c4a1ac440c872f0bca5f449ac865d0cbe09cc04e95e325720b9c6ad46b18e662f7c430462581b2063c9c888eb2c16138c311816d02ea0fb4166820b059618141e583d110365694312881904e6597c2f2865d2f8d188e31185dd0b9605ea311c623130a0fb406c82cd041608340c781b128aa0b2cb0586b10d76045caa680c92ad2027404f853704e655ec273498587da188cbc34627ae2e14da311c61d031e0364b4085f30c2e032402a805907da0b2cb0586050b164e1440d46198c0a204c2c546178026007400f92ce844f2054111c61f09cd06e611182270c2e088c0c783ed03720d2c1e886272c16181440c86230bc9185e30c82230c2e0fb406c82cb0bf209ccabd82268c470fb406c818f03720d2c1e886270c46205404d46258b0e20542734623844603640c79391044d18661f6861701b24aa4165422387da063c0dc834b07960364166820b0dda237a0dcc61707da0364166820d03ce0b2c11d86ed037218646bd8d89044633ea30cc1b90e12089e30b83ed01b20b3416582730cba189c105820d2c1618140c782270c461894273861902ea4bd230cc65d02f618640d88537303a5a14b7385b302a218fc31e980f2afa4a42312c60525ea17cc0ba94550361188e313861707da03641658273044e1974b058605031e17e4379956925921884205844100b2032400e935926de0f42310d7eb07da0b2c30284e70a1e06c40a081330b16534c50292aa844f0fb406c960b0c0a063caa6809b02c2016402a83cb07a21f142c5861f13e106e60dc83ed031e0f2c17f83d10c2e287c06c82cd041a079c165823b0dda20548a88ea122263d6404b8623111e56fc31086252b264cec11341b987da0364166820d037233ec75080d9031e4e4447586270c2e0fb4165960b0c0a09cc0b086770cba1b4439987f72fa2179432285f92d0906e6313861707da0364166820b0596582c30282730cba05845068a11144617e437989f70e6606e43fb97d11309288e1f680d90596185c1668273031e582c302823b03ce082c50f8627005a28340d881270dda288c2248a2922a2444c7ac80970092188c429806c94531974abd4a2387da0b34165820b04e606c432e820d0a6e55ec0b0860513ee139c0ba94549423181433b867b0d5227dc27384af0a6d28360b085f3141a27de6f585e506de4712313c617143e0364376960b0c0a063c2e685d90bc2122426b849109c2138c0648009008a015431349f18fc65e1a313c3ed059a082c10681e70596189c1a583cb07a21f142c5861d036205040bd42238d9e0a3411192e72b99189e11d827313e227dc313885314223954ad88e62942328447838f17051a5732508ca1122965d74224844f28ee4522508c097036e43ea4fbd21922a23a847ac80970c46214cbae8449089e51dc9094623910a4b94ac98623044d27c64478893110a215c0e286271d423d64909975d089251da313d2e50c4e395473186cf0445189e44292e52b26188c89d82270446025c7834223851a088a30bca1f07da0364166820b03ce0b2c11d960b031e099c30b862713e21b1c271836d23b63cfc4fb849b23ad27de32a97fd1116212c8eb978d238927c604e974d1b922842313c617031e036404e80c900aa01141f682cb13e2099c50f82cd041608340f3823b2c16135c313850d13ee12ea313c4690c3e189c0d8481ba4ea0f2a313c127034a14dc224881b005a01b44298885038a189c908481b9d323a7c706849d0c6d185e0c780d9013a032402a83ed059a)) (q (ReplayFast.packedGroup 6 0xcaead98317912621a405e4223847e3d5a110d4e304423c441268f2a8443098c127912c837306e4129825b048241ca0dcc1b91dfa08f479041b98486095477540c984a6096c6b5409b8cda00b40fc845300ef5434927401d803a582c1f680d9031e0f0403b843b01922a5c28697eb01361db41108815059620bcc1983d1270a5374b7f40c9ac1601dc21d83c1003a063c06c96810c0a0fb406481b10a2a59fc30e8477141a01344dc876d102a553416583d1270a0e444e6971b2d4e14f497a40c9ac1601dc21d83c1003a063c06c96810c0a0fb40d285b30136135c3c1929b062e021423e80c9265a4c5c33397c3106d03265029288813716cc4f88221141901de1e0818f01b228cc00e960b0c0a0fb403b82230c1606c40648a050b6a06e418b809b0bb6203c5f983d107a611041b88361067653c494787eb0cc6292a04dc18f07da032450280d900ee088c30581b10b6a582c0dc860507820c5c19585790822120404d848f8eda20ca240c7830a6d104640a881f2d290cae2c585e500b2553218bc57d0232603c1e98161302d06e630285d90d85050624e8df6819301dc1f682230c1620c40c780d92d0201dc1f682230c1606c4b3083c12c1618141518813102a203c0dc8783013617642f0849109c2032402a858b0b1a05043e58395062e0b5450883e111924d8c92b8b94862f4c04308890b11960f8456141b987da01dc111860b106d026e273809b10c101de1e080d92c160fb403b81b9106220dc407881509121e0c04d8e588373582c24483c107da143c0dc882f0ef212e20dcc0d9102a026c18b4077ac1612241e0801d07da03640c78a0500ee143c30e882110520f441e982cb059a1f3419c84b528a61faa03bc18f07da2814b0584890782007430280d9036216d419583cb07a2603c19d880f103e1fac1668411289e01dc0ff954d037110460b694530bca5c5c1b7c6632d810cae0c783ed01b206c42da8a05003a0cac19d83c50fd60dbc1b088330ef225c21b7c161031e0364b0584892d02181451b836f272226121b7c3c507da0584b0583c10d4220ca195c161031e0fb406c81b10b6a2814b058489078200741e9880f103e0b2c16683910f9a0cfc35987eb0702514cac8971684470f04b05860507da03640c7822307a60f2c4098815101e0584430831703620cac576881f0b6a14dc27385d909221202195c18f07da03641e0822307a60f2c0b0831708221f2456c84db303e2d9449c8b92862f582c4078861102a03640c7861f09ce176425d422384460dbc30b83c507da20bc111836f0c2e069430e83c5031e0364b4083ed072a02cc18b87930f4614f4b0880f302e62bcc247832b15f2607c58b432b8656042c5bc432baa520cac43687ad019e06145bd448f878a0f040c780d914665a04b0582a3072a123c27185a12925138e1f188c126865054533448f82c2181415183950b8a1fb443085e52bde12444a3858b0f564a7c2b1859d0b424e4c57d431786de1db43bc8223034a187430f83c1003a063c06c96812c161814247842d085e14f4b08863102e60c5c1b88a4a862f14f406c818f2d0228ccb058605092213844a3881b0b160c5c113448f8e2a28cc27196810c0a4d9433481070d261764248848f09c2032400b805524dd1a4e0b0968109ce5d3434988608c2f03640c783c507da20a44ed8af08b2318a4315873286df088c0b083c50782063c06c83ed0362046441988310f061de43b68a050b6a0cec1b781730b220dcc5254591ac16063c430859110360cba1b7c1190782582c06c818f06de1f042c8835d065d136e26d8cb28b5f126c6fd4223831e0fb41e88411044603645774411901e063c06c96812c1618141f6853d2cc206c4b08816d097628da111c18f07da0f4440a83c101b2138cb40960b0c3e069411181070c2e05ec2f0974c8447187c0c783ed07a2209440788150782582c0b782230821164606c80572ed2553404f841190c2139a1e0c01d031e03641f680b30bce17cc2fc81750bee06c41e08a5b059a20d441988370b5e5ce419b83c50fd61e4c5308c6f19ae2e5c64e8cc5196a1644a8d8411283d2986574925712021a74bc0854894b7063c06c81770b9a582c3c187790eda5d3404e8a4b84e64b0401544dbb03e2dfa1e0c18f07da03642f981b10bee17e40bb85e70ba2173c2e6801d09c65a04b0580b307a60f2c40988150782139cba694670ae6110402c8093013a10b40f2838114961de440f8a5b09b62b44564981f14dd136e21a85970c2223fc48180cf277e2ba426d841109fe483488d9233246a48dc8ad8457049a07cc0db4a5b8be617e456c8a73303e2bb2525c2cd106e0cfc99f87ea89b729c455297b915750f060ba85f90be6172c30280d909b61e0c94d81390a6e20dc1e081d30cce1c2a51bc53d2d7d28ce00c801f019128a6814835d04f1288e62688fe939b0fb406c82cb031e09cc26089cc943f0b5464e4a1185aa2de2506d46726321244b7f49f7a69a2ba24f8c5b3010a4c624e6c3ed01b20b34165801d04e6273410b49858bf25172475c1770bc90dbeb40836f06c20cbc30b976891bf113cc2048618c0a15e427085e490371814b6788198bb2139a3e0d68102a2185cb7f469386c2185a312c09d0191188e47e937f0d2518667a286191e9118862fc84b8803b1dfc00e422790c260148e3401d81b2) (q (ReplayFast.packedGroup 6 0x6ba214c069039600ec0078d810582361c105866887e700ec0078d810582361c034828584161c7a102c00f1b02036410242738082136a102ccf100d2003c6c086ed1ae607ac102802d035e222c4258889266e072c6c88d87041600ec11d85db0bb2150429f853d0af20b343ba87691b2a366427386e30caa2704bc692db0852363c24a92d2840b003c3598d808397003c6c08d8707fa01a40078d810f02361c10582cd001e03946c0406980d2364a037c7c9068901a6678802d03f206bc44588fb1112215c965864f001e36040cf803b0476361c0348d9100de36640e5806b008e01246988d7303fa56720e5c76f0892343c0e584950156025469880dd2945072e22480e50a6d01be6c38cf1005a003c6c0864f03f206bc4448857111623ec0348d91033e00ec336806f0d8609cc6ca83f30e7e1a54086c783189101be0348d9100d6011c0248d311ae603740fe83ff253501a6229806b008e01246988d7303fa4c34ace866b1b321d1434b400f99e200b401d823b1b0e07d40d788831116221497f88fb114a01a46c8800f1b321d242b682b71ae60a146c589a31b26193c22995b6801f33c40348d91005a07d40d7888b11f6222447788571b0e33a429c800f1b26193c3a884530a121a5c34d850d00d601bc2cd86730ce219bc698810d1ae623dca2d893710da0c3492e952905e23612007ccf100d2364401681f5035e222442b853d0cee072c30b81bb001e35cc024806b0892113c81d8d8e83970a8c137803a80d333c401681f5035e2214452888910ae220c97f82a3040a11242858d930d261374698804700d2072c3d68d728397049c6c9803b0476361c13f81cb05660bfc1eb87e50689137667882a3040a142c6c986930ece11240cf84dd01b614d2349ccf1054608142858d9308921a4c6cc420599e200b40fa81af1112215c151803b1b0e1434698826f00d601246b987cb1b2619743b982050cfa1f9435f4813809201aa3e5cd81007608ec687826f26e236643a3958a8a1700ec361826e833f067c2858cf08f8356746cc450b9b02187c28547ad8ece361c102871f8fca1b12349c02d03ea06bc44288a511064bfc01d823b1b0e15b46b982050cfa1a4c6ca8743056e0a1c9868d308d2719743b986c08adb0a04bd4450b805a07d40d7888b11f6222447788572596220c97f860b007608ec6c38ce90bb214e429e85cb1b2214246c987e50a1611242278d8f0cc210ac24a84b91a1e1dc4b8180ab0cd619f433b80051ae6366414081ce8a17361c01681f5035e222442b850d00d634c40248d73040a4252284c1f5005a193c3a884530a1a1a5c34d850900d601bc285866d0ce219bc2d08485021a15b447184d0833f33c40168d870d260ff40cf81e7041607f40d78d931ae6222402488570c3e3644229975d1a1d1b0e29e844908a2363c256973e8d2700b439e87791b2a19543bf8d9303f206bc44588fb0eda1e0c6cc8d910cda56f20cfc19f059906be01d823b1b0e493c32c864f1b3a1a846c9419f8c3e33c46c385d90af236440d7819f01b234c427486690d26364ca7a845317922ea405c8b468d271f941a4466999e2361c2bc856f03f207ac6c98d730fca1b1433e97a108f100ee361869300760b2c34987790e3d00ee0d4803a8b3b14fc2a181bb00a200942ee85d9010e035405241b58a8601b60a1985680771b0c0da86931b0e1e946c987cb102616746ca803b0cd236443a5806d0f5a20c43e487c103da07e46b98cf100a200fc4dc47c18cb223b23d6cd950d261db46cc86cb0e96361c36187cb036a19642ed857b0ffe20743d687c11106222c47c88fb0e3613e434b47ad9b0e079c0f681f91ae633c41898d7c80db16740368d948cd316746ca86930f0601b668782611b0e1b0c3d68837036a15042a18668807716746ca8d870d261b0c3d28d930f9606d432c8d8f007621a43c188370f921eb403688930dce23b6b0a87c090d3363c6ca8d930bb215e42e5856f1b2211dc259844d092e32a22cecd870d261b0c3d28d930f9606d432c859d0ef220dc41987030f921eb424a88691b1e224c6c8844d23c21052449cd870d261b0c3e581b50cb223b499b891705f21a6469f844908a2224c67848eda63e57e420a8d3f19e21124449c20901c6050c04748698d261de40da85db0af6199437f86d1103a0bd41778d8909c23612409cd870d261b0c3d28d930f9606d432c81b30e3e1de441b87030f921eb451e881310d2199425686ff1b221b2436888490e8a3662434cd870d261b0c3d2871f0ef21eb46c78d930af215bc5ec820919e211f42288cb4902714f43ca8cd68f9719cc3368d731b3207f43b682c88f835ff468747ad8d861a4c0f382c88e3f1c7c6ca47a58fca5e1a38fc02b04c2343a361c6930d670ff46c346a18a8214f432f87df0f4906d66ce8d870fba14f43d1406d9b1e00ec6c986931b0e0ffc5f385790ade2e84927820903fa220c444888b19e211f46b992ff266e215c47d84510ce606d402493072bf22fa403680b50d2d1a4e6c0802b04a6343a334cba106720b841778d848c2f150429f865d291516760198d0e8b1b1d8c28ac6d10e69143e06e929a8a1b011c03544e383fe35da270c5410a860d7417144db8bb214f42e5945d085912ee2b796cc86f710541bd8506882317d425c43ed892e23b21e0c6752b665f0438f43618986) (ReplayFast.packedGroup 6 0x2a8a6d1cd91096e12e420e94229b3b162c34297e29b330e746064c0b873a302a108c1bb042136560eb821296d32da41d38b529b271cb49cf4d918df6569a545ca9d054a2a2a3d4c4fb0f51363e3e287f7078a268a6c5c07f042936263e283c9275d361e1e3816707053616a6593a32231360631a8d8098db0aac1588b4098cf2a8c1cc8a8e98bf038c25b487f874221fa62ecc5d18da317462f8c5d09f6319a592c4f91649360631d87349af71a443ac4d778d021a0c2c587e7066135ce387964a9ae30aac281875890e321c4a654d6f82164d7a6acc6f90f09355e430858a9a9f1b9c0154d3f9a72139a69ec6e719b134ee31c863f0e6934e62ef85e106f934c63a2918c9a5f16d419d87eb02a261941984d0f8b9e177c25a4d058d5e59a49aa96348f5302e43d44cf18dde5e6a675c2a52f6533a6277806499ab1ee440e4c938746166c1ef8c931d6d329e1de870d2c61324e2de97ba98a705641d893b12d6d31262d89802986b1c3415593c0985f30bc61a90ad04c63bea61ac25f04c23d52617cf7321a6097490d4c1d83da394a603c27504da5e74b744327864a0c9ca3a4bfd97fa33543878c3a97fb1c34af54bf98be24b22430c0590af21794430981297ef182417082dd29b61e3cc1b4bf589fe55ba5f7ce9503e644225f4d0f120112f9e24d861897bb40ac84c82ed23792f262cd93bc93e327c48a28bef048e42825decbbd179209441298f5a9793556c8c94bbda166422412b8f0097730be48ba4bb39a76355c1788d6e9763356469e82f11ae12ea6777907904b6424a5d2d53922512e8e024867329fd2e862b985750d11180620686009727102c20684e700c92d962739417292213a2114c6cf045118062058b6500c9090e300948c84473e9c04a8f28844308841218b930482088a5c9c243229e095c790424384b2096c1218f16970b18d43e3967696cb14742744329846208cc009801b0c6618ec0f082e3065128ce8b4908b04aa470a0dcc1b914651066368875d083128ce5198b6504c260425b2ceed04923c425accf01048241da5a8d60d1a1a368c12a8dd4810b021435d821a969f1a14a69848695f741ec80b82ed22d12b0e30b8ac2898b131483d4adf84b64282568d1e720560be484c423785be0b7431d801b046d2b0e07785e4955f18a4a0c4aa582c20dfa54bc3290d060eba546c7f30f0e2072538c6851b3529be1bc933106fd299e5a68baf077a2f721d7c1df03c21f14a9b43ab87562e8c5d283af17610eae53383b307562ee2533cbb307722ef22d7cd390b5e2e8a531c5f50b4e4d92530d17f03ea427a52dc7f7070528ce0dc90872262091c79a49d3846a5244119816b0bc927168ec917f07b2478a2ffc2610bfd25064a089d3138a0eac1db8b6a938b27145b14a0d941a28cc835824f1de928ce13082491e3128367b090bb048e45524f8cbef049e098483349678466259c11a49e5a30a41ec177916890ef05641cd887707bd115e2cf93bf26fe50dc22b49db878e27924e6c73f2bc9243639f890c8197027406549b993720e9c1d48b58937330741d28b8493471db440e497190ba02a249cc64f03f2493a49bc2470496357a47bc1f3051a23b20dbc09703d6091c0db48ed80525b7a471c5a7086122fe36d84b8913f17d496448938b4e162a434c5b108f1212e8b08f6d048e4332401c5df0b9e55d2334c6691ca91f2e0eb83308f830464a3a83328f5b089c09f8ff68edf198432f93648ecf53c44f3473b801a022a38fc6850e751b8e025867304fe5682334c669221d1b0e2d195228d671e749bd46938b52548a338c3a507322db2337d3890e0519a60fc90528c2f150cc0a42058fe20e741ef932f28de23220a0c205028237fa2d7cbb107762d022cec149011d0ade14382b68a7f0a041438d2e8a5306f42a0853f0a5114e629c81f703ea341229ccceb03f6359a294c6d72755142e3a88ca68a130c34af443f383e20fca26ec1f110820fca26dc6d1281112ce29e85790ade5f4cb9f803f08fd081624c85ae836b1b3c03687470cda227c45f871c835f150429e865f1b9501b613d95b8801f003c6a7406981a65b6a01dc1a115d1003e29e85431b0e003c01d806d1a7d00ee0da803700d2364c327800f1b0e052401d820901be0ff40478449040a35cc0f68673035e222c47d869708531cf41664205801e037c6c381490412023c1fe80690bba15e42be856f0b3a00fc23b82cd0a5235f40d88313032500ee17c8d9d040a00ea1f9c6731ffd06d617c8d9d007606d41028d87001e052401d83f3009a01a42b7820907fa554404780cb251a0b320dacd87001e0be46ce804d006e14f401f9461089226e40348d930c9e003c6c38d8103ee06bc44581b511f635ccadb82030f810fce06a820586de09ba0e5c03f2fa506d60348d93001e00fc44588fb007614f46c081b508621124235819f0ea236420dac66504dd067e32781ed0ce61a5a034cd8700d234fc35082f91b3901a6007853d036a361a007c5d90af2172c2b78cf100d2072c6c883f3001e19743308d950966363c23c8497089e2b22007c06919e2067c0f58d730cfa06ec0e5800f1b02361c10586690eea1da4401419f87e6072c6c88cf1040a34c402385790bb213a40078d811b0e01a4105819f005a06bc5408a83111213e461743f399e208146988047005a0fcc22484292bee)))) (q (q (ReplayFast.packedGroup 6 0xbc20b5407af5a162aa00c0ed05b9483690a8e9b08a248329f6c08f2db616c401f84769cc7398c1238e3ea65717e49954f178816103478b53eb8bf25fba9e9cd5f1b4a094c68e53c99dc23d442a38f5aa78331fc2798c90926f003c49b8d1ca29b42b47aa824722994ef60bd815b03614ee623a93c891332264b035313a62641f473781f92319226633e8d4d00ba22629dbc6832e894ed6314862b2c0a0782978c1f925e14ec611d823487df09241f753af85321b2c05653ad86a60124afb4d8786a6542c6c343ef87de220c1a94053809e014a907c0492eb92f7ea48873717be505c907531b8b9e4c6a9d2c5d128c5226602d8898a62317e4bb646db8cee1cdc39985910db65044988520f8d0213a287dd0fb1d0e07ac84b51d98bf205ec4b085dd1275451e9d291d895b710b4215800915b5421e8438a569d3b3a7490784531d31442e86f910a882b025c20a4e9d889a113c74e50dfa1be3e7c1448fa2a1bf0a5414790de97c306fc5f0510b9f92442c1459146a74b4e9487d53aba12e47640fc8e86a74b07b484b53718ce6193c34a950b2b1119a69b88668a7473f4476682611f214e4e1308f4ea72307740ef80132c314dc69b881ed03e638fa9c4c64f03f2585449c5371a15a3a740f5910e912714f44495357a42e42ac1308f52a6ab1b74a20455b8ab6330a9a2c0950829052e0a581370b154cf6009800b01192a165428c85158108ce11d8232a67704fc0d8533792c21f3411c53318c1260e2990d3fd03254c7e51b87a29083084c34196d08e3b251c19740b1812a2102056c6750e39000e0568003016122c608888b087831b2c1e05315831e06c2989d3131c7e07ec856531383ee07d474e5307850256b2980c6552b1a0d4a978c4510c6d4bb6224842e907b091c41e52e7907a53a40e252e58da21d8c133889713a61fdc2c886fea5bb082c1fe82cc908300a442052db808e02f296cc83d29d25622894c453225120f6019883ca5ab17e449d49ad847626b2420d5b3108202a2103c20721294b360a19558839f09dc0e752c5805a4c8c49c405780ae032a95cc31b0b152b6e31481e08827104c56d52b38e7e56d2955c3bf288a1432954d76129fa1a5a94fc00500d54a7604a9286a53300d424c94810161105601a92c508290c5e04a83f300960c5a898d1310a065a3a943c44d250d4a2605892cd2f194a1e24c864d2b294a0e11d8702a2632b6c2828ac8990b0f5c8984b53990a2dc2586cb0d160116e65a985b916d149d62ca93ea98270f7cc1e88c097af2f5c5e18c990552304a048c5b1012149be36f9672a4cb140456c5087952a019c53c4b1d82b2421a58bcb171d9e2c72930c6d70d8e226c11c525d83422bba839d073167d494e36393209a9f337c6a78cc4912318b4448524d8dbe1ff291acf3f212e091c89d42cb84760b2a919cf3f212e09848ed5213af3a3baa56fc25315bd47866e88d9ca33708ec8cd51c7877a0d4438c9494a38b2ce43738b2ca38752ec59d4f3d9dfa0bbc79e51bd99421b9c6475151a1623d641239150a337559ca70979d25a913361dd84cca327114c094516994f6019c55c48e9a51e23a2806c53d20191f2e3e387caa2af1ebc0879156a2b70abc9d94b99928e5aea5add49d16b62e620eac1d50429455e1cf83068e4b59a43578725103943c68788b6698cf075c4a6499f80ca030c300899e95232a44633471d839e5f0438e5155a8ee09d222ac43508a907260e48302a29f2a641538a82a2974a74b525131854e5dfa3e7c7cf118923a6a5f837e8c83190447449cd972654623d2c64913990fb601783ec87ff0ffc3d244178c9a105a2ffc0950bfd0d96130836493af03744eb4d8783e65cba4e0c7f71b0d24e6016893889b71d7c26d444b84d2112a4d9c02f1381267632789b292c3004c4b047278a2e1c9a396c5d313391c9639487250e5a019432248b1875a22c2897c6352fed44b631496d684230844b2a512983e6613a88fc391300125ce093919a91d314644b94365812a0d92391c8e90e4502ee04c80baa237193cad1511980c26092486c66d1219445e467847e9b33366461d839918ed0f06261829907812a461cb839f152143c61cf8b5c89bf179436c84dea1db059c3fb93972c8e5d02874c6050f8e510a682c7c502420f24bd88d0499d3102c2068ce8a14b4b242e3508787365d6a839d67b18ed417e09181d5065d40de1d38a6aa05719c45ae502780ca14745c9501f8b2e1842355c5a70f3a1aaa6f5cdeb1899401e08592ba9a7b0e9c5ae4b6996d20e8c1cf8b5e8ab734f401540638a7a018a2abd77724cd147e2d6851f0836155c3cd87d90ab6401a6abc1670c121ef46ab44e580b21394065500d8d0a401e29e894b0bea3ffe94797e49fb31eec9be928f280d3ede340858a9f671c646194f218f7a169c29e8f21065936661d38d989f4b1ef42d383392bf53e8699783df0ad615849d24f2b8a7a5e7497a4f2186660ce40e64f1789d20192788c39710e13bbe379955e9dd74bcc37f4edd874a0a94bfa4e5b874e0e745aa4e5989fe4eb26fdc35f06c60cb23dbc7bb0f6e2fb26fbcd9d06612d6e1d383a916b52d4e1d38b5298170e9c1d18a8e91d30e9c60540b7874e1c6405b88e92b05355e6ab93969bd70a1cc1e4b5387ae0e8cae88b529b971ef4bfd4d2f8f7a04646974dc99b3a0cba551c3a3073a) (q (ReplayFast.packedGroup 6 0x2f962df85bd06b120265f292711011315615192650e9d3046230846f0b152dc6923850518aa30441d88b70a48f315cb828b76a48306f4a5f51b78e8a1d04869912103d63ae28d8d1ab235246c43a091b2a35746ac3a58745236d46ae9ea91aa8e9f49043a4874f248d49963a3875124893ad6072861f0901323688c97df1d6a391255ccab928192dce5b982d5191947f677990af093642aa8e1c1f31dd1124e31990e90925365e6cb960ea263232cbd24ed19da23b041318f989da3097c12e8ed0a1d7122c25c4b5790ba0d92594c09d292249e42f24b258c0e2d5cbce85e323861bfa23ecb2508f92c865949517164135662938d589af70aa46bd4eef8f361c5273ed47f090d329e006802301d61c72575ceef04e92b36032851917252a86204936900c904ae0d3812a916744c4566926515d508663538218904739f41738e3c87730ee4550412b835622cc57791fd15e625dc875810b0b36208c57b8ca7156a4d3c9a885eb0bd221b447f8add15d20b4c278812b15a614144158af0994f43ac4118af702fe20ac56e8af12d12329c47f48b3833229d2044c015001a022445951fd8332520a5f7cbef23f9525e04b9286a92b5af46704b5984262d64b685253a4a608e2a49c22726c240a2536cd39096929ae205840908ed0eee0b582dba51e4c9c012837d05b623a21dcc3bb14d60ee45364aa1955629dc1db8aa0a56316c4958548fa9163622a46c3311b5636a46ce548bae8256749cb5489925a60b21ddc3bb14d9521e2f585e91985521607d8bc8a9072bbca40c2d514e922c63f887b5116145568cc834d22dd3506020915494df12b413a491b8a7235020b5c16b003629ba0eec1df03ba18d448d5381972e33147678ce0951f4e044ac4a6d951e0ef4536547f9afa587a69fc43b1a7d51d6170822696631ef4598546faf4e5b1a43ac59b021621d4a87473b802a1ceaa31d7ab0c2151865f9881c994f329c54f545d96b20782a2dc58526d951561e197a695735ac455c544d8fca2462496c7d51259512630685050d225eaaa22cae709f22b4a9eac73f23594dee36385e4a5631eec9ea522d8aea1efca91411baf4e059c08d93fd14df08ac537489f8a7a227a45ac55711692cc6958833096571094bb74b2581c211da590cb2109fa2c92590cb310a0a2c82594cb290a064dea594cb2b09fa2ca24e3c9c714dd0a1e143922ca6e307b49b851298e8a44a2a20c5a32ce150fe78b943ea5673c5ca8e4085867e02121f7c1eb07dd49a601483bea25f19249594fd98b4620da29dc2a30a75372e19d8dca9aaf04846ab4f218af63f6219ac3351e41147e301851e9aef1eec6bb471fa99a1c7a5d1c1f317451fee3fd9268a1db0dbcc224b598f7644ba476c60921d921862bf88608dc707cc476427ba9be2d620dac27b03691b0e0f886e28bdf17bc361453b838e14ea9bdc4f516610d6e1d9835a91430ea49bd44cf89fe2ae214fc29f1142133a4eac3a913a90ed61ce83b4a6f70f844eac8c113aa033c9a185bf0b7a58ca9afc50316594c0e5698067150d24f60de94a512794ac629e85a71b3923d627e870f11e948be64b92572f2e23fa852c5f92149484e2d28d9ca3f34e84ba94a8b84762a2a4b1c3c912c5470e3689634a2b719c4606510382b24c0a85bc1a514c940f63f88fa098270ea46094c4182de4b224abcc4112ad396eb2f95af0e390d6e3f8835a9b830bc46e04e2f9a26091c6a94b178fba2c5a622c59528912fe61d48e5a973300f4a6441b79d1e47ec7a39143213e06dc8814b63a45e40f417c90b6962f447c4f845a383520fec2d18ac492af255cae58c44876b0ed458b4b578a7a484a521c8a70565255e4ab8a42948f02fc5cc4a43aba62d8a48bc41f008520b6bd292b128951f3e1cc8b5e8d1b391471782ed0269168e0d2819b0b4517c611d83928b47168c2f88821288117c62d197370be25c9c0d483850d191ace2bc93f68d1b29d461a8a9e8be317cc4168603070a290c5238b9b19ca042c4108ce7075259ec6398161072200ac803944507be4d7c2e2815502ae336446088c3118a15843d887b50f663e8429e80cf307a22ac9bf812f01e603e4427937b0d66011c3c987d90fba3bac4218847000e211448b822505f6070c0e089110d2a1b2c8fc45a38b4606a40cd8a750c163b3c56e45a396ae20b41c291c3072200ac0cd915b0fee05842d181a90a7a2fe41c8802b0be205cca8b8af115a62b9cb92868d09f610dc3e7515b835229942d0915aa84f03ec616515b94ea2ba4578810b01f6456a8e1c19b238606a41c2817326f61e4ca268b13284e2c028e1c19b070a470c0d4944d956a4e7453a544981f64eca8e1c7c916262c048e1942696af1f241eb882d105d2c760858b1c905b06a44164b1787662d5a416cb17105a2b1258bcb1710525102a22c3a901f6401c2e28fa0a8870a945ae4b17834a066c41281a9070a299453a8af702165c7257ccb1715f151060d48af29c0f381470a82491c0d50de229845123d14a2624d9288a473114491c4229808e08a2a11d6f906360c646ce541f805a07e4a0cc4532bee24e2a0ac5031575504e53e939f1501064632e81910cee5dac2c65411813e0342906ce9d24194f0631493c0a5730c6495c441388262baaa06cc7b19114f0631987049f473e8c1238f909cc7398c7064c7ba78213fc27a8c7a882f) (ReplayFast.packedGroup 6 0x41d412e8f2290d3433412e8f6c8dc7114437145fd8bfa09848dc82530bf91eb617c90328f2f080444c47678ece3fca349c69320ed1d9e802824f1dad1a4e86c824f1e01190eb358c648193354c0648d0a8c7f2e6c31cc6e7171518be129826123720bbc8b846018bfa3cf417782551e4d17f67bd82551e71104e4f28a3315be3d341778ef080e3104c03885fd09fa2b622fec07115ad164e87688a884f709ec899908886f300f4bec42d185a204ac50342d185a20e144a983790c8621a44fc86011326164c31789b10c7217f42fb869307be275440f8a508c7305840de81bf072a0ea452d8a508c5f18040ca89928c030b440b9837905a221a44fc839100560e1432181bb0c6206fc30087a7145e09e42f480fb285237bc5e48a4d05460ab43f28061042a26f2300c37905a20e144a98601136218bc40f927114a118be30089b106f20b5452646018bee21a44fc82d1070a0de432181bb037e18bc64989e70786048419985750f7a548a2fec2d1070a0de49a68a2e8b2705cc168c6430c6206fc2fe860113f20b444d8967b1326040c3d387ac85a317f44fc860101e6254c1bc860b025606fc1689709149a089c418840913ce0d142c98103145d0b461c382d113ce1d9c3de84090242264cbd88a51072a40f2168c387037606fc16890f3211a46ec40f87e514a2472c3cb81ed13260cfc4de460192a60de4305812b0c8618c40df86011fee103440f87a08bfb254c1bc895f12b65f442e797a7072a190c31f86390c6226c44ea85fd00560e341f082a513b917f64bb9385058217f24afc95b2fa21fb4bd3839528aa279c9a0895511960f8c15183b692b71834528495390d20de409589f912a626c4522860b0c8618fc31c863113ba256c1c2860d1065256e15583a507c223249398993034225da4a9c60b037a06fc4e0883290d321a40cb897690d321a44d8495182e609e2434d67b07360de44c982d5149a1d9c088939a8c7b07cc71b462f837a06fc4e08a5086f30de451d44098f8a06ec0df83c902420cca1bcc3790b46183420489f9034a0e1c317939d132518be0cd89b08c1b1fdcbe84601837e4072204c12b08110de60958379081328ec0d4896886f328ec0cd83790352257a1bcc60106f228ec2d18409054618c40df860d0c7a5f441f180c30c5e03cca368ff68c7b55dc46a89f50c5f06fc1f180c301e63fdc3ee901c8c1b28ec0d281a912b5180651d81a912f90de651d85a3025606f40df839506f2180450589fb0736066c4da4601837a06fc51d85a3072a0de4095860113d60ecc4e74601837a06fc2d1839506f20e9c1ce89ca8bfb05cc1db4409881228ea206cff708171f7441844098b460ede0de96f129c200aa0d6d2bd2dd6526411840c3918a4dfc4609343019e4f0ca1093a880cb18a4a954023802206f4a52401f84ba41c200cc391005500464b28a3f035a0edc4bd860100ca0044011801f0032030c16a9656835b06b452743b7835a08d60958836835b08d44a9860d081625ec55081ad198628ac50985970bf908d64bd823501ca1024b14862f12f62a840d6863d0dfa2624032812b076e181400f8f1710662034b24927f02c208e4525440b846a25ec0328409081a102c28c965301aa21a2306c3b7147e15144a889890e1225ec11a82a3154206b42f48981141e2884aa1860d289224144dd892f057627243ab49818b1e06b42fe8a4892a308d44bd8aa100ca004420689508bfb17f44c48709046a0a8c4bd95310a06241449796630eb200ac15d89df1302286434889be931308d44bd8b9301ba33a24a8c5b12ca60354b2c42358bfa08d40d689df12a226244c781ad076e28d42cd897b154228844d783850c22242c46583e507be0a941cc802b072227ca4c4c9df046a25ec5508953144a140c1db89af0c260aac1c293a0930325ec03285b10a322b3453587090d1635c24a9c3b7147d25460d0897a846b08d44bd81ad154218f431786fc846b09d411a45fd8256282211ac63d003e08d228dc45123450ede0d6897b1042146a0d6c829076e06b44a885fd12f6277c30080b31336267c550812b140226944fe83bd135e13fca81884e876f25ec4cd8a52835b17f44bd83b7131a06b450043b792a217f4032897b13be266c4cf851d0c0a102455089952c4655840d683d313c627f44ff84ff24460edc4d2495192f6254450c45fd92f6409c384899b133e254420485fd142e269c50d895313862624ab08a128bfb25ec4cd89b70bfa06844cb45fd936e25ec51f85fd204e1c244cd899f1542262a2fec9b700ca25ec4ef83a7147e165c81387091336267c30289af09fe17f4a6a89810f6a588c4d0498b8812262c4d495611386330a4dbc9b7147e25ec4cd899f0022008c00f801912a6595a4dbc97b13be1804059899b133e29044db8aa1074a213c51380cf135e13fc9f249538b360ea49398db912a620143848b9319d213c40598a2305a5528e2268ea8a93703ec094483da9d220f2607d3a10c2109c6166918e846b08d4110c22104e200aa602d07921120bc47fa4b6b96d62d5460783a918092dae5b583a52bcd2dae5b783a716d51f3e1cd87ce97cb0e5c16883df1182232445b936317ca1842a4cca3729b950362fb8943258d4f5e9bf93d5821e4f5a938c9d507520f7a932c58f0bd21844481937f24e93ade3f883871d6d479e84c82f523cd))) (q (ReplayFast.packedGroup 6 0x99401542c784760b1a164c23b059108c611d82308de31bc401542c1858200aa15ec2bd00551be637c802a8e0b08ec382427584ea00aa137c26f00551bee37d802a8def1bdc015426d84da00aa37fc23b0dfd24ee11d893a85770aec015422b845600aa510d19b180e00aa50dd72d19bd28664b992c687b70e341ed46b38bf24c4428984890d661b4c33746b38bf24c4428992c9160e1aca50bc1a5106d284e8d7901905f2420a507c9431417270c3f5462f8ae6161c2c28dc88c0318bc3004a09928e0cc2008c0112819281e0089240940300446d142db80220b6a4ffc0112a5d27f6008946e927b004449e49fb8022396a4fcc011148d27d600893ea8e3b004438e49f380224cc24f5c0112641279e008900c91d30044474472580221c924f1c0111ffd277e0088d048f6f00443db49dd8022364228fc0110a3d273e0088f2093970044beb49c9802233c24e1c01126f926fe0088bec937b00449fe49bb80225d7a108c011042126e60089358936f0044bf349b580224e324d8c0112a2126be00893dc9353004466649a1802252a24c1c0112cd125ce0089674928f00444a3494380224cca434c01128f11fe600889428ed300449c7470380224dba322c011130518c600892ce8bfb004494245af80224a3a2c4c011252111a60088644804b004401243bb8c625e3a1c8d35710d2097c1318ef8833320542c841258bfa54f2080c101024a04042c485830afa15dc1c881610e0617e45f187eb1fb104ce2d18832824b50044a841018b1204cca4983bb26da40a41139251020204ac092819902ce1fe431a96850b0615f485243bba926040409581250266066441943b9a2ee461417a907a833316242bb875f0ee24db4ae44125a0520154004819b024904ce81480550012049609981248203524c8148a4b044e0dd42c18101303205d48144101844e524c814805514960db41ba800924a21fe431a85890b0615f40cc802b025609d40808125032e066c1dd881d13460b348528837077260c445991d726ee47da1ddd02900aa00240808125033606640158275025615dc2c48d688773207426a878c8333524c8148055044e0024525836d0016162411d80b528d604ccab385890aee04940cc819b1ad1015602a94932052089c92887f90b0603ac4d4810702c228dc4d794911495046e12f82631de102d695a8a4a80ab00444d7964305a2524c814822701d649443fc89a9020e17dc02a858302c228dc2bb949f0c6a18b42c48a4b04ea0db41dd811b00b6013c05a84a507720af44d189b50efe479c2d789a12ab90ee600894932052089c92887f90b0603ac4d4810702c228dc2bb949f016a12942fb857d25920b443168635135e292c1b683bb009e016c08d812b2c8601543c688330352089c81492510f1a26d41dc91e6816b00441689029044e49443168635292626bc4d487f90b0603ac0838161146e292c1b683bb009e016c13a812b0aee527c21780a3016a11a428b80e52fe502d600889af2052089c928862d1352524c3fc858301d6041c0b08a371496028c2bb949f085e0b4431a836d0776013c02d811b04ea0a8c2fb812b2c8601542c3847f24f61a2c3b486b1016a20844da91e712e6297c87849738c162be46478ca312e62de205ad27b0e1226d48f380b5193a5c545cb40b59362297c5808b6717162d7405a8b9a936b3cfc8eb90fb212e17fc7dc49b1991e2c7c65085030bd6166ca3149af80220b44a499029044e03ac92887f91352041c2fb80550b06058451b8577293e18ec31a862d0b0e15f498e94770e0a5a143bc826d06da028c1dd939f0a2e013c3ae847e935304cc81449a588921b024d0d0fb17de0bd482881f31c79015600885830afa015499392a30049267e1da8c1716f5266e00885f72f3a14f41fd82d10b4658a497d88332bb2267c1c8899b2eae4b0c561811d0fea203c9b7868517c1266e1fd85f72f3a57644cf899b02de3caa4cfd0ed0dfd266e0089629095a46fc26495170fb20fecaec87d10b4620cc97d879b0a7a0b441c8826b04d2364457d899f1342161c4d2868300b64fdc9428c5d146e203c4cd89a710e631443a4894123c9269e6408c7f192213ec64c49a58b0e1f643e88689101a05bc51b49a1802214f416885a3169e224c3428441088a084c62e9285146e203c5eb8c8110e6314427e8bb4933f13242d188330a7a50ec4cf832f8d0a0cba4cfc0112a2e168c41982d10b0e04640919285146e20349fb943518ba2f5c6408b212cf631b45cd499b8022162c998818b250110566428414932f198c9c1499583ce39f220ad07b225645ec8c28f290cb210524c9d691157d263e3dc8836931b356c6ec82ef1b7925f64be8d0c931716d43f549898b465252148c2911b1a37c469b497d848235524bdd13520ce0bb480743938d061632162c9891de225ec160802b058a262c8508263212e0d7c1c9497b92fa039484e909905860b044bd898892fb03647c7497b92f625f24c5c77b2b2242747c789890eda428c4be829b21320b046ad8d5d00563bc44c5909704c61de4850498ba9220d7c11896eb014223aa4c4c2c1005626063bc89f092fb02cc16084f129221db485184eb098630aa4bdc28f20ce0a5414d9051276e428a4b4c9b916a5259601681eb2759257e3ec978687ef0fdc1a0495b9a2235441298d8292a73fcc1208ed69153) (q (ReplayFast.packedGroup 6 0x21fc1d281c31859089659a81c382aa00641c2858f0bd23b749328b0a82ab0c0c2d1838502aa2c3c6258bff021603ec2ca8019054a4eca0aac5a302aa337c00c81c32e4a23149bf927519ad070e2d18b3682ab05540e1817d0b462d6c59b85a3070a0f7c06180fb19ad070e2d18ce282ab5d0440f8d8f0ebe26243d181250031001e1ed817d07ae0b442d1853d0f56295c5458007072a0e94a4e86072e82207c0b085f7223e1d7c6188a5b1d9e0b5c61081b1165626a2003c3db14ae1eac00385a30f562cda003c007070a0f7c46080cf109e401c0a9817d05a2168c9c089b519a202e46194007870a0f7c46080cf109e23149bf88c31156401c0aa815702160c0c2d185a7103e28f451c8ce3003217dc6098d6f018615843d987b101e603e4097936b008e1e4c0038843108a089417d81c312221c4c6194a8b8f560c0c544c5a3189d295e3d583030b46313c2d183d7106e168c3d58cdf0bee0e142d3817326d6295c6718c351865295e00c85f70b4e14f430383c5164a2c5a3d5c2d5070a295c938810b10fe0e541d28c3b1872207c2d183d718720e0c00c8161186e17dc303859b05a20e1415797252766232407993630f560b4c27e87311855295e9f785f70032295c59f830316220f14303853d0b4e207c5928b0b223e0e945064a57870a0ea44ea83e12ee200624c7c5a72e3d227e97986650e090f6e58983db2ea221fe1c2859b021652ca183c3a529650c0e44f887f0606006408883a105fe0e14a0294b507be158446088af060e54040d08ab4913f04441d0939a90ff04441d0939b060600641edc5a318dd0c0e1ed81a10605184e523946486070e14181940506060e841c2887f269a184a43fc385060649c459f4613913e2cd443f881f07ae0f6c181811107420bfc168838516724aec1ef85bf1192305c9b181a326be184a44fc303070a501243fc87f07b60e141819749280a49c40d08b3c90ff0f5c2f8811107420e1495d85bf070a0c0c1d083df11924d8c309830307420e141ef88c1019e5ee405994b50b2e21fcba4889f131e05fc65f985d1849263e27a8cd2913f364c65d487f870a0c0cba48ce5131e0e1418197492e4a227ca5a88c11192165c067936310fe5ee430980b30a0649f4664498f870a04441d09754913f0e1418197492e4a23249b1861309fa334a43fc38506065d2465d43db87ae263c18183a1113e0f6c4649363070a21fc2df85f12e92184c0bf8af315ba207c2818af0931f0c0c44f83a107b6275457b489f8606227c1528385280a295a44fc89f055a0a8c1c283032e9252d4938859715ea2a240428ad4913f0abc1528a9b070a0c0cba4881f15151eae2d387f9258d0e0e4c7946a8607168c6a08c33054a0e1457783d719c6294430385f102c204441d0817d02ee05cc0d097db07b62cdc66888c1118a033c457937f109e49d466b853d113e447c181835d2702168c40f85a725062c1c96387dd2afd0c0e303816105a2168c1c182cf060e0c0c3d587af05162074670913d0fce1cc40084d418f6a5cc269ec5b502e60542688c6070b6a5b049c1862f1439343640f83d09a0b0af4137433586ce0cd2678c5f10a2133ae2cd937899d303c40124ccd8ee21dfc0dc4ccb874e33aa64cc105099132162d887b905a21fac2f886a514012d863c9968d16c132069cb87f7286228cc52d4c7f902a306a1e3c3c7101e4dea3fdc7fb13a531563ad906505a5283e2b78541141d1d3e8d88c550e9a1d3a638c9c3112531868378ef90482420a60bcb1f162259b45934c07980e168c1c281a7182e31846718c9d172e33447d98c1298c3069c0d082d118c232945bc8b1f192a4bf40bf859b192e31640d19351190623fc6384c6183420b441c28c6116022e7c5c892fd172a068c5c184f91a7a5aca630c1a1070a05fc9389072982f168c1c28cc51996305c5c54c078b460e146038197198a332c5c581a7182f49c464748f3881e23cc2a44c078a3a0b4424485f926221bbc37a81a72eb205844db4bef8b4e3caa269c5d909a65e142c54bed9672068457846b38b6a262c9569446847708ec35940b5847602d22adc23b0ab506b611d81ac97c708ec99443bb84760eea2c9c23b0b252ca611d8b28940f08eca75402b940e00aa500ca0100552f866ac802a95d72bac0154b2584762c925efcd4100550b6e16d802a9793539c0154a6f94de00aa0b5c16b005527f64fe802a976b08ec9e049c78476271a5c9c23b18c1064611d819096f708ec5ef4b6584764eda5a9c23b27692d3e11d9390964308ec8ec4b078476353a448c23b11212be611d92d495bf4cdc01548e991d200aa3dbc7b7005527764ee802a95b308ec7754131847604c2194c23b06512b3611d8b6493a708ec4e94237847608da4b3c23b12cd2a8611d93668d631ac401544db8476136a337c23b0cdd264611d899094d708ec5f149bf937e00aa52fc23b2b81294e11d90ec8e0308ec3804a5184764d6a527c23b3019293611d96ea8a2314440154a49aeca00aa523c23b29212916bd1802a948308eca0447cd8f9a00aa51fd385005528ee11d92a4912f08ec44b4a35847644e2519c23b282d28be11d9636945708ec9f14a2784764ada0a3c23b028d243e487802a944b08ec95e461584761852511c23b24f11bce379802a84d709ac015426984d200aa133c267005508b6116802a84cb) (ReplayFast.packedGroup 6 0xf24090868529a622d638185e49037168cb4288b300e255ecb4d82df0876206a044c043032e2c442d887e30aee05cc0218195010a265c285895702b6006430b812b026609ac2d188b30de622d424484a90d0a25b498a83c905ba576c04489b1090e03ec6558bd2916b17e425d8985001a3a02342c7b90c0e177c244881d116a35dc39a450b8086056c00c80850c2e265c0b98b11025604cc3dc860704d60b440bb819725e6142c37d8ae5101e1fcc3818e8105be003408e92671b124ac43e5867d032a50b434289b522d21bf24dacad10dfa421c16c839917751bf671e8e2b05f23a52342cb1f14b22b441cc8b0a8a175e14c0e87ea88cf084c59e4043810a04ac099801902de05dc23380431079119e09581330c0e05bc00c80850c2e05dc9798173132e2c4423383270f7209acb4296e7303a1bf417187eb0c8e199400a800d0b62142c0f0959714e5142e0f3821101c2034c4ab8ee313621a1484f909b20f6142c7784685a49e0be444492cb0d0926c68168edf20624a747c046859e9a0efc7e3404382ee05bc0958173010a265c00c8b110c2e04cc3dc860704d60b4437d8043101e1fcc3818e812daa0054006811d0d0a19f40eb959714721e3618282d9279638f216cca61122207e483d40438c2e04cc3dc860705a24c742f28ae5259212344ab87130b62074c64287eb05b21e3418f96cf2912010c46744678c2e04cc3dc8607131616d432e816f02ee4bd441e811905f6287469794d308ce203c592483d8c2e0f2c16f878d0fe64b22193c5a3036102160b9812b02662c4413585a304f226d41b78b0f0fb61e2431a9685010a2cac19381b1064e04ac1358269162204cc0b9827906de2c3c3ed89b50f125a1404285f9092a2bec30385a32876056c5ac8ae525922f5c450883c864f065c095826b162204cc0b9827906de2c3c3ed89b50f1218d4b4280850bf21ee430382d1162e2d8c10d821313624294964832715192d8e3038dc92b020c9459ec48714712c5e13c836f04d604ac58b4b2b832a2c5c592c5f90f72181c17d8a1d1c6631042234b1796b22c92042c12b02e609e458887db161e198c1b7826b026600641348b17032a02146888b25932a28e258bc9b52d0a17e424a82790f120dbc57d87b90c0e168c58b943b02b62d644ca819715ca4b245eb8bd1107a13f45424b178c6a09e43c4836f0c0e168c0b781b1263a2b94852847708f62a342c380831b920f2a588c12b1fb10a368c1912b051a438a41ed09d22fa3d148a091f1107a2672587c7d91fb12bd60fb82ed23812b9625792ea95c7490c17c9040959f53a40014ac1a37e5d5c4ab4a73842a29ca55fcd651a920be47004957a13a40bc17c91f6879f255c1e78b62957b17dc16e9361001a4f1254ec14901c206c254dc10306912a2e77c906f2106432c8678097036929ce48c8a3894b71f947ec4a578bd22a3a51ec313068128e65a68007178d285e06d81b0936b09e47ec87db133653da4c9c5a3172d26264c490bf05e2423a4c4c2f92e0126068108ffd05de40fa488c1fb14c122ae45590d121220bc480048ab9156474417690429187168c64e48ab85de0be481148a191421be44558acf09fa2b2a455c50509f22b8a450cad709f22b22267c4cf157d21de45088771325228655f8503158121de43b887f2fd65054645487f8f662b0243bccdf19125fac3d9484f827206c2422c53d0b4e32644f948438b462d2c0038bc28f672afc27e8abc8f63001c5cd45638b461eac3d8851109ee158a3d8d6ad09fa321a3d5ccdf2d5a322a389c5a3134e001c3898cdf170213e45c747138b461c4c2b184fb16fd1c4e28284fd16f9164e5d38a79000e065c5a045638b462e340038c908a23168c5c380071911137e2d18a73000e2afa264d07120260bb489b43d7a0c23fc4178904e8663389471d4303a37a001c31f4291852241c41308f1e852309241278efa80773e047c782ed1f69001e148800707360e149a680072cf60a440ac839b070a21dc95d83df0bd6158c46088c9019e4d8c16984f1060600ec59a430387ae001c1a585f10522546cb3d830306621f14303815905a2137c0c184c9165a2ccc4dd8511164e257459c44c98a7a181c0d0968d020655842d48a1d13c22b7426486670912110422187030bfa28da26fcb0b03422a7a198c4df000e0d2c19844df85220e149384331a94241ca181c007060659ec55481a116210a4614885a306622cda1edc77102650cc62d1925c85f70cec08c8d3c852359ec0034225acf62cda0e1c5a315dd05562d18c32800f168c0aa925d000d055600381c302aa08941488019054a068416a8a9c85230a8c00c81190f7a0cec6fd89ec844b070c003815502320f5c11287bd06760bec6fd829113020062148c1c3044a05541eb8007070a228400c87bd02320cec6fd85b5037205fc17d82910c0a33342c992ac852300643de8119067637ec19885b502fa05fc0d08173019a333457d81b9255a0d742c982912b550cc63af81b8844b0e140e18155000e0f5c2d1833110625d04b9d870905aa08940d08a9c844b0b541d2822503422b92198c3d7142d0bee2d188330f7a046419d85b502c2006430387f7078a5d04198868303420b2c6d08a1d02ee137a112c0b907c2593c46085c3019e2384b62944a82ab0c0c0aa8aa883872ad40aac1a1000f0f6c0038155044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc02180c705a209dc3db83b306de1e4c13585a30ee21f6c3ee8195107a0cbc5ec80f7032e4bf452a432f890e0cbca3f483d84ee0ecc03f87dd032a09ac0218777237e1f6c3b880c70df209a40f3821b0396065c41e928d15d221cc0e184f515cd20f61d98197018e2ba41d9826b00861dc413b807f0fba086c0cb86f9018e072c0f381950eee46fc134883d10e7297407d902d01f625ec7fc92e71dbd20f62d1840501f640b424c8ede865f04848f040c7825609ac021807f06de0ecc13b82d10f6e1e6c4df832f0d3e169c39e82690ebe207c3ee8afb132a00640cb883d079a031c7a0913d29724792063caa3018d20f61e68ab7155621cc563432f8b4e182409087dd065d09de1d9807f00861bdc134826b0b4604aca38946d032a09dc3e0c75f286220c213bc34515f625ec3e081df17d209dc3b88487175d1f063b896d08a9b00641e843b380861ddc03f80430df20b44095801907661edc2a6800713361f045c5481b834229d23e0c5eb000e2db41c28205103e2e7a3d9c007172d15362d18c9d0f260b442d18385191e305462c8b790bd60ec40ac881f194a22c462187b303622c7c49a854d09fe13d464b8c83192a387c4fc47b39a1a372a23ec38522050ece09585a3106204ac02181d700fe1e8c37b946d00321be4135816f146e0ecc23e80610e62001ca7980070b46326c58d8c57248e49da398c993070a2de45808b5d0ce21cb65c586858bd64d2a23ec5a3036254943d180e70e5a027c54695150ee20e54a5b83b5132611f45bc838507bd11f6464936317062fd45c543b58b46001ca798c9b1d9e14421d9c12b0342137c53a8007181102160428a6883af168c303883083a704ac26f88a109fe13d4565407f80860b44095807f01124d1c4df827904d2074c4e08163032a0d141a481210792075c5c241d380860b44095807f01124d1c4df86f70de21da44e5826b04f21be400c81d307660e5418983b502925a340d083370b460e143b884c70d122464220884313ee2efa1dac17704f2168c1a486a3286a08542b98441087a018454e979911560ed41f8c8c318f62dca1dac385000e0f7c46288c926fe4d8c40d8b948767181c2d1881d0eee1dc42ed85df2af20ecc0d08349286a075c2c38332876706c4427814d087a1f020e9c3cb1282047a044c5a3106101fe03f81970086207c00c812b0112047c6cc80c7955a2b1c1d98a92811309e43f392c70086207c00c826b02560f3419c8395018a0e145748089269a2b12044c5a3229e230a03fc0430256006440f83d1023e01a65b5899f076a0e640038b5e808709ac2d1812b008605cc00c80691fb21f9c3ee92c700fe031404483cb06760ce448d8bd6811304ac135817300d2010c7ec87dd018a1f9c96381970111031660280c5202a0bbc80d40c585da2ee203fc12b0266181c0218fd90fae1f9c034801902e609ac03f8339018a0484ab583332f2a176c0e640c59fb20ce419d87dd0fce4b1c09986070fae1f940628333039a176c5d9881d2b8a014448d81d3108503167ec833b064e1f743f392c70672047c09993470fae1f942be8587063203143d885a3098e246c4cd8b70818b181c168816f02ee11f497992fb0cca11a42f2880d0d1101fe0b9804302563f643ee8069023e00644a08173008604ac7ec87dd00d2047c3eb87e70fca04cc00c826904d60b440ad81950682031437d8197018e15f42c3818b264a26f4342807f083e0fc2342c5a30e62514429a86848e6304cc9a3860705a2168c406886915ca1a164558a91134d047e4c48980818f05cc135826900d204ac0998fd900861f943f387d70fba06541a080c5032e0b449a389dd2ad6031c08f8687087a55b410a411f825604cc0218fd90fce1f5c16880690fba4d1c135826902e61f940ca8341018a2774063956b02b6065c24a81e70c0e00642d1858b17e62ecc8ef82152ada112431b811f095a22ac57886850f662a446d4411f9b8a0bb46a340c78e621104a3040c582c60b442d196e72d36065c062956b107a031c4ff81e51b1614dc08f483d8b4601c429988aa823f22cc45540c585a2168c2c3811f03ca085441e85330a6e031403f89bc907b168c455971b116501a600c8173008604ac7ec87e70fba4b1c0348fd9026605bc0bb883d06760ce448d88c31337001c4c9491b923626165ca8007192d131e2d18a39098e2a7453947b18f62328248dd25711fe242c06788cb12362de458f8c152d6e316248dc3850f625dd41f2483d85be20f4b424069808604ac7ec87e70266181c3eb80190c2e09ac0ad8197032a246c187830b061a0ce42c5956b02ee2184740800d00d25134543491b825605cc00c8fd9032a04cc0cb815b00861f9c3ee92c70c0e1f9430b826b0b460e141a082df2bb618d43c79685042a429457280610112284c43b83e5118a23249bf936315d2206e2d1925729362cda044c12b0d0a32840448ae88d0b2a7c1558ac48a734c8c4ce450ba646493a20ac30d03b9074e48d853905da367a080c59b24ae240c9eb8c4281130e14bbd8def038502160038a7a80872c4402181730b4e266c9634043962204ac09987b90c0e0064134826b0b4605cc04289970c2e010c0ad850b12ae02243f5865d032e206c24a86f30bf21a1408082dd05be534c2c580150fe64294964931d10ee111c22481d3082a2a1a342c60705a2) (ReplayFast.packedGroup 6 0x3692233d27b0e762732202d41d02f50fc624486f5136d0f9e22086a328690f3e36780992f050eae024888d0ad90da667a8cf30bc90c866d98db50bc90c161c38be4851b1ef44c5426b948e12e2134c3690ff506d652f80e681ef217493440ef92a2089a063cddb05de3572044c0cf11fe21f447295330abe4fca03fc0df04dd010e021918122fe1cfc8c14043ada61d0c3a691fa800303bc06380430de201fc044878b05a20004a93881f116226fc4cb85a706de228437c826904d604ac00c85f72eae4b0c03480150036047424990e91586034469b8d8d1a8a348c6b18ded1b560264018853881df010c378807f01121e2c1689527103e22c44df89970b4e03bc1b786f90c1200642fb8a37061e5d5c96194ef0922124a063c07f01121e2c00c96fa813f0ce46ca40898002228403f80430dee1bc4135812b036a006404f80f7018e022207bc33f0d65031e16887690ebe20743c7870318ce0b7a04fc019013e06d40f38001114201fc02186f70df21bc439e826904d60b4409580c701ee05cc04487ff0ed21ddc3af8a8b12ae284c40e8ae30c9e0d141868703042a1a2421e98471dc60a3445e40f789e20b44044875f0ed220742ef878f0e0655e416f9435087a03dc146c0070e6103de2d183f0818f006404f81b50002228403f80430dee1bc413582d10256207c03480c70436282c2d38b9915a1031e095809f0032010c000881f00d21f240da81e7114201fc37c873d04d209ac19c93612bb62af410a81cb1dc60a340e98305018e1ddc1e740c781ee031a182c75f008503dea5c80f6851b40448ac82f920d503de91380f72179031e7af80c71de9084e19f898a813f1824000807f00861bdc37882d1003206540ad830f02e6065cab58177013e1da43bb875f103a177c74087032af25dda04fc07f0c2e000402186f70df21bc416885a302560c8443085e5013e545426b88310f6e31c42c593c70fce255c10984cf1575084e2d182130e462b42109c5a3070a521c6cc934b080a29720dac0190369074e1099198839f1da4ba541b58002228403f80430dee1bc413582d10b4604ac30b87770ebe073c3038769103a177c3c78e810e0655e416f81dd07aa06d4146830d109e131c21e81d2851b010c095807f00020b4437b86f10ed220743c782df1d021c0c2ef957903ba0f542d181b12df6185cb6a89570d0e261c0e941b580861d7c03f800105a21bdc37881cf0ed220743c782df02563a0438187770bbe55e40ee83d5023a003400a96fb103e181c30b88a104d209ac2d181a101ce0d24046895718220a3418281b505f226c20eec01b002a03440cb9776839f010c3bb807f0c2e04ac00088a10dee1bc416885a310621edc0e78609032a056c190830f032e55ac1f381dd02ee18d4430930d0b1631c49f687e70b625574489430f824250020eec3e70c6a010c378807f064204ac0e7815b032a182416885a310621edc30b930d03ba1f9c1a0830f0b1605dc43041dd80860b442d1812b10621edc00088a104d61fac0ee8487097a0eaa1f3c043025600040e7819505a2168c41887b700fe185c450826b137e5bec17182df001a047493385572db643a43f3878d12690c863c787fc83bb010c0958001039e0b442d188310f6e228413587eb27b60c8448d41cf82560004450807f04d601a40e781dd061a28e48f18321a13207dc8bc41cf825601a4021875f0002228439e826904d6073c8a99199222a42e47af923103d252e20e7c12b00d2010c2d188310f92000439e826b039e084e796907f26e2439a0e7c12b00d2000451c806d83e26162000c07f008604ac1908001061601b440f834280db01fc000830b00860d7419089ef114209ac40f894d07cd000603f835d13de2284135821300fe22841358027090e0002013c31d03b9000609588a104d6119c0ca80270642203c021881f0ebe1ddc03f835d11421be439e826904d6168c09581b5051a50c416e8015001a5f4c03681cf00021a540cf83cd88920232146c843169a001c16a8bc4804f0c84021881f00fe0f341ae88a10df209a413585a30bee2af418e83c92e3e16940da8027308e05cc2ae40278b4a17dc021875f0eee228437b86f90e7a09a4135812b0b2605cc4ab855d085e009c0db828d0dfa193c22988bd000e2d1a1e6c81f2a4d0c8603f835d0c2e010c09588a10df21bc413582d10b460f341e8830b06420c7c18e860902b6121c1098831126a265c3c592c32dc21f6c51b89bf0036124a49ac5a3008604ac41888a1255a4f6c48dc5a71227010c2d1812b114201fc41886b317961ddc37c81971226246c0798cc317a613fc4ab491b9796168c48980f301f6255c2028b029227168c5ec8ae927fe29fa458c3670ff922863b88042836b06d484f437b889a00d4326849906f521ce86384511c9520f609083c306651d86381881c836b04ac833907b1de21d7c418809721461ffc0da414383ce121c48c814306811a6e10181cc8d2b000432781cf033e0ecc8f491ef1d1644a489f43b388a2113474641cfa20243fc07b8f048003193c489891525fe22140e29589249e0ecc7858f1b000219cc0e743b3838a5624797432f95361e8a036d17f23d63d1c8a181c5012e03dc44191f125ae1d8403691fa84ef16d408340f789322b3c0e2407f82e601fa063c64f249e222c47d86950d3619cc2268f0a80ff)) (q (ReplayFast.packedGroup 6 0xfe42f8816102ee05cc07881011a0e04cc52884a30bca15e42bd84bb25062e4c16885a31fb20c0c3f2821301ca037c11d94c508fe1b44389838306ba22aa251c3f902e605dc07881011a0e04cc9418b930be205842d185d909521b54253848914d63f643dc821301be11ec38988ab06ba1cd41c1410187f20402078c3f901e204060cb82ca81e30fe40bb81730b46040441988370596039406f976d097212342ec87b90c0e17c40b082d10b460b2452384a10e2616c435d84a33066161cb9980f106ba0e0a250c84b1702098454e4213858e084c0d843038f720fe42f881730b461fac514827907060d8c4d689f082030fe40808c8f000e2e2a080c3f905960fe42d182a3070a06840808cdf167217ac2cd86111216232c1f28ca082030fe40d080df01ca168c4198a51106e4a0c18181770be205840b982a302021ecc46141018f72181c1c285eb0a0626043468dff1202242c48285e511ba232c497848309421d6c3ab840f08a21a2c384847b2c4a5d0440e839507c22c540808c7c84933c941248f7a97033be47b682491e392dfe07d8a648f8f1f1c344858717092df62ec96c106de50ba5b9c00f1c5e08f41208d0a8653046c4f88dd51ba60ca4abf8179223e226a194c363046e28ac194426986be0d8c1344b718fbe34ca015c6dd0056270c7db4b6385a21e6c3ce8c71088a11a25afc3952c6a2502136c26d24c209d25a3c0052be92cf602e805b30ce5be2595cb2b217e0bac8474b2b85ea0b9c8e74b25964a38fc72682eb1c752c965928e8505ea39fa592c2e705de3a8a556c2b11589283e26385e48b27164c5564723941e3cc21dec3bd0e450cd619a8af694fb29f427f8a82962f1e0c3bc839096232dcc6444b0f8686282a29cc5f90a712c0ea6392de9417282ca3a4ae384c2126cbc990b0943f2de450f8ca2959f2db416a8c7495972adc9e44ac983e6412a563c38d2d552b0e705824b1cc12af655e90e103d639a255ec1f903da393a2c9c593222a07ac754459383f2164a55dc1f903da3972556caad21712ade55b8e990ef21dfc4db9210956f237c24c8ea31c5a151c6614aada0aa07cc7204aa38f0642aa4e7cf071eb20f047ab4987939e261c131825f1de9261e9c990a68c7b261c91a42918bd25212127caab15460a44127863d20952aae82e90d303e63922551cefb1dd207cc7034a9da0de093c77c4a9b835606a41654a8b9a3a342c1738d1694f7320c1c38c6294d30e1c589497d92fa4f4c12b825d1aa5134647284d092530e1c55a438f8bba014c2fe433592520e3c5628929038600641c2833515d25de46f74335838624a453d8a6902ee04841e1860900320e1429e8a9f19962bcc2d383351aad29a64948a69071e0c9a53dc929071e2aa456281c314d20e146498a6494d329a4539c19514e929a6494838f000e2b12494cab514ba001c53a87f114ba0e744948ae92f6a070a530c19514c924a609581c3070a17dc2f880011252065453296b3269613c42f58add2a2e4f34a22492981e6040c4948a6494bb04ac5624929870a3e8224bc33b0bd2163c92b89010d3a1524494854a828305046928d29092e349a52cd77b15890296052802494ab342469682f11a2d294e6a58e0305e2371a4d3c0e50599261e4c3824b134d28961228d0a92fb28949e9495b92b625f4123823d1a29289e6ae8d5b0bc9289668982511a15283e8c5825d2105282e81480eb044d27fe1288ef691534544454824b048a3bfa4fcce47048a39a2239c7c708e61a224fbc257047e3c624f3d81b2d3d261e4c38f3e93c32074a358a4c939f42ec7b0825d2411272e4f08a7493831d2c3a28994937b114c2278f64936f0184131849b1d3a2b221d9c453076647a24dacf470e7e3d2a4d8c4f100e249ec459405f8ae615dc02f49939f46264a126c24d1e3e098c8b1424d849a092c7b9498b9ba6375c39f8dce8237046c919401fa29a007c125898a934f419c78a825d227526567bc921f04ba435a298c5311329266e6f38d2904ba35aa4cad2af0721264e7628ec1048a3b324c5c2451df52626523837111350fb67a48f4b1d963d0c70583ed1e89046e08d8f4904ba42824c3cf15048a3bc244dca47149a226c118401f803e3c7a49fced1274512161d183e3118223249a1936329ae4d021f8d3cd127e0fc2110c0a32a2a08820f1c43b03c61aecb0d4425884a1572044c48509ea0e9405c8089030a529c2b484ca930317acbfc494db06a0f8a458c8b11c7925162cb8e58926b0b44507491b848e4b62317c57f0c5d0c0e1fd830292270b44505491187923202474c01b194d23563dc922c917b5594110409f8d4e027a458c2a3122122862ca93d490130b045f0431784fe0c5a3fdca53000110262048a26898f1e3c26347a1837209ba3c6ca4100011e1ea70826c837f06fc3c584688ec706ec4f3473b85a22512398d5bb214906463b181908e575e9c47445818b02273a391c0b90e3220221f3c72b07cd1bd61ce87f101f60e1c7d046cf833629d2359c3a9206d1a8e1518275aace09d234ac1ab2e221a54412882903522bdc579819b11aa29d234ac1a9216d164e0f68e568adb53843bc8a4a8abb1be425b45398972289496044d7889a114c73282451c85133e3c387a0898f0ddc9264493958a0e2455a42598926354c6b582591abd124e249825104be36da249cde704aa) (q (ReplayFast.packedGroup 6 0x1c539417982e603f42d183fb02e21f9441893470c0e20dc29e85f72d1a4b1c46a8349068a15cc4ef884e82e303f44a8413781fa168c0b883ff12a104ce0f58e92810b05cc330865f0c5603241fd80fd0b4609e43f283ff106e1df43b286ad0d5e0d240d08ee3000209bc13c83492d1a22ac062801904723fec0ca833105f602140fa8a1281930fec07e82d101920f6c32e877111222e4c3038a5b0be24a0c974898d024b05842fc89e281930fec09980c90fb2197c0d7946d0f465b740eb85f713a5032609980c901fa09e409b8601024a08ec062413387f61e843bf813313e105c61fd85a312bd03260bc83fb01fa168c064877f026e05c43ec898d018e17c441987f704d105c61fd85a32f0d04de3bf83fb0267082c16440c981fa04dc171860101921f940bc817107f6168c2f888310fee04ca171c7e502f205c41fd86a10cbe51b419795fd147504de0bc817101fa104c5a887d90cbe06bca368a3a81fb0fec2d1813701fa0d8cbc388370ee21e82124c6930492091c130916681fb17c44d682e32d1a04dc0d08ab1063e26b4171968d0b4604dc41b87650efa00045748173032a137c498925701fa240434e8549081e255c32c8a12863f0b8c2d18137106e1d943d682d1076a0d0c4c1819500320c7a1dac2e30b4604dc41b87650efa00643d6830b0a8e06542e785df2eb206841da8a7485f72d84003966685c7168c09b88370eca00643d682d105c60d241a2830b1306151a171c2e302b61eb400c85a3026e20dc3b281512f0e0004167838502ee065c17d956b072a299456283df118222dc57783d5870a4d2c2df85bd06b22ad217dc2fb0f410b8e3d68137003200042d19787106e1df40bb816f03620b8c073826f05f70b4417d880b0fe6203c4c182df212a5b5217dc6170c0e4dea171c5a3135a04dcbc388370efa1d94000817312ae168c0d882e32ac61fea171c019000209bc3639464826f05cc3d686070fc61f543d9801900020f5440a82fb101a118c40f87e5135a61a409b80190c4e19dc132861700020c9c15d8df701da0c8c171862d1b021b0498884490a3219044ab807b0ca11bf658d800715fd194656886fd0f1a25fc8508ef10ca2126c07d8cc292ff0be4900896522111946828906721423bc4144849b1611189e4a08ad087ab0bec3d980190fca1eb432883d526c2189a1eacd890dda0f52313c6510fca26b4c3487ad0f66006417d8001103e168c16e800d032e0b3435d903b12fe12042fc862692ff168c4ab84b7116519463d687b30032000440f8607026e1ecc00c86170f5a054417d89ad02e61f8c30394d30002207c3f287d5064e0aec4968ee301ca19444ab492d8cc24ce23fdcee30ca31964328431f8796151a17dc7ad0f66006430b80010c0e05dc0b7831f05be1e3c17d431f8f5a1ecc00c87e50faa0b4418f87f3101e1fd474096d5128600546a6431f8f5a181c3d980190c2e00040b7817705f71794363826e82a303b4a00831f1d0258d209bc1730c2e1f943f189ad026e0beca008150826f1f940b98177034261a43f185a32ae604dc49697170a6e1fea475c97f0f41118e30b815b061e162cab5817725f2591c2319297096d1ece3d6881f02011eb62d189e507b61eb41b187a08f5b1eb41ed87a08f5b0cd42d188310fca05bc26386170f6623aa32cc65924023d3490186552511196632c82f90f5a40d49448ede8ca33b8c5098ef121464284328928894273c0486d90d92192194c94448eb8d8e23aa4f2c77f10650cd60cb83349247248c11c43318662389474282f91c5126b63c592e8833b41ec0ce901692a708e413748dda54e09ba425c76910391fee45989568f670f440348dcc8f1b1bf48048ff912ca40ca18fc31f2801151e40e963530c1095612a8afa818f031c6df44c594520b7c13c430788061f94b8c42858efe0a12157d77b060e0abc0d08b0a855f0c1cbbd8c37055e065c5ae84c50a8e59ec606454781e628fc2fb9426898b0c1cbbd81a9032e2d74619896f151e0e6c2f5977302fe309a183c2ab2ef60c1c0d08b38860f0c1c155977b054a06a466f83d9098a0bdc4b7819717350c1e155977b0352337c2cd81971736042c18344c5aef606a466f838707b25dcc26280f3126233640818197167225bc5cd44c5832e28fc0d08b9b0bee2ce49328cd887f33a348a09101213a3efc1f791f287eb1fdc41941018b4603c4080854707ea0fec3468255898a094c12a8f4887eb03c408083f907e906e62f8836303710fd62a380f10b4605cc57d83f50d1b1f7441b4547820203c42a3868d0be206e40b9871186c60312346c547020203c41fa83f913c9151e0b9810101e2096c1fcc1b906c60fec2f8425b824a180411dcba905e23b9c12d90048267181c51d410187f64a0c24a80f10be205840b98177020204cc11d827b16e629ac56c86470cca5b2c181836715ca0fe450984a31dda42148319081012e1134aca44a385f21c421fcc17307f208f6129823d05f23b6a1fcc17301e231841fc8ed71dee3bec2a3875119b10fe61208ff320e241b42a38751253a11345748f89195e034c23d430384f603145d282ef05e2254a11dc0f10be205840bb810102e60d8c062823b1766094c52a423b8be205840bb836b147604ce2d18607106504069418b7d0cc61e3456c86d712b503c61fc80f11a0e04043fd878c8203) (ReplayFast.packedGroup 6 0x1f5c40f83f70be2002404285830afe174c55f8d971a4211fca32836312d203f45d883310666098456d89bc833b15f42c1911e832703c400482ed0b460b0c0d841658382093a07ed57f2de603f2008c0110ef203c2008c00905da168c0d885f106be0594078835d05da0b0cb79801082cb17c41af89f08123168c40a848e802305cc0b8400980120044176809102ca0d12048c01100120bb4048834902cb207c19a4091832617c400880090b460ce44188963012249bc0b2419382b6004400485a30032064c19c88310fee363c48887c10371064e0cb9397003200441768349058e5bcc3eb87e703260d8c4c8883c832705cc0bb819700322dcc18183671aad063675f8ed505e23b220c5cf7f1f1a0bc47ce408d8346109c046401180220cd20b1d31d113d02460008d048023058c004801102ee05cc46a809102de14f440f860903160f1c40e87f324de502cb5c418b82c60024008817702e6235404885f10002065c40f82ed010a0e140c58395079206343c282a3057a299456283df118222bc45b8193150e166c1ea8af315522a7c6c282f12295064e2d18ab315322a9c0e48a82831b0bb427885a3070a299456296b307be2a9cb878aec8317058c004801102ee05cc46a80910be200040cb881f103a1fccb5c85730b4a062c3c187a08317177c00085a309ce4c6c2ab8e81287646fc5ee8a911571058e004801102ee05cc46a80910be2000429e8609101a1db447540bba2f23eec8f188a321f9024629e860900324db488f875f13e100460cb800902e6207c17687a314ca2ac4b168ae88013065c00885a3106620dc3dc860905da0b44042838502b60b8c2f8800102ee258c04884f1001215dc2be8587031a070c2f280bb259212dc246887f13d6211420f896d18ba2ba4a6880fb1e222aa205dc4f100e222cc9598477007e4c62004caf10b4620cc00882e302b6064c2f8800102ee02442788815136212e436385d9096e203c437849510ee0e544b18173106e1ee43048085070a1d3c15182cd07c2079c463892f02c661a400484490b62304438f80bb031603243a2864f1ef2246c8b2418ba2423dcc3aa8fe901623ae205dc74b0e82435475d8965224500260f3808509e21d3c304817d03161f9c0fe858b033a10c4004800d088e0b7433580fd0e961d040bc84c901763faa0cec1e70c5a191c4f480fd0e961d047ba90d5123613220c5c279098a0b74316800d0861058e2f882cd0002168c41988370f720bb4042868d0fb61c7c10b8c1100a65fb2048c5a3106600444b1817305c617c4000815b106e1ee430482ed010a0e141878193072a203c40a818b01221d3c0b1819d0d1a010a0ced86914b20bea0b1d81b09a6279a048c3850b460bb441b883300220b8c4b1815b061e064c1ca8815101e06740b985f10f720a8c13280912eae61a417d981b158a0f7418288c526fe058c59b42fb870a168c0c58ac50b460e141ee88c526fe058c18f8b3682c7168c1c296b31512228466b409182e6056c16885a302c602443ee820903fa22ac17d85330a6a4c94b2d8917004902460b9816302ee056c2d191bf04f2024417dd81b13ce312475a409185a2168c2998535264a2df404882fb00490c3e0ce85a3106600440b9817705c617c40ad88370f721824168830f031a0ed41328463237e104c2998535264a0cba231c7b90c120b4404285a30fba082445584130a6614d49929509083e27aa1dac5a310660044171830f033a05cc41b8085076a1f7452c80c488270f6c2ef84d510390f6e2c3857d2e0e13ba1dac2e3061e161c2bb896302e617c400085a3108209bc8df8b590d8e13bca8f432f93d60bee20f9696833b168c419801112c60b342d18833002205cc0bb82e30be2000430482ed010a0fdc17d956b0afa067440688ea833b0b340218a8503390bee17683f7059a168c419817705c617c4000815b0c1202141c28395102a062c4c583c70f41062e59c8cdf2d663282008c18b0021070e27885a31066177c4068a5109ce000498d8070802300440cb81c3158900462d1883305c617c4000815b106e1ee430482d1010a17dc2d38893032e0bec0b992c700221a343ce881d0bbe1c0c22086872a3e11cc25c807115810bee40788608023169c340801083870bec0cb81c2863f2c2c59a8b330556163c2f484fd07ba4d243074305a90e0e14532859b181d0bee0cb838514b24e62176c1952a6a001c40d42e382020062146ca111939092674795991c79059609083c9286256940b281928477166c182420f86760a320ebcf3b1dca0bc47bb41af89da1c4a0b8c24902e23c4c178876682f3402c87b82f1224905c678982ef049104de10482c681fb03f409b91d305da412209bc2f905de409207ed0d9200a0bc4849402f805e1144024888d03a10326064874b0e8a435a064d0cd0e7e433a042c17101fa05cc04287d904f102161fd85a3019220c4303816f02ee05cc0b88137010a000400c80fd04f209bc0d7946d26f505c60bc80c902e204dc000801907f603f416885a30fca0d24418883703ce083cafe86b913061cf43be826f02e6039c363967302ee05bc51b94650d9254142f292d306622ecc5298141260105e60d0817182e21f6406487a30b460fec41886070bee5b74042946d035e04dc000801911ba254a0b8c17907f605c43f281c315622ba497e8ac514ca)))) (q (q (ReplayFast.packedGroup 6 0x5cc0038019010a004401d8177118605fc0d8962530d2199c3ee95868003001c4618019000e0bb4004817702e6168c0d8803b002200c4c3487dd0fa217c40008385163e316460a810b0b365adc1d88879019e36e46808ceb117223fc23e8c53025e13c4b448c43059e0184647905f01ce4c44a0884b880632c7c9178c588033001c0188ca2800f001c01882ed001205dc2d1803b00220e145cb8b01173a01fc00c8101103e2e7c6498b6706721ef40e189ec80ff001c00482ed160200c45ce85a3172e06c401d8011010a0e142f88b6d000208ec5b383390f7a01fc5cd881f173e0814bda85eb172a301c3c9806c80ff001c2d18b97070a4a4c03f403185da00240bb81730b4605bc0d883850f9220dc1468007172e2c042cc80af171617ac308934b1216232c1f28031000e510c00c40af800e168c5cb9429172a0b441c285272a2e2e0c057801907e22e445ae84f9054a47e2057c5a3000e2e5c1c28cf1172213e403fc0312d6501b62d3968a80d308e439c94ec8087185c507403b801228e40348011010a121c03680af0bee14f401d807f000201a4008800905da02142d18dd1036205bc0b9826f0d8e24742f2926f0f121b7c3fe82390f8a203c406890f065a0ebc0218afb07b651c440f80c5267a0384c2d91bf17b61eaa062cafb05b222c457a8e2a815f01fc00c406d807601fc0348011001202143d187db00321e8c21c80011472121ca2e945904dd00ee03f806900120bb400c803b0bee000400885a304de1b1c0b98279258e61a40b784bb10621fd43c7890f047100ee51c803b00da001c1538b5c80db2de44c2806d163d01fe03480110be201fc4f68363018e059203fc01100d227b42f8835f06c600440b082d102e605dc12a8bdd033a136c225836f0cc605c488f85811ba237ec5a1406980fe071c042801105da5bcc1fb80690be205841a487d7020205cc0bb80af06c60d740dc836716e609ec4ad8bf10eee058c0628c6101e242148319081292e3bb2078c27d2efa3052062c23d094502be181835f033a0cca03fc01105da5bcc03485f106921f9c004817300fe28f420a811f018a0c0c12d8b5313221b5c38280af0382094c421818d02fe0a0c5a040af882a2ec45d981cc80ff01fc82683d71dd20d8c120904a80ff01fc12382530e22437203fced905f23c3a034c2ed06925bcc0048069131e00ee1c2807f007602bc0038b1e815f2de46f78afc80ff168c1c2898500da2de46f78b9680db03ec0038a57118501a6004806914720aa41588c1480d301a400487b080d30bb41a480110012021439e881f00fe0d243e4801907a201a451c806d2a8a074c0f490b880db439c036911480ff0bb41a496f3001228f420a80af00fe05cc00c80691b8637d41788d44815f05cc00c80691a8637046f9407f8fce073201dc5a30df900460bb80108063001c815401180220994000800905da02142d1803b01e20b0415d868d07ee01fc072817301b200643d8815101fa0c2c51c8593015e32340188503248e19c40aa40af95562aec82290d305f24922018c74b032600c477d82f91eed00c60c9800310be4afc0c5803102f202bc83841939f06400c8058e3107de404a0c5c18b0caa56242c98abd02f20a3c7c1417985f205e475e418ba0b642e4144907082f31954ac482f903d6449207ec001010a03f419888ab0e96075c2648179093600a4057828b03163fb417c8f8282a300ec2d1801101e20b0441b87e70d1a00240b9936b01ca0994000807f1066181c15d82a305da021420a81cd01fa22ac2bc85d914aa11fc25c849b049d00ee008800905da168c01d82bb036103c61768009064d00ee008800905da168c01d80f1106d00ee0c98011001200ec40f854c80770b340728173007502463a5873f23e900ee0088019059a168c41986070012064c5028091072a0044132800105460bb41688085070a0f2c01d84e102a227bc03f801d036e0fe40d187eb0f164b0c00681af08924f1cba18a010ac6001c0e4874b19be2ce43428b88839345148ff8f491d2223dc88241af8e264f34bdf93f9049e09a41f641a38ae616c40d7403b832600241e585a31066203c30380910022021413c87db04ca25ec8df82cd000201fc00e816f007602640d185d90c5e13b416e41a38bca289c6e78d19258a33da0c9c01104ca000400485a3032620dc41982cd0f7205cc4d381a3070620742ef87f300fe036427581c912820b7c5ee41c98b4620dc41987b9103a176c1c18607001202141718151039237dc4ab85b10e250b8e8df862f2dc60b7623f87128347002400881930b4620cc0b989a702de00640d180110032168c0c98833101a20dc3dc860700020a8c00480850c2e072456898690fd6255c4a085770b6212f46bb873115b6093c162c61904d312645f391ec849f0e1466185111bde31e464541c98c2e1f6c961975701da37da0d1cbdd152e25020c9c01100120bb42d180f1858206c2008c1770be203c43bc819300220b1c162832904c234640d141c3833a37ea0d1c2c7058a0ca44f882611a36447a0b8c5a310621e8ca3585f711a905961b58363148e09e44c6926c8023064c176834901e2207cb7982c70f061de400885f1001202140bb817301be068c0b28363038603f20b2ca0d02e210540b28a6683870dac1b182691766098452a41a385da5bcc1a498690fce) (q (ReplayFast.packedGroup 6 0x37a405a8a3516f6002c05087f70bca01bc88881fd252a590cb2986670aa610c2037c0010156017490d90af046e3f4412d8e9f008e001c072921702a2292c0cf8b7b1eae114cbb0885110c6025403780bd052a2054904406f8002096c74f82371fa23d5c055805d2436001c072921708a65d8442c88fb10a24bfc02390af0c9e067c0d381510592292c6f38de9097e130c90f92951b5e444410b866b0cfe1a040e881390d320bfc03740ab8002017490d90af000e07e412c405d8002001c0cf8de71bd202fc31480ab222208040ef81e100ba476c95c87e90d8a16ac1ff40ab8002001c11b8fd11eae42bc01980bf0c8e198490880ab1d3e07ac12a80e3889e1264ac2976081570004055921f04de476a055c001046e3f4400384e32222012c0719217017e198462f820d2422191c7ab90af0066067c03284bf01560a540cc92088157126404a8c23017a219c43288d310ba497c0558c2103560b22137c001017e19849088f57000e038c90b849909c6444462f82371fa21c2414c84c3183e5c3414240bf8002292c003819f1bce37a43cb911104de079c15d820b04f2487c33b80b51b5e02fc35e87d92c8509e600082371fa23d5c04a8279000d09be000800704b2000411b8fd11bd2379c0cf80070f2e44448578f57012a07ac137921f04f3099412a426f8002067c98786e10fca590a134c04b05320caa132c04b05320d8212dc0df000d096606f8e9e84ab039490b424f83ee42ba124c65f037d08f624a80a8846f000406c8274833f000411b819f0492090411e921b0efe425407342418002095211ec0010d16067c124823d1fa256743c282c11322292a11ec001046e3a7c90b84531eae00a40cf82490e7a02cc02380e7058242bc52581f90c9e2d94035921f10b219b415a423781be038411b819f00a209246a68784846f067c02882492b89067e0008275000208dc888819f1d3e08f490895632436092416080d501c63f4490b90af149607b4523876d243e13ac2618299175508f60009111033e3a7c12780df0002486c0cf8e9f231e090400081f10c9a19cc0cf8e9f0e7a0fcc44a88fb0d2e11340709216833f00040cf81ef03e6463c3bf921a833f000411e819f049e486c229921704ab1e0c13a424f80021dfc13a423d800200b4857419f8002012439e806b10b223ec11e921b033e42ba11ec77f0002463c1d5823c8493000416182748483034c7e8423d8eca487a11bc001148a184c525422f821e0aac1f4839f274d073600081cd2a81084e71c825d1c11075e00087870dae29043bb86630e0a25f4b0185f9148e070451d947d0f121554a7b41cd80021c8c12882571df1072684182e722d9070e1688468837325cca7b41af94fa29fa0d6c00108a61d14278826723fa42bc3d2850711de2482080ca75156a4fd4554400d8d2a00260008a4b001204040d68987001a28d41188a2f149a028441893e716bd003600081ad001a292c13a8a47001234ac08081af06ee0dd441889a30af605d42f241af800252c441841ad800200345258009020206b4118836d038603ba0d6c001001a002413a82c71a56292c0d781b9035a28ac07741ad81420cdc0d641b9800206bc13a80090202363c41841af8002006c52581af037200045258233001203bc0068101038720c44ed933a83730004525801b035e03bc004862b0dbe1b7411780011496028413a8a471a5628dc3c1853900164c5c0008275058e082c61781fd1496027449f801b0016079c0de873d0f062c5c4e68493139e4a745719210835f0db41728232801b00045258ff7205200341b6830b046d003600081010012292c13a8d2b038220c4a638a47146e2c8400094c7134616148148137058e082c7fb8a470f062c5c566811f15d22ae40009651071a00342168aca834700044cd825f04c6342a080c829000209d40d183911a56292c40f882b0eda1dfc1638c2f035e1f5c09b833f067204047fb8b2508a607040d681b90b9e176c511837301e2004c0058987042624f42c39833158a302c56a41c18ba217740b0889a837300041c88b2504ea0b1c5258a471a5628dca6e93b10c5605d451d84b90af22a2c4cd94d9306626da080ca47098e28aca6d823702c228dc2f285f90372084c0e0801b001a155c9d898550c5610bc080838d158904060008ab702023d6a0e0c001046e28ac16381bd05c2271c31680130016027498b893d287e4b8c5748ab9071a2b2a0dcc00101d653744e341af8002292c5238d2b2052089c263816d02ea606425d92ac834700042788b1704e906765bf8ae883273ab424e8eb2831b07d429d905083170b641244179aaba05e460e8e3c82f307e42ac41778cb605920a6c14d0fc20d220b9c44925dd05c698e97d282df0a4c38384c317d61c820b4c09502cb00cc28541638142248a0aac6810ff104ee09d85b106f25e7a0a8c02d283104be8c58d312321047e2ba946882033bcc17c8ee081fb479c8ea40f18036291c44d8a2302d21792063c6d70dfd03160009028815f60847224085810a3a9c9118451245102160428ea508a64892042c44f294501fe58f8b79188632746348ca4807735b412c8af880631dc43af9713139100663ee952680231d2c3a8918e8013100c003c27500030fec004800716f2001c1768001118605fc0089487163e325c07d8a8e802300242d182ed0002) (ReplayFast.packedGroup 6 0xaf440f80091496291c0f38607006e08cc52682312a0a028451b4037800224fc13a8825162e207c3c1876d0012292c52386070e7a00343fb8d8f038228dca828aaf2762004c0f289cf0c422b8a008d42b2895003601b8695000201740088037001a487c40a81ab105d0176000803700ba48240378a9f074a1b3a037c05d00de00da008c001006e01740d58821158a023c008920900e31accb908a768023023c01b81ab10420f44000800d243e379c6f480370be6058436c808f00ba06ac410860b143616b403885910e6e1ccc1e9867721d2486c18a89132882187c00882cb059a01dc51f81e301362b4a047c19b006d01c600080370c1601740f3812b00e2286c556827080df06ac5624037825600da02bca7314c900de0008037231e015c02e806f2ef22a4a037c00100ba015c01b918f054a2b1201bc001006e015e000805d0156079c038827100ae065400080ab03ce01bc006921f026e486c370808f1d3e07d4857408f8002488402e93b9011e558c90b84492422195c94c8f56826f000412740718002003490f876d0eca463c127921a80af0004055800d243e01740d880710eda1d948c78057243501c602e81b11066000405581e700de003490f805d1bce37a440a880d1022052c90b88b300e216cc21d813682970004006921f1022203440a80ab03ce01bc02e8de71bd214dc29985b309b204de50e814b059a4f7c74f918f03de4442055c001015609d4000800d243e1db4000805d059a08248ed40ab80023d5c02e806f001a487c74f90af04ea1db416691db0002003490f820b03fa486c88892c5009202540a88fd113ae485a037c001092a02ac7ab800310be4afc09b806e80af00040fd80571d3d04de00081e704ea0004006921f00ba5d1a055c001001a487c90d81370fca02aa09bc765106d043600080bf8eda09d203bc001092a3d5c001885f257e01be857803327e100de006921f00ba1db4165400d8002003401b81e704ea100c0d340578292476a01bc00104ea01bc006807700ae00da03bc0010cea19b40d940378002003402e803724361e0496e91da806f0004095806f1496027401b8e9f001a42bc02e8de71bd2193c49c888311164bfc47d80bf27121a6439e844908a2484403b84810956129408681890bca0fd4929410d8002027402e8de71bd21894bb48045222256b49f4829705fe48241b883ca817f04ac05f807780ee003205fc10d001901de278944080af100c05f40378002476c201805d041210a400090af00de5ffc81c803700ba100c09b800d00ae112423a921b0c9e19b403b4057841201742ce400d800201bc857870900ba485c0068e9f009a02ac02b800708065ffc10481ff026e40e490d9259006e193c33693f1111623ec34b8449089a022c01f921080af00048578057231e07dc0f4921b040e444202bc00103ce42bc02e8de71bd207fc90d81ed22224c34af0891f0d0e0c4c18692b9029e292c04780571a7e59ca0ffc40300ba1dfc16641b3a4361bb4888409b8002112422694532421003600090af001a026c0d991da8137000490b870924364964327809a836700040d9918f00ba1dfc96e400d800206cc8c7805d001a476c105813883a30004525400d800206cc8c790af242e01bc384921b24b2193c33681f908a61a5c48a88d114960004201921b00ba379c6f4809d028e28bc1658a470c5618ec006978b02ce2ca43d385450aa6105c90841b380021a8a07bc4c325b502fe02e8a4e80df00047e890af1eae09d4525806f017e06cc74f840300021e0402e82cb059a300c0f391112b6603dc44741b3800209d405f878100ba08340cfc403059902fe000827500ba02fc0f381b2817f000405f9211243619b4857864f1eae09d402e819f1d3e011c22897612bea216447d84030d2e1cf4165419f800209d402e819f03fe06ce201929a834f017494d419f800242bc90d8f57006609d402e91112b66223c44293f10806293a05fc001243609d402e80ab017e3a7c23582090b3902fe00090af04ea01740fc80bf10a2214c97f88852b6624e488881fd0273100c16340bf800201747ab8979215e07e4023809504ea274405f903907fa04e488881fd058e4b1209cc033012a06ccad9888f01ea20ea05fc001215e07e47ab8047006601ac224805d012a514c05f91112b6609a444784bf110a217449c800d047a14c205fc001215e07e47ab809504ea01740fe8a79053648241f5800d258902ae00091da81531124a29406f800206f47e88f570e12485c261806f1d3e02a490d925906f648448ed8001007e01746f38de90412612c2338a8103da4444538846f2d4502a6000806f1d3e3f447ab9217098600cc04a84e32222012c14c80bd23b6219442e80ab2422126405440ab88e20a12037c0011fa2485c2618f57012a1c24037921b017e198405584490efe242488881eb04c902fe0008f57242e017490884b711be126493d8ad68157000490b8de71bd2198405581e703d644443bf8898815700047e884c30e1201746f38de904ca44441009413113101be327866d0e8a07e422992a880bb000411b8fd1000e3d5c857805d2436193c055825b1d3e039490b84532ec2216447d806f243e4964ada406f8002067c12d8e9f034e001c055805d243642bc11b8fd1008e039490b81510592292c5238f570066193c07192111bce))) (q (ReplayFast.packedGroup 6 0xbdc9ff41d79b5e0742097c1d701dd0006000812e8993000490644c580024caa01dc001007503f600080fc898300044c944bd800222a2136c00104d912ee0008a0a8957000433444a580022c92251c0011515125e000897c8927000458b448f800218f2240c001139d11f6000849688eb0004581447380024b7a00fc001003d11c6000899488d7000449f411b8002046a110c0010441119e00089c0880b000420244638002398a225c00129c1111e000856c8873000455244298002291205ac0010169109e000860c882f00049d5439180020e4202ac00100a9104e00093bc881b000420643b980020ee21dbc001076d10260008a068807000457543fd800243ea1fdc0012dd90fe60008bde85b7000416d43f7800229b21fac00117910fbe0008a6e82d700040b543ed800227f21f5c001126d0fa600093d287cb000498943dd8002437a1edc00122150f5e00089f487ab0004a5e43c780022b7a1dac0010e550ebe0008d3887570004617438b80022ef21c2c00114410e0600089c486ff00044b3437d80021ac21bdc00113b50de60008ff686df000492c436b800229221b3c001298d0d96000956886c70004bd34361800257ba1afc00120390d76000960286ab0004695435380020d521a1c0012c2d0cde0008f32866b0004aaa4333800252c2198c00112c10cbe0008408865b00049ca432b800218c2194c0010b110c9e0008f06864b0004829431f8002358218ec0011a3d0c560008d1c861f00047aa430580023792181c0011bc50bee000910e85f3000485642ed8002481a172c00124150b8e0008f4e85bf00046f042dd80023d4216cc0011f950ad60009148853300048c442978002377a14ac0011f990a3e0009218851b0004750428980024872142c0011eb109ee00091dc84f300046af4275800242c2138c00120d109be0008ef284d30004854425b8002429a12cc0011c7d09560008da4849f00046d3424b8002461a11ec001239108de0008cfa844f000467e417b800205ea10bc00106fd082e000837c841300046ee420780023a5a100c001242907fe000918c83fb000485941ef800243920f4c00120f9078e000918a838300047a941b3800238320d7c001215506b60008e9a8357000472a41a78002475a0c4c0011cdd05be0008fce82cf00047c8415180023f220a7c0011d99052e0008380828f000470e414580023ee209bc00122ed04560008e86821b00048ea40cd80023ea2065c38b18dd02fe0008986815b175c0e040ab800240740eb822681431234456409b800248548af82452195023e24493d8811700043c3400f8002003c49b824b1449021e0af932480bb397c8db8c8c809b11142c5805b0d11012e3b691cc803b427400082f323ad002600088250ffe0034004801d0096207c413827500021cf4bc3876d309a0b1c02e8aa31f2242c40b784c3009a41a202ec001058e01740438ea11c3a3a6c365866d09861c6c4938b571c19021e00082c703f224e444588fb010e3f4c7e68453225d021e00081f9058e011c04381512431021e16381f90dd1017600086551f9e487490a86cb1eaa0d9424d86ea8097207c004804b00a20174ae2808a80970004025801d104a1ffc00690531f3e209c00380010e7a5e1c3b6984d221e444c886866d0d96130c38d892716ae3c1a02ec6071afa366c3e286290c6a1a1c04789a30b9e176c02e8a712572287419180ef00c61e7a02ec00100a2021c04d8aaf00b9026e2d4983a810f00f40a28086811f0004028832506260c7480e80ef2bbe4cb43cf408b800235f448f97411179012e000808b04ea00040e3801d104a1ffc39e800d0eda209c40f984d011e012c7e992190bfe273a025c0010d96012c7e6958f1d99023e0008f91009642c2045c0070eda0004412877f103e0074006812b309a022c0f68aa31f2242c44358ef2811700047e7921d242a21ac7aa40378002553c8c681e92159007600080bf000209d4000801d0012207c3bf8a4b013a01bc0458001025619a48a396ff28620d0a00ec0090e7a001c0868037025600742878001001a292c037807701175784a1884c080ef00048299113221a026c7834037904e0b1a00ec0070f06000401b810d000e1ffc39e800d0efe02ac0458045003a2a8c71f90ad08a6023a00ec0a100021b2c056829706a64c0444188f900ee032c00e9204819713cc4b240ab800242c490c921d1b0e3a82045c001006e043400387ff0e7a003452580cb097e0134045888311f2028403b92191b0e487203bc6cb00ed02860008ea11d36383404dc6cb2b1d022e00086552ffa564c706404d80022a8c71f90b1035a42b201bc001021a001c0048825001a013401b8aa3216213c4045877f089242b4047d1fd121900de00387830002013408687ff0e7a003401b92190d9619d45258f5301965ff425f888311f21c6a01bc001009a04ac08680070012209440f877f1496032c312808b11e217342ec80372a964ef2045c08b284a06ba01bc001022a01bca18809d037a181c2d98727087611dc60880370f7e199c58740778cea1c6a037c7f724dd01767fb830d2051012e02593ae806f08e43b4936c8013000413a8a4b057a291c3b68783001213ac2738a2f013a516cbc540098002209413a82bd103e00245258a470c0e00dc0668a2f028e059c3fb8a372a0900de000882504ea) (q (ReplayFast.packedGroup 6 0x287a0a1c12b02851836095869a8c0304ac50b438382560e0a2fdc12b147917ce095899e8be304ac5b544138256104a2e2c12b248d170e0958bbe8b8304acb0445bb82562f5a2dbc12b237916ce0958fa48b5f04ac4a045ad8256573a2d4c12b1781169609588348b4704acc24459d82565e1a2ccc12b0ed516460958d06868704ac1a145898256316a2c2c12b1785160e0958c428af704ac644456d82562c622b4c12b16e9159e0958c908acb04ac64a45638256323a2b0c12b168915660958bc68aa704ac58f454d825630f21a4c12b06911526095882e888f04ac419440d825632921e8c12b07a110160958c1487a704ac5bb438b82562de21a3c12b068d0dce09583d2868b04ac64f42c7825631620a8ca4709d504ee0958349068a0854186831308e502ae36b93b114be002c00d89cc811b207c3d14023804617442ee85d70bc601fc04686ef13a6022a046c00700ff04ac3bc8023274a149c5274023858e1de434a813b088e008c277889680470b1c22388970d2a023416386650dde1de41db813b088e207c26380ab067e1f9c3ee833913861f243b88337092e12b40e6835d0ebe12c439e85af009a03c4095813b06e60e2c32584c7081a010424b835d0046041c20d808908a6129434d8405032e05441c6807e82a3065c1bb815116d205fc5ad4151849643d4361815086ef04ac03f42c783a2291c310812b011a001c1618a4e811b04ac0468527095a0b1c003408d811a04ec3bc84470683291c310425f8c2a04fe1d584ab027e097c55d413f89560eac55582632386381209ec9471b9104ee1ae8007092e4c72046d31b0ef20232097c5b111c50236095931b0baa176c2e7869501160234594889706ee13bc279812f267604fc9cb8340811b022c1db931b0cca17542ed85cf0d2a04c459488970026039c2d7837709de1604279812f027a4b340468c11087a04ea0ddc1bb2df2251c6ce4407823e16c4c1585871b390af60958830825b207c0968ae919ae337461683a7032e15345ca412d903e15242b0855301f60e9c0968aef032e2e5c93a810b018621b41f180cf28f660f2096c3a70dea03ec2ca82bd0d6e079c3e4873d29f217a4932893124ae1e643ca88ff1202240c9a1869d26fe152c09684070ad6159440387ef0e121c5c2ac8975156a2aa453a884906720f0c1c04559881e2024a72808927fe065c5c545498a9203ec2ac454995d22f5466b8cdd185a10a42a445598aa615642b0cce315ee49940cb8b9e8ab30e9c2ac8bd915de23340618197172d156693292571216232c4668a87032e2d322a9ca9f186649940cb8b5c8a9323342cd94872f7513466168b0b052230ca040c0810111132e23d8088877b201c402856129ad06161d280b909fa1c3ca2b81850306529c2b485c309950d461de85c501720ef41a891c70b8221f42b384d08a8b122429cd4670111063e281966320ca2602008c0110f5105160c7814480131d7c00443f18e1e13e46bd9449125616ec4708d72859b04ac166948c8113154c04483f10a7232f440f8cba8113022465c40b7a7164fea044cad30112065c5c14089816e311c2a285490ab20e8429882ab152a15642a483a112de0224a0245598aa632d22abd70f0b6d02de05b8539197914de1cd8cea816f154c2a2853717062b4c2a480b72cf6318a05bc549196a181c3fb80b702c20f1410b8ca924ca17ac6588a8f0a8f17dc51b80f3148e28fa2a2c545164d14e62a385390aa706a45694539825614e42a4454da4e202244b74539996a14e453d92708a7314e42a4c12b1905151e29b8b828a7314e42a2c1a115a514e665a8b270a6e14e42fb8b83075249c44b7838d01e628fa29ccb8324ca32c21f8c3f10a6f065c56943f197060b5465a427382560e34125810d06720b1a05bc16102fe17e450a81a1164602dc0bf827319bd02de29383f1195a306408581610bf205ec079944b017221ec43e888126fe23944aa8bfb1966207c05b8cb684e705fc60c817f02c20684591810b0bf205ec4ec882d196e32b43fb93690a2609cc96442cb82560b2a29ac16102f514ce09588370f820022298c1110a3b166cb0945078256141a288c12b0b5e1aac419450f8af218ba285c2ab28e5141e1a4948e83df00dc0f781f7064904be09784f386f21f741af44ef82561fdc41841d9825607640ed834689cf04ac206835e83730b4425d81b906bd0ca60df832889c717f467441b1825606c217bc12b192d0b260b085f702f50afe09582c8856f1f64077415782560d0207cc7c513c103d6554896b15ed022607982e905e613841c682f70352065c0d084e30f9a28fc2f380f5166a2c0459b8b2d0b1e0b5415f8b3b164e03e447986b50b624a345998089161503e659b8b390c22242c465880081eb03cc51f85e70f9a065c0d480fb01ea03e466b8b9519860b5466d815719b2543c48588cb2f4a30b20abccd7056e042c2cd950f10ea17ec47f80cf11c2055a15bc3a9103e33720abc06105821cf40858a2d14624f0c0c283e302ae02cc023884701ce229c28e852d199e32c4a2f8067056d138e1c38c6b01f629a2270c387071a17dc51f817b02b605745b684e1035231bc16a8c7530d24b0c3ee908a89c30e342fb8a3f1251137e8cc8e7108a2465226dc2d10026002ca6e832a89b317840bd43cb82560f2a26ad1e923e6127430c44d3857e) (ReplayFast.packedGroup 6 0x17dc29e83c30242056c304805706722a1c52e805928664ac41da82ad04e50166089939702022bcc3de81210c12224c02c8057067201c409385f70b4e018c1e1897714ba0b2498180f3020a03fc4b98207129a24f44fb82a306d5044e03e8aef02022bcc02b8339150e01c40048af714ba2ad4494839d0fe25ed4102883f07be4cbc57485eb01e623142b58add26fe545c9dd808880fb1a5403e410180122bdc52e810115de1a545788949153d043657492571216232c086410180121f2430582bc80e329940388a65034a2bbc02b833b067e2aa40898a8680af002402b8a9f02022bc434a82bc8203015c579800915ee252452e405780ae01f6578800915ee297454f82af074e1c341f189d91182232453a934326c6066c1de8aee80af002457b8a5d0d2a2bbc02b8aa900fa299408085b515d2495c47f890b1196046453a95d5189a2ad423e840f026e2a1c35b89cb02fe4a34bc0413780122bdc0868a5c823301f4530410d919a2a7a03ec07d15d2002457b869515de297408697b515690436086869515de01f4574925712021a742f4859b024e015c55487bd14ba0f0c0ce92fd0522152c3c993db01124c0c228844f0d6e47c43c18380821b1a54577807d15d2495c481937f24ea29d203ec1270d2a06c42d385f70a7a015c55487bd0d2a2bbc00489770c12056c090889300fa16cc54f8155021a0f0c6ab87cb0a21043652e800915ee0e9c55a8929040a0f7c086827b0b7e23040a28293116e0d6a03ec15b14ba015c554869515de002457b807d156a24a4102883f0bd603cc1b28adc80fb048430483c31661015e34a8aef00122bdc52e8057150e044c2cd807c822729740048af702022ba42c7807d890a0a9c54f405780122bdc34a8aef00fa2994089810115d2163c6818056820329940048195020229d2089c00915ee16fc2de84cd14e501f652e800915ee3adc55a81610d6e1ed41d1869515de25dc2cd8c93067a043c1c684f124ae184457485e70bd6169c56e87cd129615742c085550fd5002652e8009155201f45328071103e2bc454f818715de59e4464936324ae26044ae8ae915ba5d9c044407180e22bca03ec0091552297454f818715de166c03e88ff1206242c45788fd26fe232ca65967915e24bdc2cd96a505e2455a03ec18715de166c09386110bce104c0c38aef0b36297430885eb15ba01f457384890bce495c574800915522a7c1cf80f301fe25bc4388a7512522fdc1bd407d830e2bbc2cd86110bd62b7492b8ae927f6002455484fd09f22bc4044830925ed00260048a5d030e29d45778a9f074a01f454382a70226299408bc10b0a39044e03e82cf15e62a7c52e8a87054e002453a83a50f8a046440f85b50676067c16683c5125204da03ec00914ea061c577952114ba2a7c40f82af001229d452e83a50302299440f8af1030e046457781c7022e513cb9c807d0112257448588cb07c224a41c687f702260f141f641c782062ba492b9131121506060048181030f20840c34009838e2bcc0ca8a650336090c00441c7903e2bc41e4819b15de258c059819514ca04843e2860714ba2a7c157824b067236240e3829d156a0e641508ae705da18b44ae832f88760222176ca5d156a242c46589292f990a8627e870f27f65f54150429d81661f14303974107f61c2410e84e5053a5f54316424b94ba207c1578a9f0792066c577819514ca258c09087c50c0e2a1c0cf824b07322ad4ba083fb2916523c27287e50fce224c2c58ae91aea36cc0f9829084970f244b181210f8a181c8bc8da904961f9c2c589292e8213941fd42cf950e0bb454f87c9030e2bbca4087c9030e2bbc3e2860714ba065453282cf2f5d0bb63e48a5d153e0e641d28ab514ea065428342cf8b4225dc46288c90c464d8c04492570c224fec57485eb09e226ec56e424380e206c41e4897714ba1f24558832f156a0b3c3e48071036229744bb83c915620cbc49485330fe61fb455a87c50c122bbc532926326960434b5988c1118a16fc2f58235069213c445b937f06b22b7439289bb05e20bb48c9808880e306940ca9482801329744bb87c9024e1684038855715de06c4a148ae904862bdc1e4832f12524d2c17285332d6617ac11a8009151a51b4a9284f110062b722abca5d0f92066c0c38a752dfa2bda038ca5d0f92155c2cc819b030e01c22ccc395024e29744bb87c915de06c4a148ae9065e2bdc212c3a7153d0cbe2fb853d0c12058419785992e820ccc47682350e520b5c21289e28aaf297455a82cf87322a7a0c3c695030e2bc2117c0230df105f69e3808882032bdc5328a5d02fa08bc55a8101070e0cec3de811911760b3c2d6422f8bee29940818534830f155c0cd81a514ca1a5452e8a75030e18ec55a4187834a299452e8af306660b3c1178aa905ae17bc5fd937f118a061a2f7c0f301f617bc574422f94ba1ebc1178a9e8aaf2bcc0d28a650d2a0e5452e819b14ea18ec55a83c5155218642ab463b855e55da2d5c5ab011118c61c693b28303049c0d8410f821e0602317d37f30a61f32316c95d24ae02249968ae889ab08b411589a087670ecc8f842c5858a135209ace45035a0b9c09a4151858203640a846278f0a28cc3d0412b8256570a0a6c12b029918960958ac68c3f04ac5af46198256296230bc12b1621184e095868c881704ac205460f8256))))) (q (q (q (ReplayFast.packedGroup 6 0x16945044129a6fe115ca1c812883df187c0a841c79df63b041f98ee8836b095c12e90808363169c13b41ab8aa63f5c9e78582827f0d8c16d411f8f7a152208dc67b0cee13b207cc3d309ea13fc2b4939f011102fe0b0814a80470b043bc80230f061dfc06f83ab0722007c23d808908a611340d5402381be071c0d8876d0f060b043bc82c303a2008c3bf8197034206a408f80bf036a04fc5a9842e817f02fc0e8811b14ce207c07c8346823f02fc0d1835503a2047c4f082bd080e04fc53341c78582037c00f41b18ef20b040e88355034626240d8862b0cce08cc1b6817506f106c61aa81d1034606c44c441b583a200fc12f41b18ba2173c523870b146e002c020823127620db41bc84f32a09021604284ca835738441318eae834b17e4011940e82a305442f985f0832b008c687415197f21f3c2f8414f8bd2500a08cc397075a158207bc4690e061e6c3c840b1a20a47fc7e18e9101623d2206cc4470167181c0d5407f88a23aaa03bd19f08a246a2014c5a7086625ca00fc01f005226ac0a881950166036403f826902ce053c138807702020cd432e8119064a0a2c5f184bd0932025407b897110c9046600f807f00ee0654080865d04f20c7c0a88797023106461a596fa829f002408c80e5032a1b5c00f81511542040203fc1b500fe06540a8801f032204040d2814f2505064603f81950dae0544550414f8dae007c2578523011206c40d68181026d01fe0a8811900fe02cc01480d909820024123801f056a196c4d5811901c6039419a40d981b20462059c1190166053c06cc15101b20b2a059c11900120394014801f05ba06540a889ab023204040e0844f0112197402380b3062a0c7415f879703ce1aec193806b03222144aee8284832b0544014801f13560464006819500ee04041c889b3089e235c42c81c703de11ac023807f00d507be37682bf064e079c40941c7801a26cc46b8859089e09840e3846b0dda0afc19281e7241d071e329807f01c501de0a88077023106d60f7815182321e0c0a8419585ba098413441518232007c3bf810080ff079c15f407781ca0b2a014c463023200a436b80770eea2a8203bc0290232007c080877b044e08dc03b8131112e06949418447095e506a03bc01f00520464080877b059500a60d9800d04c2096200fc009023200a4161807f003e07443bf8077038e04fc0ca407780520464161801f09261db43c1877f03a20d5403f853d040a01dc30a8b530e16262400681b503a20b0c06c815108d6130c5e68bab09360a6c17142058a7a046401482c3003e1dfc1aa81d100fe12ac20b8b4f0c2a2d4c18d8319242610ba0e3c61516a64c5a0dac28504c209d2014c01f023206d40058041016a0d9c07280d90352071c1c881d1046a111c30987d90fa2207420b83ab06de0d7c1808028838f06a40068119046a61a40e341b5836a007c00681190352111c0d481c703420744303810729ba150c0ba893a838f03940d08197038e4e941b241c78ab62c1c31f9265238906d600f800d02320a8c2fb81b5083606a42db8b07032e068431f91c5163a042c2cd86430c6203cc29a41b58112007c006811901ca06a40e8839106822c1c28284ff198d007e0e381b52506106c2568665003e19940da80c6838f06d433281c7086210ac00584ad0262007e0448119066a118c2298b93003e609c24741c7836a071c256928283df0b2c08c41c78cca06d40e384b1040a031c0f742058bb617542f18ad883df06d40e38119040a16440f74205883e057c0ae83bb119e2a6c11a9833057d07be1f5931c838f4a0c0dac7790233001c0458009023206d20d8c30505be114411341ad846e0a5c228830283571fdc0b08ae48233002408c81a503560fa422386d7095e0d740c041ab82324a0a0d2c525250504660d280090eee04620d2c6d70012297c07387731541067e290808883372034223410d831204340ff419580ee1ddc120409d850220e4983407780ee002404e808b0233039c52f8626813b040403b8009032a039c1db819b0f0a022c04e811907f25a9c02080ff0a9e445a08cc07700120404073819503361e1433281970232067651f85cd0bee1c2c21594672be5066e3af8006832b008c214407780ee00220c0c98906fd01de160873d0eda1de424983ab01b200a600680770c9206042358453090200a45d14187835200220c0c1ab051a06b41e0814682b703640044155903e31da0a6c14d0fbe5b0448c8ced28450516003866300b104de3bb8446824333542234119800e4a8404541138c0e111a087c769057904362288298806f00dc0f782fa820311ec264808881eb14b4044407da4063f148f78f4b0932195c9a2407188a20222031d3532d11016600396e90115015e3ee98688013002457b8a5d00b22aa402b8eb71569015e02b8ae900c601f4577406380e216540048af700b22aa43da8a5d0746324c087925680af002457b805915521ed452e83a300e2015c53a819b15de166c649838d021e18442de85eb26822b74317894e80af015c02c8071024e0404579815702c2002457b8aa90f6a29741d1897718d203d492a8d6f15de4dfc17486952e5a602c99a81290112157c03086bb0a3e59fc56e930515cd0166038812700fa06c403e8aef02022bcc02b8339150e002457b8a5d021a002457b8a5d084a044c0808af31dde) (ReplayFast.packedGroup 6 0x10a128c28d00a60222103c2ad034105761c3855882ab5d04021412b80a60f32093c74f0f0a0682021c2c7030e31bc02192571216232c17481970256049c5b788cd16a904f619782cb05c504ae1bf833f030e31bc02192571216232c17481972e9e1b34093c18718de010c932835c81fb1724128404398d60c141bf85a706ba049c196837b01ca010c2bf812b0b1202241838dcc80870dec072832d030e31bc1bf8155060a169c2fb82e903ce010c09e817b01fa4d9417188870a1d03f62fb832d008604f40bd810506fe0ba40f385a7060a0d041ac818718de05543de82d10a7a065c2aa87eb052e0ad4496894701de5becb67878f0bca124413c81ef01f904f61bf818718de05543de82d10b4e14f417481e702be05740b698692c524b0c16f813c80870dec072832d06fe061c63781550f7a0c1416885a70bee0d74093820705be010c0af85fd128e0a344494043865a0d7409385f706fe169c182837b01ca081c16a834106b22fbc0214207a6ca168c265404386fe169c1bd80e5060a0d041968359030e0b440e886c7146e010c2658089053a0c6c22340438bee0dfc2d381d10d8e28dc19682d1032e1dbc3ef82970e060f440a88043040d0dee1bf85a7060a0d0419683590bee0fd4073800907090d6601180f507ea039a196c30506fe0ba40f385a70a7a065c1ae8067065a0684011881f06aa0f447448cff28465132196c2e906ba019c0c38c6f06fe169c2fb850502522572182c37f0b4e17dc93582d105d2079c1ae8127030e038406f808b000e1b5cbce89c3060a05ec07983592c7a0dec1e682d506590dee06f80070116004cb72435985a2270c2d3853d03ce1e6c2aa81c3067a0f34028805316e235e210cc33904310cb6637819706ba2db4b438c6485d30b1c0c38c6f032e0dfc1ae8b6d24ca31ac1ac832d05d10d661ae819716da042c5dd818718de0d642cf915b2c250d661bd808306820aec1bf826902aa0ce410d412d825a06820aac15506b2153219ec2970679067e0cf8785045e132a0aac18702aa0b1a1c0c5cd09b10dfe1bd8197159d065698d81950df1003e063800e86f7061c637437580ce2574282869112064efc9bf845b27750d8e24482cc86bb096c589435b865e0b2c276432d832e0cb4155975116a90cb61aa81a085d317dc196896f01e605ec0a9900705d20bcc27043598c16055461f4355903e05421a8c0f509950d06312801e8477172c2ee817a82ab065c5b6825b18de0d04589823b18d205521a0cc6f24b631d219fc81f03410cf614582e486770cbc276423b84760cb41578302865b065c5b643258a7a00a218fc281065e022218ec08915c20b8a18dc28b0e0506860cb81a12d510b3619784e880130b3400442cb8596002203dc07b001103d607a80088107020c004407580ea0022040c08100110c662938008862b149400443118a26002206dc0db00110396072800881bb037400440df81be002206bc0d700110386070800880f301e400442bb85760022039c07300110306060800881a7034c00440d581aa00220cbc1970011008e011800884a7094c0bb430986da135211ec23d223100c61d984ca802f005c018403b826200ea182c5d7071d0606303818086070e8429841c98392078a154c2a907e106f64118114815706f405540e3806a038a0f9cac3003d073e1b181ce829f163c0a740a18bf20282078c54301e100be0f9802e80db1ef40364021804223a20b1c37502c50bee224842a85e3112421842ef889210b2176c4490d89022623f808885cb11dc04442e388f2022216fc42301110b6e28b808885ab106c04442cf883e0222166c52301110b2e28c8088859311b4044407b80f60222161c46501110b062308088856b117c04442ad8d720222153c6b50111020e041808885431aa4044429d8842022214dc41d01110a5e3528088852311bc044407580ea0222146c43f01110a2e21e8088850316c4044427b8b4e1d8a13cd5bb0b8d09de204840283530cb41fb41a1973609e4004827719ca208466f81a902fe0684639967b167106a65cd827704f233944108cdf035231440048607198e068459c968911fe240c067937f26ba31cc3fb8161078a10e493289590a8e33620d4c00903522e6c1d08cdf04b62ce4157853084f3002416a81a919bd09deb968b9b19ce2fb4b5483a919be59ec9328d0112b249c46398cd901e60e342fb8a3e84eb0fec05f83c524a109ce2e0831906362fcc239411d823a5f82138c73d046909a635d808884c7022429580088267441c09990a284c32cf40f0425f8e320d420ebc51503ad096e0d08008825304a448142579c8a44048a091f514063d12073c0e7001109462eb817a8497181c3e1858a803b00748174247a1960bd4921424386225cd2104c2091ac60bd46fa42419cce11342298e64815f457c8ae844f1cd101de23d8089015e090403b8e74848311342298e72815f11ec0578088842706d42288213003e094412b8e04836b09040da89ff1e5d090616e826904a60a62057d1a91cee113c8d0409b803e026c23d80891cce0914057423d847a1f9484e423d83d61f9488042378a0214141c6857a8467007c1198237089e430c122915c846f27e400f423389ae007a118c389003d089e1c6801e827304e401182be80e33d8c7098f6b08f601c2103cb2b05ca096c177823c840b)) (q (ReplayFast.packedGroup 6 0x20c04580f100de1bec37c810f034208d422385bb05025d040bf8d9d028631b42b0406d8c0e049c1db85f9018201b4128830509960b3c14d84a90bfa22d2036c25b076e034c03a83d7010601b4ba08d7d02ae050c871822322fa460c1328fa680db0edc4d78607024e17e406092f307ae010c0378d0f101e1fcc14d82c100da0a84a3083232aa503066d88db30e8a36ea037c5f924c2022a036c00122aa07643a29173069a4672029c08b05b601040b6822f0cca061c12d83b70bf208d422380dd025e181c98e806f03361fdc073827700a601b426d812b05a9029622180c109d101b606984a9076e0f5c01e85f9010619941788015014a25cc11780c704561b5c29e81a1015203cc4d7818704b6065c11a8113263a60fc03686a701ee111a036c00100da06fa196c0070952199412ec16d00820c6c17d95bb04b90c6e18c8023063608bc003431b8ebe12da17dc187001217e417d84c5096a343c0b685d90e620a2c33b82df05c90bee12d82cf05aa0bec2a1810704750bee1a086d105aa0b3cadd800906860cb40b882fb06361cdc399836301a60c1218dc34105aa56ec167832d02e20a6c1b28343063617e43f9881710d25eb4b99434f80862ebc1d88b4c865b061c0b0832c8687061c16f4341801217e425c931b274a17641a0432d863656ec004829b059e17e419685fd0bc64e9403a8be304da056c1b18515072619dc02f8304865b0024196931b0683006c398432dab760b54167819b02e10c6e00483b71a76056c1b142fb901a1062174cc2d19ae2e5417b8b350556045a170c541052e070a16dc5f90de643aa15cc2f51fcd0ade2f289b9101e0f420d3c36f0fca069a150c7690d120a22147c08301cd0a263b487608487199433081268247090c9f0858b0fa6100208fc1230b161f1408f427981de15541af4239957a38dc564907082430d9c08c40f5a5725be2005c00b01ea0024090400b81ca0fbc003808b0cca1b5c97682fb001601042fb8a3f047105ce0038a3f0cca05ca12eca3705e1058e0b184c7146d09263fb827482430394003866500b1000609080010ea21d24144424592261e6c0e14219a6160ae2052c5fd014907ce30380a302c20dc41ea4015802a03fc19541bf80860e1c17185831fae4dd41c541bd846a111c10c870282f3006c25c848b038504ce01181a0822b11642af845c821f270c08740dd93861da42a440af8066132ca1b91ea814f05e409988150db502661e28042812f02bc2654033814e382c01981a1012e39b471e80991d1e062c3a8864f02ca3a3406d80951c35026604c8e911c7a025c7368033034204541478e930e923a3404e82f51d29027632e87d900b20c5411a4099812e39b4019809d0341025e04c80971cc2029c1338e91006606843a0874b1d260a84747409d8e861d34749828f1d1d00ce04e80330379027601180071c7a39b439e8e0b014e394cc3187710ebe3a3c749864f013a00140b24033812e398401180070dae382c71e80331cda1cf4053811506023a241ec80dd1112221496588a5077e0ae470d81e7212a062a06ece0b022a267417a8e8f1d2a19f412440a79c16045412e8e3c812f08740f9821d0116025c10e81d08133039474640978576026408a86d11c1638f404b8033014e217c95f82f51d2a198c3708e8f27e205e434181be81333a4c04c8e8d01ba008c0d08745048a3a3a04cc09901bb08740454099843a037470d82791c16026444e92cb014e00cc71e424585b6045471e8245043a33e467b82b70046382c0e880970cba029c3cb885b295e394a15bc21d056d0b6e71e80331c150ade73687a10e920a9e3b881a0854319dc36e8e3d022a0bd40de82491d2906fe71e81bf02290a3e00381150da2197433b8e3d037f0bd474a81bf037909e670d8e610e0e3a4a120c4cb015e0404042843904f102be12080ae84f74a0c1c842018cca1bfa0ecd16d069a465a090c00104021d1c1474119824208d2081c2a705b60c7a076c235088e0a04473406f80de111a02dc0530866039a00bc05b020617d41688a6325a224949b2897301da15d400d8635002e08d2076c63503b2076c25d405b803618d4a9287d90aaa249416881050c6617d425a85d3003618d4a92897316c6251c076853d0f76154422289f300b6014c19284891a1e040c026827b02ae05e45db80e725ca012c05f80850232010a13dc0e70e020aea00dc01b0cee19ec9fb802b05420cb40d08007041a0aec00f82e909f60e4205ac1870469006e314832d034209ec2fc93a502f60e441d5801b016a119a13dc02b01d30aec003402b865a0d0425b81d1000e4e942fc8621279a0d94020848d0ba61764319862905a2061c12d8239046a111c3dd812f037600ac13d974106da055c15b80410c521a24026831a8057174c2ec86350c520b44015804b128e03a417083ae84f7010424685d30bb218d4319862905a20ebc92880eb128e2684012912d04f60d221a0c2bf000d0cb6011800686370a2c4b982f084f718a409787bb0c6a11143448051082a016c1a1827b05e2022200dc4b70026006c24684110e750c1e7f28fe10e7e3f8a0ffc1ff236a0bac8b740ed85a203b44a3933e84670a5c182409b813608cc265430585160222174c38d0ac90b8e534855285bf0a0411a42c78aee161c17242ad8cee269214ec395069e0fec0214279869e) (q (ReplayFast.packedGroup 6 0xffc02080210c89005e02986e50056000401181a10546065c2fc8065009a17642e985df0bc212a42448ad904b6061c15d826704820e54047804d0952019400085e10bb2014c01185f90ba62b6413385df04820aec1c0815b030e096c245848d005600ec1b080bf002e265c05f8241004e017c234871502ae00cca1b81b680bf18d413a8446802f17e400b8973004e0ca402f9364809b019402986e5005600ec000802303420a8c0cb85f9096a096c0c3815b287a01bc16d82bb04ce021c04880a9008205b4178853d01fe153c1688a1900fa164416885f9096a153c29e89b9009a160405a407d85a20684021809b00fa0e542c481510b5e0a2408f86870f8d026e27d8505165e159cb3d8b8c81231b941b387cd03de023e03e84fb0a0a013c2b3407d808601f4027895d0b2e315447f8691019e2d34aff8b0480fb10147eb856505521562037c1a10bf21bfc00f86d300de05ec0b0804303de032c11885050aa633ac1c5406f808205b41788591146d019606f800080a700042fc86650cba1bec25a8a4701be026a015c00100560a6c25b865d0097037c265402b809617e425c84b705aa00041c0805304b60b3c24693a52636006c08393d101d6052c03782bb03c2012c25b800105764e9498d85f909720b5406f838100a60d84167848b0ba6176401d8023034200ac02e82b505920304a03402b8096000415d81870bf212e4029825b0076008c01581572e82111a015c04b096e000415d93a52636061c2fc84b905aa037c1c0805306c2056c167848b0ba6176401d8023092a00acbd681a1021e24b40588091136a427c7e085ff23e1014e36381d08097061c01d85450002008c15181970bf2125402984c5096a343c07985d90ba6178456c825b02b6037c15d84cb113201940f782350fb20ffcb1e804b008601f40ae863703fa09bc0b38259035e195c071407d80860ff4036804305c60e1c9b98fd680cb000401185f9030e014c25a85d90bc2174c56c82bb01be132c44c826702b6343c01d8495042e0d2c26582bb004608d43ec83ff00ca01f4019808f0c6e0ff40f582f52211023e833909d04523e3a03ec0a70c6e01f412b4065a3de3d0c001885b25ae3ef41e7913e80a70b5416780010046014c0b080650dfe1b4c007859102e101962fc8001004612a4029816101be019416d8235088e109c11994c480cb15bc2b9857701d9014e16780010046014c097823480a7000406f815b04b6010c16a82cf0076151401181a1032e17e403280f302f60d9c198823b01fa054c0f796e500a6154c1c58fd70aca13f467540538086008c0d082a304620aec029804f05d2495c47f80cf00da57fca83951a80a70684223823507c21ee446088c90376033c9b1805324ae30cc6688183172d019616a840f00460a8c0cb804a80a730b41ee82e880970684025804f029e30b466781851729013e0218b372aee2e5a025cfd7029e0bda01dc00100460bec000803b0096056c047404b8002008c2fc803b279a122425a86650da219bc15d82ad014a571413395bb06fa070c2a087f3263a037c0b0815b102a013a01dc001004617e469d80651b0200ec33b858d117e11a201dc0010046360439b80650bf200ec406804b02f609742548178809700040ad802300ca1cdc06f804b02c2057c9d2873917c60e4c15d804f809e12ac2c9829d0471013e5d7804302ba0f6a01dc0010046019425b8d0f17c6099c06f804b048100060cb85f9030e000418d80dd00a6131425a8d0f02da17642e984890e6219fc078803b03ba034402d81b1046900ee073819700a613142fc84b5091203c4000831b0bb205b468787310d0619dc33f82fb0ba603740c3803b034209dc07b81a901d608d41f68073009e016c6bb87e7090e00465db8b4d022205fc5d6858500222f3a07bc001063617e402984b509124732078d5f3007a039a029c001063600ec00386d101160f1c000831b0076001c029832c81bb000418d803b000e1bec492848d06620974029c5db00a500ee00386d100760804492403b8076022a060c9c30cf21afa000c001000e112c00085f90dae4ec452381a50cdd02860e681b5089a0cda037c13104d50006000808a80db0d2c366838a80030b6c0c385f9078e01bc25a8d0f0aba1b1c08c836d076e0b6c03784b70df615740c38235088e0284ba085f9096a1224492825b032e4f4406880e7007a01b431a87a700020a0419e40018bf212d4244892501a215740d082350ba617641e681e70d4e000407787e70c1a037407880c101ee113427d850522463fac13f8c2881ef3f948678f6f012a094a078c7470e92091a06ec1ff01ba1d140e440dd818246cc22691ac818348ec8d28751246d01b60c3825b076e27749a386130fb201b4b6883cc8143005c07b406f82da0b6c0c382430082001c11784a9046a111c03782f10a7a014a037c607076e065c2fc806d052e0b8415b828880db061c1db85f9024e030406e80f10bfa04ac979806d032a1be405093b1011501b60c380f101ba049c060812b00de068411a844705021ee4036412b81ba0edc2fc832b04b6241a089c22b008503c603a828d033e0b7c04440dd80f60b3c26540c18ae2181c2bf8447045e0b92037c3b70bf20cac2fe812725e601bc2ef8d0f032a19bc029406f876e17f409385f925e60cac0c38197263a028426582c7004a) (ReplayFast.packedGroup 6 0x2e841458441088a28640c284d1050e3f52042c00100a25a4c3438d7d0c6a13b410184bb037208841a9816329ed00a6019819700c604cc0738001076e001c07a804d010a12cc037813f29b24a2c1048028806704cc03e80068063052c01980af089e00c2061c187032e2e5c00081972702096c59b802702b2065c5ad810b1866030c0968cd7071a0a9462240c3800217dc0ac8133004e338c168819900c600bc0bd80f3018623341ef8bd9071a01fc08181710b3e58f499a879b0f3a313c08e84688207020c081419982b23344671825f186501fe00b807f0f41056619f8001032e4e02031c18704b6065c031815903323f5a0aec001198905660ac967b033605660cb825b1602065c12d818700c62e5c0cc83870339018e0008b5d02b205745858c2700c630ca0aec15d0736183a0cdc001030e096c5968b370bd6607c9a7819b167506761cc8001032e1cb2027c04f1fad018e03193c283370cfc59f41998002158c0cac5530716018cb5b4185800213fc0c2418d8002165c5fa82d3030b13e4660414982920d1a0c1c815002105fe3018607002105e630e87e304e105de2d582e480131cf400440238696008a021c73d26a900ae015804282e71cf40eb41218e7a04820b8c173008505ae0f9804282cf1cf44d241618e7a14ba0afc73d04f5040e08181a082331cf408c415d83420d2c1aa415384ea010a0a8c4ef0085053e139804282970d440d040bf817e010a0a2c73d028904fe0ce804282770c2402140f981f20682097c73d0409016639e8058825704ec021408d811a0682093c34b24a501a61a58068824b1cf4157411f88ea010a08ec3e7034104460d081cf0085043e08e804282131cf428a40f79dde010a07ac7b7034103c639e8c7e81db1cf494140e38e7a066206ec13f008503660b5804281a31cf45bd40cf8e7a306a065c73d1e55031e39e969c81831c5402140b5937e0682059c73d303902c639e91cc815b28fc02140a9808626a40d040a78e7a5b9a052c73d2d35027639e92fa81371cf4b4240978666010a048d36d0085023e39e9294810f1fdc021407f8de2068203ec777034101be3af81a080db1d740d040658d6e068202fc69f0341014e39e8734809b1bdc0d0403b8416010a017c161008500861b68042803f0b5c02140118e7a111a004d4d31349000e70c8fab08a23eba000c0030002039407080210012007c0038337095a084a001c04d0002039400386fb0de6022c017800b076e0384010831903420c54004800309be04dc087838300d2024c008803b1d523d7c85c81f502ed00ee3a3807e802348943a392268007000407280070de6022c1e3816d009a1bec253800b032e17e41db80e100420c640d08009062a125400881e7042a086c18983010b820f2c3b480b30fee184c01d84a3094a000c42f92bf00a637f43a38df880a711440e28d66807715e42be856f1b5a0da419092f11aa5004600080e504b603840108011031617ec48c40118002039400386e5005e096c0cb831903420c44004831509e2004401d8042802300040088319062a0f142234011832e000418c81a10622002418a801107950136000831106321cdc40a8001062a002401080e1001600bc18c831101ca001c379808b078e05b4add92951232085425381970bf2036c0d084df03362ebc2f282ab1a6a16a42b0403b80761a44582804d169900be000800b032e0394070802106220c6418a800701161bcc37d83c700a6017c48c8447069e000418a80090632008407080e5032e019418887350d020edc3b4816d094e17e40d080b30fee00442b7857d035a0bfc2ac83d91b6636b41b4802f1ae901961ca8383069d017e02983b7252a111c1ca86070706212c14482350bb61a1c1a7818b0fce03d2029c395076e085494a84470706212c0de85ae809f08945cb404d99d62f6201dc03b17b23f5c59b8cd10562167c46c403baade5edc47f80cf007657fc636838a80772c14158855280570c2438e4023808601b4171838719d63f5a010c00101ca17e401080230bba175c2f1816104d9008e000808b000e1b5c32e8319062a08d43f2809d004624d40038001011614a433e80db01c21b94345831903420c5400484f100565edcab78905125e1d4c29f8baf031a14ec677402b8b763682011c001062a0c6411a87e3088e181c3f280e104b6022c00386d70622197437283b7032e1a2c0d0800909e2036457287f30e06250c33e867b0496042401185bb011e013c2e24023af6e55bc47f80cf00460634019402380862d3498485588043000418c83150042022c22386070bf202b424b8a6b000d00860728000801f039c52f800e80370c2c0ab4017845a010a007c01f00ee08fc04b40018bf2003c25c80010046068401d8187002e00840e886c7057600ac06f93cd032e111cba0801100ba006c0ef402186de17e425c8a47049a119c25040178bf2003c25c84b70056000401186610036269415d8a4703a1003e00080230056005c2fc8021030e014c00782bb134a18d4133816102f60924223400f87762e4c448800f0b220492010c001002e014c01580230342010c01082bb041a031c19a82310a0a009e0c38fd68043000400b80530dca00ac01d802303420a8c0cb82bf05da269416d82670f7618d433d867d27ee061c0ad80870042096c0474021872a07bc2d78d0f06ce)))) (q (q (ReplayFast.packedGroup 6 0x1a2c724845324d2217c42a97612db22aac28482eb2125032604680c902b63e62064c08d001a0bcc17a815b1f0a02bc7f74085810a0234278923d0192003417982f5208e02bc9254053811a02140298a3308e1014e042808d08e2001c046800d034613c434586dd148e034402981808207114c265405389e2037c30d806f02560b34140830500a5020e049808d09e204240af8083020628cc7d8929d1e69020e345840f09e21134265815f010604e20afc68b081e13c422684cb01be042404680930c9a113494c8f34821311343268093010a03b413392991e6e1a2c20784f1089a029c084832f05ca05dc140806e82b3199405440b5a53e059204ec665013a02d429c400f8306003a0a8c17f001d053e0bc800e8013002400740438086003a0a6c173001d052e0d3800e824304840074001800205aa0a4c167001d0516007800102c104fe007800102bd017602e800e82770dd4007413380020bba098c307001d046608c800e825f000418e412d801e00040a2412b801e000411b4129825e003a02cc00f00020162092c18f001d0476285800e819303240074111824a003a087c981001d0426084800e81e303c400740ed800203b400740e381c6003a082c0010c72003a081d1ab001d03fe970800e81fb512400740f9a8c6003a07bd64d001d03d647a800e81a3034400740cf819e003a065c00f0002032a077cbfd001d0376acf800e818f003c00080c681b30004b5340b3800202cc00740b18162003a051c001014503164ae800e81875f7400740c18d1e003a053c00f0002029a05fd683001d029600780010149027604e800e8137000404d800e8177213400740b5801e0004ad440af80024a2a047c08f001d02b63a3800e81571b9c00740a980020d5c00740a189ee003a04fc501001d024e3a8800e811b1d2c00740858e8a003a03fc503001d014e029800e80fb1d4c00740798eae003a039c691001d01be138800e80db000459640658e1e003a031c759001d017e155800e80230044007405b8eb6003a026c001171500fe0ca8404806700046134029a98602fa007c0290186182c0078033067e065c12d83768067030c30580290063065c307402b8002158a012d3ff01f6154a007c025026600a4003800f0062156410d8065005500c6153818a801f018c099800f00fe001c026803f04b6065c012802900620d242ac814d01825134aeb83490d0e0c343f3814e80630ce4015c0630186182c099800f00fe001c026803f05790096007805b00560094007805b009a00c40618063026601fc015803f076e00a4019809f016900ce30580c101ee007c3c984e701e624c417b403184b6065c0308029018600c40318133001e016c026802b00660edc2fb80ad011600f407f81130276251c01280f513f500fe04c81108067000412d8197001e018409983b70052030c03183490116044c01885f7015e02b40b8807512e500c61c58001290e21d42a9402b84b6030c305819700520ddc12d833f0802000406181970052182c007833f0c2e016c12d802b010613fc026807925da079c06980e1001e00a409991e922fa3d147df82192be100ae06980e100c200a40618d7d029200ac03784f509fe17ac30580f9067621d42b6402b801e04cc8be91011f7e228c15391f0801f016c000802b02660a9c03e800f0cca1c1436b808a805700045da80290186182c09980e101a60734153808b00de0cdc36b813101561c140498243014206d404192871b36170c01881f103ee3ba2014c0010052016c5da81330056038406981cd01160a9c03786d702620cdc3828093048602840da828f250e366cbbe803185fa3b1c781911b1dd900ae11380298266001c0998063032e096c0148033005600fc073805f018601b4153803080db182c15381510255017e00083b7000e022c026811300be0d24036817529b205c44b9820703a901b60008007009a0d9c09f806d0255017e01780730082587402f407380020134be9813b04f100fe015802900b600960268133076e018c017825b0186182c0458113007e0d240398079004a043c07f87a3018202a415e403f805e00fc01e80fd00bf0d9c1c0931f018900fe089804d128e04ec077835f099e1e8c07f89fa805704cc0038033005200fc04280010266039c1b5804d0f7a0edc03185f70b4e03dc056808b016a0c94082805f060a566c97680af005500fe000804d02660edc031808d007e072c976870b0116005403a8113004902360468085015f1f74b1e408d809a00a4099806300fe0edc04280f7015e017c05a4085810a0cfc061860b04b6065c096808c815f1ef41db85f70b4e5894935808b048a03fc089802b03b60092046cb01160a2cfc58589d51199021600080290266018c19f80c30c1601fc12d819700ca0ce402d804d011a01840418597010a521c096861116022cb459f8b0b166a2c3447f89d51bd6134c1f04085867201942fb85a7048a04740c6818502520212046c133043502165808b33167e097c585405b8266001a014c25b00521004099806300fe0edc061860b000e022c15e804d0226181c0888769004201f4077835f011a5b042a8805b12e500a609983b704b6065c061860b00c61f2419f85b906e60364003808b009a03d401982a700520184069806f010a074c05d8157081601e4057807301b902be1db860b0d12) (q (ReplayFast.packedGroup 6 0x22c36b80d30166132a01cc09d000d00c608d8148805b15e440c40298056488c915849d1eb9005602089cd067600540164027870e005e013840d006220847eb819704b6005a012c10f0055005e015803f002d006601580b90175005e00b80270032061c1a240198062005c4108fd6802f00c402380ed00a6021c3dc8019004a005c04c8155012e029401c80eb0cba1994107963d27a2041c01e80292b8a24642ac4029a70e086a00bc04700a600c43dc8019004a03b40438017016602a401c802b00621994b1e80a70c1601fc2f5825b27a207940a185592a2601840d54017808e026c00c80ed00a6021c00b8152804b021c0768013018e005c04c8028803300ac017801902f6096c2fb802505ed00660158047003202a433280b30dca01fc0cb8381021e23fc48288e1125e012c045800500fa0114028404b81ca012a00cc02b0062014c3dc80470da2024436a8019021e23fc470805080a7009c206405180560e2c20280bf0ac9011e023802b00fe04fc026c0e5000d011e0238006809300ac03f8e790a36016a023c02b04b6065c08788ff11c201fc01882a3057603940ad80df008e384c1c58553080a15642cd80bf00ce00dc2b240478056065c0878903277e23fc470807f0bd600c41c58553080a15642cd80bf0aca00dc07b806700e6127408a4037805601fc2f58281065e0d6c0448709006d00c60c38030808b1c2400c402784b6009c2a940378d1603e2013c027006e065c1c5403781fe1012019d62902da032a015c02b032e061c0ae8045009a042c2cd8033022200da022c25b00d900e604d826702a500de1d29612806b0f9402c808b000e191c002830f02de05a417c402d808204ca00cc2cb0a71004e33180a8800b00d400c8005000603b4133812d006e004c005802c8027004c07682670006001400c8035025a193c0fb816905ea3dc201bc0ed0c9e07dc0b480ad05ea3df2016c0ed04ce04b401a80050c9e000c0fb801902d21b5c01b8039038a220c44292ff114a0fcc01680451e1100de0768267025a00d4002864f000607dc00c8169011e033c1658815006e00e617a8f68806f193c0fb8169038a114444288a5005a0384707403581da0014327800303ee00640b480ad00260a140e0800b05ba071444192ff07e60c9c04782cb08a203840d9402d87b20a0c15940198032038407680190016001413380db005a04b401a845105b20bd47ef4035803203b413380db025a001401b8146805b03b400180ad000a07dc00c800b01b600d413382cb011e00b40a3812d006f0bd4711402d8c9e24e4016888910ae02d403580491d8500d63458e211fba608c7698b472589006636b868b006a006400280ed04ce004c3458037020204b409a82f5247100de36b8158806b001407682670026034c14a812d0571001636b800502b2000c05680ed002600dc8678ef9218200e482c8047006a3e5a023c0d30009011607180a880730144ae28203213900de0708005800602b4076800500e600dc005887301b600e404780cf097e011422889ab1dee3e541df8815012a011c42d90b510c60a0c05e40459c2e09647218e05102a57c472092cb07b20a0c5214039830e051425f803908a2385c70283171c6900e682b8ef7062e3e5201bc0050dae004c722845102b24302002c6d70d16001400cc1590995001600180ed04ce002c16580db000a023c72880191c2e390c7028e35006b00d426e83be80331a2c4d580191d823e1c01b86e31f2900de13e80b11f250066286885110a64bfc42e83bf038d001605690c71c963e6c77f803503f64aaa001c0ed04ce004c0019083001642040028e3908a20b2c05180db01da002c8408e3908a2098c09690891dda354c6aa8f8b24d2217c46980391fea00640ba9546803307a404d8137010e203c0c8907f069a41e2002c0ed04ce000c00980e12105000e076800304ce004c798800501c23822002c0ed04ce000c0098f3100163cbc22881f92bea011c06d8ec6800703b436b82670d16006402280190c9e03b4133868b001600dc001864f0d164b140b289192b320bcc17382f51c4e39ac73d80eb061a4cfa001c0ed04ce00640058095000a000c06d8faa800b03b413381f900a5000e04a80050d1603b41338019001601a406d800280d303b413395f500a7036c70c403787ca06240868299168e059200cc0ed04ce04b432780ed04ce004c3458019012a05940f3807303da02041dc834902ae0a0401b82f505ce43bc1869174806f093c12a81e3006e0b0c95c401981da099c0098019019a035c0f14019802603b4133801901c23eb200cc0ed04ce035c17a91ae8027024c041801301da099c36b815921020a6417a82e7234e45ec00c916a808b056403b4013800e020c0298085011a004c7b390c50c9e011406a95c71fb6447404a81ed02c9011604684f10d16040c757401380a60aec0418085011a004c77e80df1c2a507c02280492b8a3c32009c0530576020c04280dd011a003406480950026193c962816500e607b417a82e700d2571c1608291010235fc8829127024643e2034cabb1d22142474140138192025402982bb0106021436e808d0d1602bc802973d10be215406f8e4901a2114c86c97610cce5b6455585092b8a033c078811f0026552403440af80a6023406482bb015e436406f80d18106014c042808d001a) (ReplayFast.packedGroup 5 0x540b6804100aa008a00ac01106ce04641ca801502aa055c00e402180260394037828101be04bc14685790b0e00440a8825b001a065c151806300720b442fe802302420e5400a81d10042044c271402384b605d4a6e81d1024e000200ac04f004600949a480148027015c0068007006e036c001c0e101161b5c00180b30026421401a82f5236900de00380630072022c36b8003016646a2006c04501da00dc0064039807200fc668406385960012015c1930055005e08b801680c302dc00b405f8a6e005a02ec303002d016e08e801680b30b1401540578222005a02ac1410055014e10f802a80a34ffc01540478bd600aa022c0ab005500fe050802a807b027c015403980fe00aa01bc38d002d00c61d28016805b017c00b401587c2005a004c0570039001601c815b0056005c0cb8005030e00545cb807f00720a8c1ad870904b6037c08781251602241415d859b125e2d3401b80c117390016002802b013e065c00a82a300121c24016868b030e018c499936317ea2e5a016c02b00121c241518197002a00b415d8187024a2e5a016c009002a1c240cb802d169a00ac151809f032e01cc91f8f6b030e096c06f849f007a03f457f402d80560a8c04f81970dca061c12d80df00f224cc9b18bf5169600f457f40098056027c0cb80150c0a00b40ad84ed09d6110c2208483092200c437280ed05760e040f0800901be03cc64685ed133225cc5a440318056056c27584ed0882110c04f8197002a00c4098803f032e078406f805d169900fe15d8105148e2d748b08293248900c6015815b09d6173427684350ae6027c01882bb148e1282018c02b0d16065c00a80310ede061c5cb8b9517ea236c4a240098b0e15cc32e8008802b00e401f801501da197415d804502b600c200ac039030e056c00b802b007200fc00a80450d160a8c04f870900c624cc9b18bf5001e30cc1d2922b01560aec014866100610056015803902b613ac1c0803f0b9a061c1ff82d1002a0b12022c039008a056c19d40458072056c01f8677008a061c01c82cd0b9a17642f0849100222054408817b030e18142ce83ff029e09a43ec826102fa0b4409e80410252015201fc03f030e011418f806e808b037c01c403f830e00e40ad825b0546011415d803f0056027c59b8b050bd603142cb807301fa03dc4818f6b0e1212749df845509d90116015809f027d00fe01580170072037c01e809f05462ebc5ec83a52f9500f6015809f00e6019c7584039807200160158017013e001c04586d7000a02cc08891a880730edc0c3803906b6039c166807500f61764248838112e65eb4008806f102205f201cc039000e))) (q (ReplayFast.packedGroup 4 0x1b940098031030e00b4000803d04b6001c00581d1043a002421b806501720a7a004c00519a2005c599400784b6000c37280130062061c000803d0012001c014815b01be003c00a83ff00b100560028001007a04c403880b9005600540338b328013000c372804c8007004c01680010032000c004804701ee013400ac005000e0aec5e840098006004c01681870032334402680048007004c01681870032002400280e504b618040014009806200b412d80088027061c000803d172e011c80f8905125e003400a80130dca016c5c84013800a18140c38b97008e000480f8905125e00b4005825b160204ec5a682bb01c200543728013172a03ec0284015830e00045cb825b160204ec0748b4c802717dc0238001018601245ce85a7006500060c38000801300e4668806116650006031800d00260394037828100020024053858d0136096c15d803929ee00541b3801d06f2006c08c40158026037c07280630072003409a806f0502000400480a704b60aec15193d101b20784025823d0d162f645d78bd101ea2f52004c06f02a200e42fb80cb02da0022000c06f0022004c07280630072008400a853d0bee074400080270295008603782810026037c072806303a205340218304802b00440a8825b0026039400682bb032e0a8c03180390042) (q (ReplayFast.packedGroup 2 0x38400180070012065c5ae805700ba3004000813b175e002c0178005028a0044037808702aa026419c803b0e5e007c108400b801200040038197000600f402f8b5c800b000c6198005032e001c0018001007a015c6158b5d00a6017402f870901de05546004009800630ca003c25b1616000e0cb800d0006) (ReplayFast.packedGroup 0 0x61c00280e5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36880 : (runProg 6 (evenMask 217) (s36880,get4 s36880 0) p36880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h62 h64 h70 h78 h80 h82 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),(R Z7196 u82 82),(R u1 Z3 1)⟩,⟨Z1022,Z4572,(R Z7764 u28 28),Z1022⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6668,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z185,Z3467,(R Z7427 u82 82),Z185⟩,⟨Z1155,(R Z4792 u8 8),Z1155,Z1155⟩,⟨Z1889,Z5757,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3759,(R Z7525 u28 28),(R u78 Z496 78)⟩,⟨Z1371,(R (R Z4935 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨Z2783,(R (R Z6944 u70 70) u82 82),Z2783,Z2783⟩⟩,⟨⟨(R Z747 u16 16),Z4056,(R Z7648 u28 28),(R Z747 u16 16)⟩,⟨Z1517,Z5281,Z1517,Z1517⟩,⟨(R u107 Z2236 107),Z6402,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2885,(R Z7043 u28 28),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3296 128),Z7240,(R u65 Z31 65)⟩,⟨Z1063,Z4636,Z7792,Z1063⟩,⟨Z1771,(R Z5561 u87 87),Z1771,Z1771⟩,⟨(R u49 Z2490 49),Z6745,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3543,(R (R Z7449 u28 28) u82 82),(R u65 Z237 65)⟩,⟨Z1173,(R (R Z4825 u8 8) u87 87),Z1173,Z1173⟩,⟨Z1964,(R (R Z5784 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2660,Z6853,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z557 107),Z3816,Z7557,(R u107 Z557 107)⟩,⟨Z1399,Z5022,Z1399,Z1399⟩,⟨Z2087,(R Z6070 u70 70),Z2087,Z2087⟩,⟨Z2811,(R Z6967 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4208,Z7668,(R u80 (R u78 Z814 78) 80)⟩,⟨Z1578,(R (R Z5325 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u43 Z2252 43),(R Z6454 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7092,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,Z7278,(R u65 Z70 65)⟩,⟨Z1098,Z4708,Z7834,Z1098⟩,⟨(R u107 Z1827 107),Z5662,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z6785 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z333,Z3614,(R Z7468 u82 82),Z333⟩,⟨Z1243,(R Z4864 u8 8),Z1243,Z1243⟩,⟨Z2003,(R (R Z5821 u62 62) u126 126),Z2003,Z2003⟩,⟨Z2677,(R (R Z6886 u70 70) u82 82),Z2677,Z2677⟩⟩,⟨⟨(R u80 Z604 80),Z3864,(R Z7591 u28 28),(R u80 Z604 80)⟩,⟨(R Z1460 u90 90),(R Z5194 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6186,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,(R (R Z6993 u28 28) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u26 Z894 26),Z4312,(R Z7692 u28 28),(R u26 Z894 26)⟩,⟨Z1602,Z5375,Z1602,Z1602⟩,⟨(R u45 Z2309 45),Z6502,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),(R Z7132 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z141,Z3378,(R Z7409 u82 82),Z141⟩,⟨Z1114,(R Z4746 u8 8),Z1114,Z1114⟩,⟨Z1867,Z5721,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R Z6808 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3680,Z7496,(R u80 Z397 80)⟩,⟨(R Z1304 u90 90),(R Z4884 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2035,(R (R Z5866 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u113 Z2726 113),(R Z6908 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z3984 u8 8),Z7619,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1496,Z5247,Z1496,Z1496⟩,⟨(R u43 Z2213 43),(R Z6316 u82 82),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R Z7012 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R Z985 u87 87),(R Z4420 u87 87),(R Z7742 u28 28),(R Z985 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5429 u62 62) u87 87) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z6576,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3094,Z7158,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R Z7205 u28 28),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z4584 u62 62) u126 126),Z7772,Z1032⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5535 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6719 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z189,Z3495,(R Z7432 u82 82),Z189⟩,⟨Z1159,(R Z4798 u8 8),Z1159,Z1159⟩,⟨(R u109 Z1918 109),Z5763,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,(R Z6840 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z512,Z3763,(R Z7529 u28 28),Z512⟩,⟨(R Z1384 u28 28),(R Z4971 u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2074 u8 8),(R Z6034 u70 70),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2787,(R Z6951 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z752 80),Z4088,Z7653,(R u80 Z752 80)⟩,⟨Z1521,Z5288,Z1521,Z1521⟩,⟨(R u107 Z2240 107),Z6414,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R Z7069 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3307 128),(R Z7248 u28 28),(R u1 Z36 1)⟩,⟨Z1068,(R (R Z4668 u62 62) u126 126),Z7803,Z1068⟩,⟨Z1776,(R Z5567 u87 87),Z1776,Z1776⟩,⟨(R u113 Z2506 113),Z6753,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3559,(R Z7454 u82 82),(R (R Z269 u8 8) u14 14)⟩,⟨Z1208,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1208,Z1208⟩,⟨Z1975,(R (R Z5794 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2664,Z6858,Z2664,Z2664⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3825,Z7567,(R (R Z586 u16 16) u28 28)⟩,⟨Z1407,Z5029,Z1407,Z1407⟩,⟨Z2092,(R Z6086 u70 70),Z2092,Z2092⟩,⟨Z2818,(R (R Z6972 u28 28) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4224,Z7673,(R u80 (R u78 Z818 78) 80)⟩,⟨Z1582,(R Z5331 u87 87),Z1582,Z1582⟩,⟨(R u107 Z2272 107),Z6462,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7109,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,Z7288,(R u1 Z91 1)⟩,⟨Z1102,(R (R Z4716 u62 62) u126 126),Z7844,Z1102⟩,⟨Z1837,(R (R Z5691 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z6789 u82 82),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3618,(R Z7472 u82 82),(R Z347 u87 87)⟩,⟨(R Z1249 u87 87),(R Z4868 u8 8),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2017,(R (R Z5835 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2681,(R Z6890 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z608 80),Z3880,Z7598,(R u80 Z608 80)⟩,⟨(R Z1465 u90 90),Z5202,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2176,Z6212,Z2176,Z2176⟩,⟨Z2850,(R (R Z6997 u28 28) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z941,(R (R Z4364 u62 62) u126 126),Z7697,Z941⟩,⟨Z1617,Z5383,Z1617,Z1617⟩,⟨(R u109 Z2313 109),(R Z6534 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z7137,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3388,(R Z7414 u82 82),(R Z162 u8 8)⟩,⟨Z1130,(R Z4768 u8 8),Z1130,Z1130⟩,⟨Z1875,Z5734,Z1875,Z1875⟩,⟨(R Z2574 u82 82),Z6813,(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,Z7506,(R u65 Z434 65)⟩,⟨(R u26 Z1313 26),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2044,Z5903,Z2044,Z2044⟩,⟨(R Z2756 u62 62),(R (R Z6932 u70 70) u82 82),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4010 u8 8),(R Z7633 u28 28),(R u109 Z663 109)⟩,⟨Z1500,Z5257,Z1500,Z1500⟩,⟨(R u43 Z2223 43),(R Z6332 u82 82),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,(R Z7020 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z990,(R (R Z4508 u62 62) u126 126),(R Z7748 u28 28),Z990⟩,⟨(R u80 Z1654 80),Z5476,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3098,Z7163,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3242 128),Z7219,(R u65 Z23 65)⟩,⟨(R Z1036 u82 82),Z4596,Z7778,(R Z1036 u82 82)⟩,⟨Z1742,(R Z5542 u87 87),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6724 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z3501,(R Z7438 u82 82),Z193⟩,⟨Z1163,(R (R Z4815 u8 8) u87 87),Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z5769,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R Z6844 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z531 43),Z3774,Z7535,(R u43 Z531 43)⟩,⟨Z1390,(R (R Z5000 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2078,(R Z6052 u70 70),Z2078,Z2078⟩,⟨Z2801,(R Z6959 u70 70),Z2801,Z2801⟩⟩,⟨⟨Z764,Z4112,Z7657,Z764⟩,⟨(R u78 Z1553 78),(R (R Z5296 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2244 43),Z6426,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R Z7073 u82 82),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R Z3313 u126 126) 128),(R Z7252 u28 28),(R u1 Z40 1)⟩,⟨(R Z1089 u87 87),(R (R Z4687 u62 62) u126 126),Z7809,(R Z1089 u87 87)⟩,⟨Z1781,(R Z5578 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6759,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3574,(R Z7458 u82 82),(R (R Z273 u8 8) u14 14)⟩,⟨Z1219,(R Z4851 u8 8),Z1219,Z1219⟩,⟨Z1986,(R (R Z5805 u62 62) u126 126),Z1986,Z1986⟩,⟨Z2669,Z6869,Z2669,Z2669⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3830,Z7574,(R (R Z591 u16 16) u28 28)⟩,⟨Z1411,Z5038,Z1411,Z1411⟩,⟨Z2098,Z6118,Z2098,Z2098⟩,⟨Z2830,(R Z6976 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z828 80),(R (R Z4246 u62 62) u126 126),Z7678,(R u80 Z828 80)⟩,⟨Z1586,(R Z5339 u87 87),Z1586,Z1586⟩,⟨(R u107 Z2276 107),Z6470,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3011 43),Z7114,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R (R Z7401 u28 28) u82 82),(R u65 Z117 65)⟩,⟨Z1106,(R (R Z4730 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1853,(R (R Z5703 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6794,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3633,(R Z7477 u82 82),(R Z352 u87 87)⟩,⟨(R u26 Z1255 26),(R Z4873 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2022,(R (R Z5845 u62 62) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2708 113),(R Z6897 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z615,Z3884,Z7602,Z615⟩,⟨Z1471,(R (R Z5220 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2197,(R Z6300 u82 82),Z2197,Z2197⟩,⟨Z2859,(R Z7002 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z960,(R Z4384 u87 87),Z7721,Z960⟩,⟨(R Z1622 u87 87),(R (R Z5401 u62 62) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2317 109),(R Z6552 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3079 128),Z7141,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3434,(R Z7418 u82 82),(R Z167 u8 8)⟩,⟨(R Z1145 u70 70),(R Z4776 u8 8),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1879,Z5746,Z1879,Z1879⟩,⟨(R u49 Z2578 49),Z6821,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3707,(R Z7512 u28 28),Z455⟩,⟨(R u26 Z1317 26),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2049,Z5978,Z2049,Z2049⟩,⟨Z2764,(R (R (R Z6936 u28 28) u70 70) u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z703 78),(R Z4036 u8 8),Z7639,(R u78 Z703 78)⟩,⟨Z1506,Z5268,Z1506,Z1506⟩,⟨(R u107 Z2227 107),(R Z6344 u82 82),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z2877 128),(R Z7025 u70 70),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z996,Z4524,(R Z7754 u28 28),Z996⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z5497 u62 62) u126 126),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 Z2357 109),Z6620,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3121 45),(R Z7188 u82 82),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3252,Z7232,(R u65 Z27 65)⟩,⟨Z1040,(R (R Z4616 u62 62) u126 126),Z7784,Z1040⟩,⟨Z1756,(R Z5554 u87 87),Z1756,Z1756⟩,⟨(R u80 Z2476 80),Z6736,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,(R (R Z7445 u28 28) u82 82),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z4821 u8 8) u87 87),Z1167,Z1167⟩,⟨Z1956,Z5779,Z1956,Z1956⟩,⟨Z2652,Z6849,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z548 107),Z3800,Z7544,(R u107 Z548 107)⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨Z2082,(R (R Z6062 u28 28) u70 70),Z2082,Z2082⟩,⟨Z2807,(R Z6963 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4190,Z7662,(R u80 (R u78 Z806 78) 80)⟩,⟨Z1574,Z5306,Z1574,Z1574⟩,⟨(R u43 Z2248 43),Z6438,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u26 Z2966 26),(R Z7078 u82 82),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7261,(R u1 Z44 1)⟩,⟨(R Z1094 u87 87),(R (R Z4701 u62 62) u126 126),Z7821,(R Z1094 u87 87)⟩,⟨(R u43 Z1802 43),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2514 113),(R Z6781 u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3591,(R Z7463 u82 82),Z320⟩,⟨(R Z1227 u8 8),(R Z4859 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z1993 u70 70),(R (R Z5812 u62 62) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2673,Z6874,Z2673,Z2673⟩⟩,⟨⟨(R u80 Z597 80),Z3859,Z7584,(R u80 Z597 80)⟩,⟨Z1448,(R (R Z5052 u62 62) u126 126),Z1448,Z1448⟩,⟨Z2102,Z6160,Z2102,Z2102⟩,⟨(R Z2838 u87 87),(R Z6980 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4280,Z7683,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,Z5362,Z1590,Z1590⟩,⟨(R u45 Z2298 45),Z6480,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3031 107),(R Z7128 u28 28),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R Z7405 u82 82),(R u65 Z127 65)⟩,⟨Z1110,(R Z4740 u8 8),Z1110,Z1110⟩,⟨Z1860,(R (R Z5715 u62 62) u126 126),Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3654,(R Z7484 u82 82),(R u80 Z387 80)⟩,⟨Z1296,(R Z4878 u8 8),Z1296,Z1296⟩,⟨Z2028,(R (R Z5858 u62 62) u126 126),Z2028,Z2028⟩,⟨(R u113 Z2718 113),(R Z6903 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z3918 u87 87),Z7610,(R u45 Z634 45)⟩,⟨Z1489,(R Z5226 u87 87),Z1489,Z1489⟩,⟨Z2203,(R Z6308 u82 82),Z2203,Z2203⟩,⟨(R Z2865 u64 64),(R Z7006 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z972,(R Z4408 u87 87),(R Z7736 u28 28),Z972⟩,⟨Z1627,(R (R Z5410 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 Z2322 109),(R Z6562 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3089 128),Z7149,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨Z179,Z3462,(R Z7423 u82 82),Z179⟩,⟨Z1151,(R (R Z4785 u8 8) u87 87),Z1151,Z1151⟩,⟨Z1885,Z5753,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6825,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3719,Z7518,(R u26 Z473 26)⟩,⟨(R u26 Z1327 26),Z4927,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2054,(R Z5992 u28 28),Z2054,Z2054⟩,⟨Z2776,(R (R Z6940 u70 70) u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4043 u8 8) u62 62) u126 126),(R Z7644 u28 28),(R u78 Z716 78)⟩,⟨Z1513,(R (R Z5275 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2232 107),(R Z6364 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z2881 128),(R Z7031 u70 70),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z1005,(R (R Z4546 u62 62) u126 126),(R Z7759 u28 28),Z1005⟩,⟨(R u80 Z1665 80),(R (R Z5508 u62 62) u126 126),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6634,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3150 109),(R (R Z7192 u28 28) u82 82),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),(R Z7197 u82 82),(R u1 Z4 1)⟩,⟨Z1023,Z4576,(R Z7766 u28 28),Z1023⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5531 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6694,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z186,Z3488,(R Z7428 u82 82),Z186⟩,⟨Z1156,(R Z4794 u8 8),Z1156,Z1156⟩,⟨Z1890,(R (R Z5759 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z6835,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3760,(R Z7526 u28 28),(R u78 Z498 78)⟩,⟨(R Z1381 u28 28),Z4944,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2063,Z6008,Z2063,Z2063⟩,⟨(R Z2784 u126 126),(R Z6947 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4068 u87 87),(R Z7649 u28 28),(R Z748 u16 16)⟩,⟨Z1518,(R (R Z5283 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2237 107),Z6404,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z2886 128),Z7048,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3297 128),Z7242,(R u65 Z32 65)⟩,⟨Z1064,Z4640,Z7797,Z1064⟩,⟨Z1772,(R Z5562 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2491 49),Z6746,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3545,(R (R Z7450 u28 28) u82 82),(R u65 Z239 65)⟩,⟨Z1201,(R Z4838 u8 8),Z1201,Z1201⟩,⟨Z1965,(R (R Z5786 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2661,Z6854,Z2661,Z2661⟩⟩,⟨⟨(R u107 Z558 107),Z3817,Z7558,(R u107 Z558 107)⟩,⟨Z1400,Z5024,Z1400,Z1400⟩,⟨Z2088,(R Z6072 u70 70),Z2088,Z2088⟩,⟨Z2812,(R Z6968 u70 70),Z2812,Z2812⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4212,Z7669,(R u80 (R u78 Z815 78) 80)⟩,⟨Z1579,(R Z5328 u87 87),Z1579,Z1579⟩,⟨(R u107 Z2269 107),(R Z6456 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7098,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3323,Z7281,(R (R Z87 u70 70) u82 82)⟩,⟨Z1099,(R (R Z4713 u62 62) u126 126),Z7835,Z1099⟩,⟨(R u107 Z1828 107),(R (R Z5670 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z6786 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z335,Z3615,(R Z7469 u82 82),Z335⟩,⟨Z1246,(R Z4865 u8 8),Z1246,Z1246⟩,⟨Z2006,(R (R Z5826 u62 62) u126 126),Z2006,Z2006⟩,⟨Z2678,(R Z6887 u70 70),Z2678,Z2678⟩⟩,⟨⟨Z605,Z3866,(R Z7592 u28 28),Z605⟩,⟨(R Z1461 u90 90),Z5196,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6202,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,(R (R Z6994 u28 28) u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z4361 u62 62) u126 126),(R Z7693 u28 28),(R u26 Z901 26)⟩,⟨Z1610,Z5377,Z1610,Z1610⟩,⟨(R u45 Z2310 45),Z6504,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R Z7133 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z149,Z3382,(R Z7411 u82 82),Z149⟩,⟨Z1115,(R Z4747 u8 8),Z1115,Z1115⟩,⟨Z1869,(R (R Z5723 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z398,Z3683,(R Z7502 u28 28),Z398⟩,⟨(R Z1305 u90 90),(R Z4885 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2038,(R (R Z5868 u62 62) u126 126),Z2038,Z2038⟩,⟨Z2731,(R Z6910 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z657 109),(R Z3992 u8 8),Z7623,(R u109 Z657 109)⟩,⟨Z1497,Z5248,Z1497,Z1497⟩,⟨(R u43 Z2214 43),(R Z6320 u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R Z7016 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z986,Z4476,(R Z7743 u28 28),Z986⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5452 u62 62) u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2327 109),Z6582,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3095 128),Z7159,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3238 128),Z7210,(R u65 Z20 65)⟩,⟨Z1033,Z4586,Z7774,Z1033⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5537 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,(R (R Z6721 u28 28) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z190,Z3496,(R (R Z7434 u28 28) u82 82),Z190⟩,⟨Z1160,(R Z4810 u8 8),Z1160,Z1160⟩,⟨(R u109 Z1924 109),Z5764,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R Z6841 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z519 43),Z3764,Z7531,(R u43 Z519 43)⟩,⟨Z1387,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1387,Z1387⟩,⟨(R Z2075 u8 8),(R (R Z6042 u70 70) u82 82),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2795,(R Z6952 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u80 Z755 80),Z4092,Z7654,(R u80 Z755 80)⟩,⟨(R u26 Z1524 26),(R (R Z5290 u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2241 107),Z6418,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z7070 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3308 128),(R Z7249 u28 28),(R u1 Z37 1)⟩,⟨Z1076,Z4680,Z7804,Z1076⟩,⟨Z1778,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R Z6754 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3564,(R Z7455 u82 82),(R Z270 u8 8)⟩,⟨Z1210,(R Z4848 u8 8),Z1210,Z1210⟩,⟨Z1980,Z5796,Z1980,Z1980⟩,⟨Z2665,Z6860,Z2665,Z2665⟩⟩,⟨⟨(R Z587 u16 16),Z3826,(R Z7568 u28 28),(R Z587 u16 16)⟩,⟨Z1408,Z5032,Z1408,Z1408⟩,⟨Z2093,(R Z6088 u70 70),Z2093,Z2093⟩,⟨Z2819,(R Z6973 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4236,Z7674,(R u80 (R u78 Z819 78) 80)⟩,⟨Z1583,(R Z5333 u87 87),Z1583,Z1583⟩,⟨(R u107 Z2273 107),Z6464,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,Z7111,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R Z7398 u82 82),(R u1 Z100 1)⟩,⟨Z1103,Z4720,Z7849,Z1103⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨(R u49 Z2524 49),(R Z6790 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3619,(R Z7474 u82 82),(R Z349 u87 87)⟩,⟨(R Z1251 u87 87),(R Z4869 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2018,(R (R Z5837 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u49 Z2682 49),(R (R Z6891 u28 28) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z609 80),Z3881,Z7599,(R u80 Z609 80)⟩,⟨Z1466,Z5203,Z1466,Z1466⟩,⟨Z2177,Z6218,Z2177,Z2177⟩,⟨Z2852,(R (R Z6998 u28 28) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z957,(R Z4378 u87 87),Z7700,Z957⟩,⟨(R Z1619 u87 87),(R (R Z5388 u62 62) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2314 109),(R Z6536 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7138,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3390,(R Z7415 u82 82),(R Z164 u8 8)⟩,⟨Z1136,(R (R Z4770 u8 8) u87 87),Z1136,Z1136⟩,⟨Z1876,(R (R Z5741 u62 62) u126 126),Z1876,Z1876⟩,⟨Z2575,Z6818,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3690,Z7507,(R u65 Z440 65)⟩,⟨(R u26 Z1314 26),(R Z4894 u8 8),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2046,(R Z5970 u82 82),Z2046,Z2046⟩,⟨Z2757,(R (R Z6933 u70 70) u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u109 Z664 109),(R Z4012 u8 8),Z7636,(R u109 Z664 109)⟩,⟨Z1501,Z5258,Z1501,Z1501⟩,⟨(R u43 Z2224 43),(R Z6334 u82 82),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z2874 128),(R Z7022 u70 70),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z992,Z4514,(R Z7749 u28 28),Z992⟩,⟨Z1656,(R (R Z5479 u62 62) u126 126),Z1656,Z1656⟩,⟨(R u45 Z2331 45),Z6590,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,Z7164,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3244 128),Z7222,(R u65 Z24 65)⟩,⟨(R Z1037 u82 82),Z4600,Z7779,(R Z1037 u82 82)⟩,⟨Z1743,(R Z5546 u87 87),Z1743,Z1743⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6725 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3505,(R Z7440 u82 82),Z194⟩,⟨Z1164,(R (R Z4816 u8 8) u87 87),Z1164,Z1164⟩,⟨Z1939,Z5770,Z1939,Z1939⟩,⟨Z2648,(R Z6845 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u107 Z542 107),Z3793,Z7536,(R u107 Z542 107)⟩,⟨Z1391,(R (R Z5010 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2079,(R Z6054 u70 70),Z2079,Z2079⟩,⟨Z2802,(R Z6960 u70 70),Z2802,Z2802⟩⟩,⟨⟨Z776,(R (R Z4114 u62 62) u126 126),Z7658,Z776⟩,⟨(R (R Z1567 u90 90) u126 126),Z5298,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2245 43),Z6430,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R Z7074 u82 82),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R Z3314 u126 126) 128),(R Z7253 u28 28),(R u1 Z41 1)⟩,⟨(R Z1090 u87 87),(R (R Z4688 u62 62) u126 126),Z7818,(R Z1090 u87 87)⟩,⟨Z1782,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6762,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3575,(R Z7459 u82 82),Z300⟩,⟨(R Z1222 u8 8),(R Z4854 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1990,Z5808,Z1990,Z1990⟩,⟨Z2670,Z6870,Z2670,Z2670⟩⟩,⟨⟨(R u80 Z592 80),Z3831,Z7576,(R u80 Z592 80)⟩,⟨Z1412,(R (R Z5040 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2099,Z6120,Z2099,Z2099⟩,⟨(R Z2835 u87 87),(R Z6977 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4248 u62 62) u126 126),Z7679,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1587,Z5352,Z1587,Z1587⟩,⟨(R u107 Z2277 107),Z6474,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3016 43),Z7115,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R Z7402 u82 82),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z4732 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1856,(R (R Z5707 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6796 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3635,(R Z7479 u82 82),(R u80 Z384 80)⟩,⟨Z1280,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1280,Z1280⟩,⟨Z2023,(R (R Z5850 u62 62) u126 126),Z2023,Z2023⟩,⟨(R u113 Z2712 113),(R Z6898 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z618,Z3885,Z7607,Z618⟩,⟨Z1472,(R Z5223 u87 87),Z1472,Z1472⟩,⟨Z2198,(R Z6302 u82 82),Z2198,Z2198⟩,⟨(R Z2861 u64 64),(R Z7003 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z962,(R Z4388 u87 87),Z7728,Z962⟩,⟨(R Z1623 u87 87),Z5403,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2319 109),(R Z6554 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3082,Z7142,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z173,Z3437,(R Z7419 u82 82),Z173⟩,⟨(R (R Z1146 u70 70) u82 82),(R Z4779 u8 8),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1880,(R (R Z5748 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u49 Z2579 49),Z6822,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3708,Z7513,Z459⟩,⟨(R u26 Z1324 26),(R (R (R Z4901 u8 8) u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨Z2770,(R (R Z6937 u70 70) u82 82),Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4040 u8 8),Z7640,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1507,Z5269,Z1507,Z1507⟩,⟨(R u107 Z2228 107),Z6350,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,(R Z7027 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z999,Z4540,(R Z7755 u28 28),Z999⟩,⟨Z1662,(R (R Z5501 u62 62) u126 126),Z1662,Z1662⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6622,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3143 109),(R Z7189 u82 82),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,Z7236,(R u65 Z28 65)⟩,⟨(R Z1041 u82 82),Z4620,Z7787,(R Z1041 u82 82)⟩,⟨Z1768,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1768,Z1768⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6738 u28 28),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3521,(R (R Z7446 u28 28) u82 82),(R u65 Z231 65)⟩,⟨Z1168,(R (R Z4822 u8 8) u87 87),Z1168,Z1168⟩,⟨Z1959,Z5780,Z1959,Z1959⟩,⟨Z2653,Z6850,Z2653,Z2653⟩⟩,⟨⟨(R u107 Z551 107),Z3810,Z7546,(R u107 Z551 107)⟩,⟨Z1395,Z5016,Z1395,Z1395⟩,⟨Z2084,(R (R Z6064 u28 28) u70 70),Z2084,Z2084⟩,⟨Z2808,(R Z6964 u70 70),Z2808,Z2808⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4192,Z7663,(R u80 (R u78 Z807 78) 80)⟩,⟨Z1575,(R (R Z5308 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u43 Z2249 43),Z6440,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2975,(R Z7079 u82 82),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,Z7263,(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4702 u62 62) u126 126),Z7824,Z1095⟩,⟨(R u107 Z1815 107),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z6782 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3595,(R Z7464 u82 82),(R Z321 u8 8)⟩,⟨Z1239,(R Z4860 u8 8),Z1239,Z1239⟩,⟨(R Z1994 u70 70),(R (R Z5814 u62 62) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2674,Z6875,Z2674,Z2674⟩⟩,⟨⟨Z599,Z3860,(R Z7588 u28 28),Z599⟩,⟨Z1449,(R (R Z5054 u62 62) u126 126),Z1449,Z1449⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6174 u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),(R Z6987 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4284,(R Z7688 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,(R (R Z5371 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2299 45),Z6482,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R Z7129 u28 28),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,(R Z7406 u82 82),(R u65 Z128 65)⟩,⟨Z1111,(R Z4742 u8 8),Z1111,Z1111⟩,⟨Z1862,Z5716,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3656,(R Z7486 u82 82),(R u80 Z388 80)⟩,⟨Z1299,(R Z4879 u8 8),Z1299,Z1299⟩,⟨Z2029,(R (R Z5860 u62 62) u126 126),Z2029,Z2029⟩,⟨(R u113 Z2719 113),(R Z6904 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z3974 u8 8),Z7612,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1490,(R Z5230 u87 87),Z1490,Z1490⟩,⟨Z2204,(R (R Z6310 u28 28) u82 82),Z2204,Z2204⟩,⟨(R Z2866 u64 64),(R Z7007 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z982,(R Z4412 u87 87),(R Z7737 u28 28),Z982⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5413 u62 62) u126 126),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2323 109),(R Z6564 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3090 128),Z7154,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨Z180,Z3463,(R (R Z7424 u28 28) u82 82),Z180⟩,⟨Z1152,(R Z4789 u8 8),Z1152,Z1152⟩,⟨Z1886,Z5754,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6827,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3733,(R Z7522 u28 28),(R u26 Z475 26)⟩,⟨(R (R u26 Z1329 26) u28 28),Z4928,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨Z2055,Z5994,Z2055,Z2055⟩,⟨Z2779,(R (R Z6941 u70 70) u82 82),Z2779,Z2779⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4044 u8 8) u62 62) u126 126),(R Z7645 u28 28),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1514,Z5276,Z1514,Z1514⟩,⟨(R u107 Z2233 107),Z6366,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2882,(R Z7032 u70 70),Z2882,Z2882⟩⟩,⟨⟨Z1008,Z4550,(R Z7760 u28 28),Z1008⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5521 u87 87),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6638,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7193 u82 82),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3235 u64 64),(R Z7198 u82 82),(R u1 Z8 1)⟩,⟨Z1024,Z4580,Z7770,Z1024⟩,⟨Z1678,(R Z5532 u87 87),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6716 u70 70) u82 82),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z187,Z3489,(R Z7429 u82 82),Z187⟩,⟨Z1157,(R Z4795 u8 8),Z1157,Z1157⟩,⟨(R u45 Z1892 45),Z5760,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6837,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3761,(R Z7527 u28 28),(R u78 Z503 78)⟩,⟨(R Z1382 u28 28),(R (R Z4950 u62 62) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2066,Z6010,Z2066,Z2066⟩,⟨(R Z2785 u126 126),(R (R Z6949 u28 28) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4080,(R Z7650 u28 28),(R Z749 u16 16)⟩,⟨Z1519,Z5284,Z1519,Z1519⟩,⟨(R u107 Z2238 107),Z6406,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,Z7049,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3298 128),Z7244,(R u65 Z34 65)⟩,⟨Z1065,(R (R Z4644 u62 62) u126 126),Z7798,Z1065⟩,⟨Z1774,(R Z5563 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2495 49),(R Z6749 u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3546,(R (R Z7451 u28 28) u82 82),(R Z244 u70 70)⟩,⟨Z1203,(R Z4841 u8 8),Z1203,Z1203⟩,⟨Z1970,(R (R Z5788 u62 62) u126 126),Z1970,Z1970⟩,⟨Z2662,Z6856,Z2662,Z2662⟩⟩,⟨⟨Z559,Z3818,Z7559,Z559⟩,⟨Z1403,Z5025,Z1403,Z1403⟩,⟨Z2090,(R Z6074 u70 70),Z2090,Z2090⟩,⟨Z2815,(R Z6969 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4216,Z7670,(R u80 (R u78 Z816 78) 80)⟩,⟨Z1580,(R Z5329 u87 87),Z1580,Z1580⟩,⟨(R u107 Z2270 107),Z6458,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2996 u90 90),Z7104,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z3324,Z7283,Z88⟩,⟨Z1100,(R (R Z4714 u62 62) u126 126),Z7837,Z1100⟩,⟨(R u107 Z1830 107),Z5671,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R Z6787 u82 82),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3616,(R Z7470 u82 82),Z341⟩,⟨Z1247,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1247,Z1247⟩,⟨Z2012,(R (R Z5830 u62 62) u126 126),Z2012,Z2012⟩,⟨Z2679,(R Z6888 u70 70),Z2679,Z2679⟩⟩,⟨⟨Z606,Z3868,(R Z7593 u28 28),Z606⟩,⟨(R Z1462 u90 90),Z5198,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2155,Z6204,Z2155,Z2155⟩,⟨Z2846,(R (R Z6995 u28 28) u70 70),Z2846,Z2846⟩⟩,⟨⟨Z906,(R (R Z4362 u62 62) u126 126),(R Z7694 u28 28),Z906⟩,⟨Z1611,Z5379,Z1611,Z1611⟩,⟨(R u45 Z2311 45),Z6506,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3044 107),(R Z7134 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z156,Z3384,(R Z7412 u82 82),Z156⟩,⟨Z1123,(R (R (R Z4749 u8 8) u62 62) u126 126),Z1123,Z1123⟩,⟨Z1870,(R (R Z5730 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z6811,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3684,Z7503,(R u80 Z399 80)⟩,⟨Z1306,(R Z4886 u8 8),Z1306,Z1306⟩,⟨Z2041,(R (R Z5869 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2734,(R Z6912 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z3996 u8 8) u87 87),Z7627,(R u109 Z659 109)⟩,⟨Z1498,Z5253,Z1498,Z1498⟩,⟨(R u43 Z2221 43),(R Z6328 u82 82),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2871 128),(R Z7017 u70 70),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z988 u87 87),Z4484,(R Z7745 u28 28),(R Z988 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5462 u62 62) u126 126),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2328 109),Z6584,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3096 128),Z7160,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3239 128),Z7215,(R u65 Z21 65)⟩,⟨Z1034,Z4588,Z7776,Z1034⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6722 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z191,Z3498,(R Z7435 u82 82),Z191⟩,⟨Z1161,(R (R (R Z4811 u8 8) u62 62) u126 126),Z1161,Z1161⟩,⟨(R u109 Z1925 109),Z5765,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,(R Z6842 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u43 Z521 43),Z3767,Z7533,(R u43 Z521 43)⟩,⟨Z1388,(R Z4978 u87 87),Z1388,Z1388⟩,⟨Z2076,(R (R Z6044 u70 70) u82 82),Z2076,Z2076⟩,⟨Z2796,(R Z6955 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z756 80),Z4104,Z7655,(R u80 Z756 80)⟩,⟨(R u26 Z1530 26),Z5293,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2242,Z6420,Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R Z7071 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3310 128),(R Z7250 u28 28),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4685 u62 62) u126 126),Z7805,Z1077⟩,⟨Z1779,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6755,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3569,(R Z7456 u82 82),(R (R Z271 u8 8) u14 14)⟩,⟨Z1212,(R Z4849 u8 8),Z1212,Z1212⟩,⟨Z1981,(R (R Z5800 u62 62) u126 126),Z1981,Z1981⟩,⟨Z2666,Z6863,Z2666,Z2666⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3828,Z7569,(R (R Z588 u16 16) u28 28)⟩,⟨Z1409,(R (R Z5034 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2094,(R Z6094 u70 70),Z2094,Z2094⟩,⟨Z2821,(R Z6974 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u80 Z820 80),Z4240,Z7675,(R u80 Z820 80)⟩,⟨Z1584,(R Z5335 u87 87),Z1584,Z1584⟩,⟨(R u107 Z2274 107),Z6466,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),Z7112,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,(R Z7399 u82 82),(R u65 Z115 65)⟩,⟨Z1104,(R (R Z4722 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1849,(R (R Z5696 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z6791 u82 82),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3620,(R Z7475 u82 82),(R Z350 u87 87)⟩,⟨(R Z1252 u87 87),(R Z4871 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2020,Z5839,Z2020,Z2020⟩,⟨(R u49 Z2688 49),(R Z6892 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z610 80),Z3882,Z7600,(R u80 Z610 80)⟩,⟨Z1467,(R (R Z5206 u62 62) u126 126),Z1467,Z1467⟩,⟨Z2178,(R Z6296 u82 82),Z2178,Z2178⟩,⟨Z2853,(R (R Z6999 u28 28) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z958,(R Z4380 u87 87),Z7703,Z958⟩,⟨(R Z1620 u87 87),Z5390,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2315 109),(R Z6540 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7139,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3432,(R Z7416 u82 82),Z165⟩,⟨(R (R Z1142 u70 70) u82 82),(R Z4772 u8 8),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1877,Z5743,Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z6819 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3691,Z7509,(R u65 Z446 65)⟩,⟨(R u26 Z1315 26),(R Z4895 u8 8),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2047,(R Z5972 u82 82),Z2047,Z2047⟩,⟨(R Z2759 u62 62),(R (R Z6934 u70 70) u82 82),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4020 u8 8),Z7637,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1503,(R (R Z5266 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2225 43),(R Z6336 u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z2875 128),(R Z7023 u70 70),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z993,Z4516,(R Z7750 u28 28),Z993⟩,⟨(R u80 Z1659 80),(R (R Z5486 u62 62) u126 126),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2334 45),Z6612,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7165,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3246 128),Z7227,(R u65 Z25 65)⟩,⟨(R Z1038 u82 82),Z4602,Z7782,(R Z1038 u82 82)⟩,⟨Z1754,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6727 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R Z7442 u82 82),(R u1 Z195 1)⟩,⟨Z1165,(R (R Z4817 u8 8) u87 87),Z1165,Z1165⟩,⟨Z1943,(R (R Z5772 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2650,(R Z6846 u28 28),Z2650,Z2650⟩⟩,⟨⟨(R u107 Z545 107),Z3794,Z7541,(R u107 Z545 107)⟩,⟨Z1392,Z5012,Z1392,Z1392⟩,⟨Z2080,(R Z6056 u70 70),Z2080,Z2080⟩,⟨Z2804,(R (R Z6961 u28 28) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4116 u62 62) u126 126),Z7660,(R u80 (R u78 Z804 78) 80)⟩,⟨Z1572,(R (R Z5301 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u43 Z2246 43),Z6434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u26 Z2956 26),(R Z7075 u82 82),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3315 128),(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),Z4696,Z7819,(R Z1091 u87 87)⟩,⟨Z1784,(R Z5580 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R Z6779 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3578,(R Z7461 u82 82),Z315⟩,⟨Z1223,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1223,Z1223⟩,⟨(R Z1991 u70 70),(R (R Z5809 u62 62) u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2671,Z6871,Z2671,Z2671⟩⟩,⟨⟨Z594,Z3854,(R Z7578 u28 28),Z594⟩,⟨Z1446,(R (R Z5045 u62 62) u126 126),Z1446,Z1446⟩,⟨Z2100,Z6138,Z2100,Z2100⟩,⟨(R Z2836 u87 87),(R Z6978 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4250,Z7680,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,Z5356,Z1588,Z1588⟩,⟨(R u107 Z2278 107),Z6476,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3018 43),(R Z7118 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R Z7403 u82 82),(R u65 Z125 65)⟩,⟨Z1108,(R Z4735 u8 8),Z1108,Z1108⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6797,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z385,Z3639,(R Z7480 u82 82),Z385⟩,⟨Z1292,(R Z4875 u8 8),Z1292,Z1292⟩,⟨Z2025,(R (R Z5852 u62 62) u126 126),Z2025,Z2025⟩,⟨(R u113 Z2713 113),(R Z6899 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3886,Z7608,(R u45 Z631 45)⟩,⟨Z1473,(R Z5224 u87 87),Z1473,Z1473⟩,⟨Z2201,(R Z6304 u82 82),Z2201,Z2201⟩,⟨(R Z2862 u64 64),(R Z7004 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z970,(R Z4392 u87 87),(R Z7733 u28 28),Z970⟩,⟨(R Z1624 u87 87),(R (R Z5406 u62 62) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2320 109),(R Z6556 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3083 128),Z7146,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨Z174,Z3439,(R Z7420 u82 82),Z174⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z4782 u8 8) u62 62) u126 126),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1882,(R (R Z5750 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u26 Z462 26),Z3712,Z7514,(R u26 Z462 26)⟩,⟨(R u26 Z1325 26),(R Z4902 u8 8),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2051,Z5984,Z2051,Z2051⟩,⟨Z2772,(R (R Z6938 u70 70) u82 82),Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z4041 u8 8) u62 62) u126 126),Z7641,(R u80 (R u78 Z710 78) 80)⟩,⟨Z1509,Z5270,Z1509,Z1509⟩,⟨(R u107 Z2229 107),Z6354,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,(R Z7028 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z1001,Z4542,(R Z7756 u28 28),Z1001⟩,⟨(R u80 Z1663 80),(R (R Z5504 u62 62) u126 126),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R Z7190 u82 82),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3263,(R Z7238 u28 28),(R u65 Z29 65)⟩,⟨Z1042,Z4624,Z7788,Z1042⟩,⟨Z1769,(R Z5558 u87 87),Z1769,Z1769⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6739,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3524,(R (R Z7447 u28 28) u82 82),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z4823 u8 8) u87 87),Z1171,Z1171⟩,⟨Z1962,(R (R Z5781 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2654,Z6851,Z2654,Z2654⟩⟩,⟨⟨(R u107 Z554 107),Z3811,Z7548,(R u107 Z554 107)⟩,⟨Z1397,Z5018,Z1397,Z1397⟩,⟨Z2085,(R Z6066 u70 70),Z2085,Z2085⟩,⟨Z2809,(R Z6965 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z811 80),Z4196,Z7664,(R u80 Z811 80)⟩,⟨Z1576,(R (R Z5310 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u43 Z2250 43),Z6442,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R Z7080 u82 82),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7266,(R u65 Z63 65)⟩,⟨Z1096,(R (R Z4703 u62 62) u126 126),Z7827,Z1096⟩,⟨(R u107 Z1818 107),Z5653,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R (R Z6783 u28 28) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3606,(R Z7465 u82 82),(R Z323 u8 8)⟩,⟨Z1240,(R Z4861 u8 8),Z1240,Z1240⟩,⟨(R Z1995 u70 70),(R (R Z5816 u62 62) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2675,Z6876,Z2675,Z2675⟩⟩,⟨⟨(R u80 Z602 80),Z3861,(R Z7589 u28 28),(R u80 Z602 80)⟩,⟨Z1457,Z5055,Z1457,Z1457⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6176 u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,(R Z6988 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4306 u62 62) u126 126),(R Z7689 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1592,Z5372,Z1592,Z1592⟩,⟨(R u45 Z2300 45),(R Z6494 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R Z7130 u28 28),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3373,(R Z7407 u82 82),(R u65 Z130 65)⟩,⟨Z1112,(R Z4743 u8 8),Z1112,Z1112⟩,⟨Z1863,Z5718,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6802,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z389,Z3672,Z7489,Z389⟩,⟨(R Z1301 u90 90),(R (R (R Z4881 u8 8) u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2032,(R (R Z5862 u62 62) u126 126),Z2032,Z2032⟩,⟨(R u113 Z2720 113),(R Z6905 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z3976 u8 8),Z7613,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1493,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1493,Z1493⟩,⟨Z2206,(R (R Z6312 u28 28) u82 82),Z2206,Z2206⟩,⟨Z2867,(R Z7010 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z7738 u28 28),(R Z983 u87 87)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5417 u62 62) u126 126),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2324 109),Z6572,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3091 128),Z7155,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨Z181,Z3464,(R Z7425 u82 82),Z181⟩,⟨Z1153,(R Z4790 u8 8),Z1153,Z1153⟩,⟨Z1887,Z5755,Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z6829 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u26 Z479 26),Z3756,(R Z7523 u28 28),(R u26 Z479 26)⟩,⟨(R (R u26 Z1330 26) u28 28),Z4931,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2057,Z5996,Z2057,Z2057⟩,⟨(R Z2781 u126 126),(R (R Z6942 u70 70) u82 82),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z724,(R Z4046 u8 8),(R Z7646 u28 28),Z724⟩,⟨Z1515,Z5278,Z1515,Z1515⟩,⟨(R u107 Z2234 107),Z6384,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z2883 128),(R Z7034 u70 70),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z1020,Z4560,(R Z7761 u28 28),Z1020⟩,⟨(R u80 Z1668 80),(R Z5522 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6642,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3153 u126 126),(R Z7194 u82 82),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3236 u64 64),(R Z7200 u82 82),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z4582 u62 62) u126 126),Z7771,Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5533 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6718 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z188,Z3491,(R Z7430 u82 82),Z188⟩,⟨Z1158,(R (R (R Z4797 u8 8) u62 62) u126 126),Z1158,Z1158⟩,⟨(R u45 Z1905 45),Z5761,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2617 113),(R Z6839 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3762,(R Z7528 u28 28),(R Z509 u90 90)⟩,⟨(R Z1383 u28 28),(R (R Z4964 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2072 u8 8),Z6012,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2786 u126 126),(R Z6950 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z750,Z4084,Z7652,Z750⟩,⟨(R u26 Z1520 26),Z5287,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2239 107),(R Z6410 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R Z7068 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3299 128),Z7246,Z35⟩,⟨Z1067,Z4648,Z7800,Z1067⟩,⟨Z1775,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6752,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3550,(R Z7453 u82 82),(R (R Z268 u8 8) u14 14)⟩,⟨Z1206,(R Z4844 u8 8),Z1206,Z1206⟩,⟨Z1972,Z5792,Z1972,Z1972⟩,⟨Z2663,Z6857,Z2663,Z2663⟩⟩,⟨⟨Z565,Z3820,Z7562,Z565⟩,⟨Z1404,(R (R Z5027 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2091,(R Z6078 u70 70),Z2091,Z2091⟩,⟨Z2816,(R Z6971 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4220,Z7671,(R u80 (R u78 Z817 78) 80)⟩,⟨Z1581,(R Z5330 u87 87),Z1581,Z1581⟩,⟨(R u107 Z2271 107),Z6460,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7108 u28 28),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z7287,(R u1 Z89 1)⟩,⟨Z1101,(R (R Z4715 u62 62) u126 126),Z7843,Z1101⟩,⟨Z1833,(R (R Z5678 u62 62) u126 126),Z1833,Z1833⟩,⟨Z2522,(R Z6788 u82 82),Z2522,Z2522⟩⟩,⟨⟨Z344,Z3617,(R Z7471 u82 82),Z344⟩,⟨(R Z1248 u87 87),(R Z4867 u8 8),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2015,(R (R Z5833 u62 62) u126 126),Z2015,Z2015⟩,⟨Z2680,(R Z6889 u70 70),Z2680,Z2680⟩⟩,⟨⟨Z607,Z3875,Z7597,Z607⟩,⟨Z1464,Z5199,Z1464,Z1464⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨Z2847,(R (R Z6996 u28 28) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z936,(R (R Z4363 u62 62) u126 126),(R Z7695 u28 28),Z936⟩,⟨Z1614,(R (R Z5380 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u45 Z2312 45),Z6518,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),(R Z7135 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z161,Z3385,(R (R Z7413 u28 28) u82 82),Z161⟩,⟨Z1125,(R Z4750 u8 8),Z1125,Z1125⟩,⟨Z1873,Z5733,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z6812,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3686,Z7504,(R Z402 u70 70)⟩,⟨(R u26 Z1312 26),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2043,(R (R Z5871 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2750,(R Z6913 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u109 Z660 109),(R Z4004 u8 8),Z7628,(R u109 Z660 109)⟩,⟨Z1499,(R (R Z5256 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2222 43),(R Z6330 u82 82),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,(R Z7018 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z989,(R (R Z4506 u62 62) u126 126),(R Z7746 u28 28),Z989⟩,⟨Z1652,(R (R Z5471 u62 62) u126 126),Z1652,Z1652⟩,⟨Z2329,Z6586,Z2329,Z2329⟩,⟨(R u128 Z3097 128),Z7161,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3241 128),(R Z7217 u28 28),(R u65 Z22 65)⟩,⟨Z1035,Z4592,Z7777,Z1035⟩,⟨Z1731,(R Z5541 u87 87),Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R Z6723 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3500,(R Z7436 u82 82),Z192⟩,⟨Z1162,(R (R Z4814 u8 8) u87 87),Z1162,Z1162⟩,⟨(R u109 Z1930 109),(R (R Z5766 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,(R Z6843 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u43 Z522 43),Z3773,Z7534,(R u43 Z522 43)⟩,⟨Z1389,Z4997,Z1389,Z1389⟩,⟨Z2077,(R Z6050 u70 70),Z2077,Z2077⟩,⟨Z2797,(R Z6957 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z758 80),Z4108,Z7656,(R u80 Z758 80)⟩,⟨(R u78 Z1548 78),Z5294,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2243 43),Z6422,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R (R Z7072 u28 28) u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R Z3312 u126 126) 128),(R Z7251 u28 28),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z4686 u62 62) u126 126),Z7806,Z1088⟩,⟨Z1780,(R Z5577 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6758,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3572,(R Z7457 u82 82),(R Z272 u14 14)⟩,⟨Z1216,(R Z4850 u8 8),Z1216,Z1216⟩,⟨Z1983,Z5803,Z1983,Z1983⟩,⟨Z2667,Z6865,Z2667,Z2667⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3829,Z7570,(R (R Z590 u16 16) u28 28)⟩,⟨Z1410,Z5037,Z1410,Z1410⟩,⟨Z2096,Z6114,Z2096,Z2096⟩,⟨Z2827,(R Z6975 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u80 Z821 80),Z4244,Z7676,(R u80 Z821 80)⟩,⟨Z1585,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1585,Z1585⟩,⟨(R u107 Z2275 107),Z6468,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3009 43),Z7113,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,(R Z7400 u82 82),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4724 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1850,(R (R Z5700 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3632,(R Z7476 u82 82),(R Z351 u87 87)⟩,⟨Z1254,(R Z4872 u8 8),Z1254,Z1254⟩,⟨Z2021,(R (R Z5841 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u49 Z2694 49),(R Z6893 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z611,Z3883,Z7601,Z611⟩,⟨Z1468,Z5207,Z1468,Z1468⟩,⟨Z2196,(R Z6298 u82 82),Z2196,Z2196⟩,⟨Z2856,(R Z7001 u70 70),Z2856,Z2856⟩⟩,⟨⟨Z959,(R Z4382 u87 87),Z7710,Z959⟩,⟨Z1621,Z5398,Z1621,Z1621⟩,⟨(R u109 Z2316 109),(R Z6550 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7140,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3433,(R Z7417 u82 82),(R Z166 u8 8)⟩,⟨(R (R Z1144 u70 70) u82 82),(R Z4775 u8 8),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1878,(R (R Z5745 u62 62) u126 126),Z1878,Z1878⟩,⟨(R u49 Z2577 49),Z6820,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3694,Z7510,(R u65 Z449 65)⟩,⟨(R u26 Z1316 26),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2048,Z5974,Z2048,Z2048⟩,⟨Z2763,(R (R Z6935 u70 70) u82 82),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4032 u8 8),Z7638,(R u80 (R u78 Z700 78) 80)⟩,⟨Z1505,Z5267,Z1505,Z1505⟩,⟨(R u107 Z2226 107),(R Z6342 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,(R Z7024 u70 70),Z2876,Z2876⟩⟩,⟨⟨Z995,Z4520,(R Z7751 u28 28),Z995⟩,⟨(R u128 Z1660 128),(R (R Z5492 u62 62) u126 126),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),Z6616,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3119 45),Z7168,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3248,(R Z7228 u28 28),(R u65 Z26 65)⟩,⟨(R Z1039 u82 82),Z4604,Z7783,(R Z1039 u82 82)⟩,⟨Z1755,(R Z5550 u87 87),Z1755,Z1755⟩,⟨(R u80 Z2474 80),(R Z6733 u82 82),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,(R (R Z7444 u28 28) u82 82),(R u1 Z200 1)⟩,⟨Z1166,(R (R Z4818 u8 8) u87 87),Z1166,Z1166⟩,⟨Z1955,(R (R Z5777 u62 62) u126 126),Z1955,Z1955⟩,⟨Z2651,Z6848,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z547 107),Z3799,Z7543,(R u107 Z547 107)⟩,⟨Z1393,Z5013,Z1393,Z1393⟩,⟨Z2081,(R Z6058 u70 70),Z2081,Z2081⟩,⟨Z2805,(R Z6962 u70 70),Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4120,Z7661,(R u80 (R u78 Z805 78) 80)⟩,⟨Z1573,(R (R Z5305 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u43 Z2247 43),Z6436,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u26 Z2962 26),(R Z7076 u82 82),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R Z3316 u126 126) 128),(R Z7255 u28 28),(R u1 Z43 1)⟩,⟨Z1093,Z4700,Z7820,Z1093⟩,⟨(R u43 Z1789 43),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R Z6780 u82 82),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z318,Z3589,(R Z7462 u82 82),Z318⟩,⟨(R Z1224 u8 8),(R Z4858 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z1992 u70 70),Z5810,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2672,Z6872,Z2672,Z2672⟩⟩,⟨⟨(R u80 Z596 80),Z3858,Z7583,(R u80 Z596 80)⟩,⟨Z1447,(R (R Z5049 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2101,Z6140,Z2101,Z2101⟩,⟨(R Z2837 u87 87),(R Z6979 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4252,Z7682,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1589,(R (R Z5361 u62 62) u126 126),Z1589,Z1589⟩,⟨Z2294,Z6478,Z2294,Z2294⟩,⟨(R u107 Z3028 107),Z7125,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,(R Z7404 u82 82),(R u65 Z126 65)⟩,⟨Z1109,(R (R Z4737 u8 8) u87 87),Z1109,Z1109⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6798,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z386,Z3641,(R Z7483 u82 82),Z386⟩,⟨Z1293,(R Z4876 u8 8),Z1293,Z1293⟩,⟨Z2026,(R (R Z5855 u62 62) u126 126),Z2026,Z2026⟩,⟨(R u113 Z2714 113),(R (R Z6902 u70 70) u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3910,Z7609,(R u45 Z633 45)⟩,⟨Z1477,(R Z5225 u87 87),Z1477,Z1477⟩,⟨Z2202,(R Z6306 u82 82),Z2202,Z2202⟩,⟨(R Z2864 u64 64),(R Z7005 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z971,(R Z4404 u87 87),(R Z7735 u28 28),Z971⟩,⟨Z1625,Z5408,Z1625,Z1625⟩,⟨(R u109 Z2321 109),(R Z6558 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3085 128),Z7148,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨Z175,Z3460,(R Z7421 u82 82),Z175⟩,⟨Z1149,(R Z4783 u8 8),Z1149,Z1149⟩,⟨Z1884,(R (R Z5752 u62 62) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z463,Z3716,Z7517,Z463⟩,⟨(R u26 Z1326 26),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2052,(R Z5990 u28 28),Z2052,Z2052⟩,⟨Z2773,(R (R Z6939 u70 70) u82 82),Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z4042 u8 8) u62 62) u126 126),(R Z7643 u28 28),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1510,Z5272,Z1510,Z1510⟩,⟨(R u107 Z2230 107),Z6356,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z2880 128),(R Z7029 u70 70),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z1002,Z4544,(R Z7757 u28 28),Z1002⟩,⟨(R u128 Z1664 128),(R (R Z5506 u62 62) u126 126),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6630,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3147 109),(R Z7191 u82 82),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3295 128),Z7239,(R u65 Z30 65)⟩,⟨Z1044,Z4632,Z7791,Z1044⟩,⟨Z1770,(R Z5559 u87 87),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6742,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3525,(R (R Z7448 u28 28) u82 82),(R u65 Z233 65)⟩,⟨Z1172,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z1172,Z1172⟩,⟨Z1963,Z5782,Z1963,Z1963⟩,⟨Z2659,Z6852,Z2659,Z2659⟩⟩,⟨⟨(R u107 Z556 107),Z3813,Z7552,(R u107 Z556 107)⟩,⟨Z1398,(R (R Z5019 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2086,(R Z6068 u70 70),Z2086,Z2086⟩,⟨Z2810,(R Z6966 u70 70),Z2810,Z2810⟩⟩,⟨⟨(R u80 Z812 80),(R Z4200 u87 87),Z7667,(R u80 Z812 80)⟩,⟨Z1577,(R (R Z5312 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u43 Z2251 43),Z6450,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2993 u126 126),Z7086,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,Z7270,(R u65 Z65 65)⟩,⟨Z1097,(R (R Z4704 u62 62) u126 126),Z7833,Z1097⟩,⟨(R u107 Z1819 107),(R (R Z5661 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z6784 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3613,(R Z7466 u82 82),Z330⟩,⟨Z1241,(R Z4863 u8 8),Z1241,Z1241⟩,⟨Z1996,Z5820,Z1996,Z1996⟩,⟨Z2676,(R Z6884 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u80 Z603 80),Z3863,(R Z7590 u28 28),(R u80 Z603 80)⟩,⟨Z1459,(R (R Z5056 u62 62) u126 126),Z1459,Z1459⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6182,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R (R Z6992 u28 28) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4308 u62 62) u126 126),(R Z7691 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1594,Z5374,Z1594,Z1594⟩,⟨(R u45 Z2301 45),(R Z6496 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R Z7131 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z139,Z3375,(R Z7408 u82 82),Z139⟩,⟨Z1113,(R Z4744 u8 8),Z1113,Z1113⟩,⟨Z1866,Z5720,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3675,Z7492,(R u80 Z396 80)⟩,⟨(R Z1302 u90 90),(R Z4882 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2034,(R (R Z5864 u62 62) u126 126),Z2034,Z2034⟩,⟨(R u113 Z2725 113),(R (R Z6907 u28 28) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z3982 u8 8),Z7618,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1494,(R Z5234 u87 87),Z1494,Z1494⟩,⟨(R u43 Z2212 43),(R Z6314 u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2868 128),(R Z7011 u70 70),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z7739 u28 28),(R Z984 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5423 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z6574,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z7156,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z183,Z3465,(R Z7426 u82 82),Z183⟩,⟨Z1154,(R Z4791 u8 8),Z1154,Z1154⟩,⟨Z1888,Z5756,Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6830,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3758,(R Z7524 u28 28),(R u78 Z492 78)⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨Z2060,Z6000,Z2060,Z2060⟩,⟨(R Z2782 u126 126),(R (R Z6943 u70 70) u82 82),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4048 u8 8),(R Z7647 u28 28),(R Z746 u16 16)⟩,⟨Z1516,Z5280,Z1516,Z1516⟩,⟨(R u107 Z2235 107),Z6386,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z2884 128),(R Z7038 u82 82),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z1021,Z4568,(R Z7763 u28 28),Z1021⟩,⟨(R u128 Z1669 128),(R Z5527 u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6658,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R Z7195 u82 82),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36880 ok36880)
