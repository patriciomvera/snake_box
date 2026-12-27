import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s42512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7449927759) (lf 9002866868873060663308) (lf 90117)) (node (lf 119307817394313) (lf 3383707) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322573461) (lf 138548666662936) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 123159530176596) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 40134926082057) (lf 16846250171) (lf 1062940782262845478) (lf 40134926082057)) (node (lf 88255274414894044227608610) (lf 837764099630121004) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1126004372998078618) (lf 94569274638376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 122606956314666) (lf 6510288981) (lf 6510288981))) (node (node (lf 918828891648401540) (lf 3473693) (lf 8707655926492527198244) (lf 918828891648401540)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 46734412161093) (lf 7084387488397454164012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1062972120357503038) (lf 1827023) (lf 1827023))) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (node (lf 7449600043) (lf 837748703984304144) (lf 7449600043) (lf 7449600043)) (node (lf 5302231115) (lf 9298059833138968330294) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1597579) (lf 16846315699) (lf 8560027918612425900046) (lf 1597579)) (node (lf 12550660251) (lf 9663963152) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322158224) (lf 1004407179635572744) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 92919001391241) (lf 14093884496544902529118) (lf 1044931881311469616) (lf 92919001391241)) (node (lf 1368103) (lf 13087703092) (lf 1368103) (lf 1368103)) (node (lf 11658900736126495391788) (lf 7084387486198430908456) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 761931) (lf 130856044986478) (lf 761931) (lf 761931))) (node (node (lf 113810124955787) (lf 3227943) (lf 765703199876530214) (lf 113810124955787)) (node (lf 26941055131661) (lf 1335422) (lf 26941055131661) (lf 26941055131661)) (node (lf 125907840311429) (lf 8265069181109560524844) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 8559919828922833928200) (lf 942181) (lf 942181))) (node (node (lf 5704687637) (lf 3539285) (lf 5704687637) (lf 5704687637)) (node (lf 35737416605713) (lf 7822131139562495524888) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 105565599039546) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 792721504743063564) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 11074084997) (lf 134705544077493) (lf 6567779561946705330196) (lf 11074084997)) (node (lf 105014032031887) (lf 10200834072) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825655861) (lf 810734802801426462) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 122604942196748) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 5033517067) (lf 3227907) (lf 936853186835775550) (lf 5033517067)) (node (lf 22542605918217) (lf 1008908582051905594) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705567) (lf 109962437656616) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 1044957720237375526) (lf 2056415) (lf 2056415))) (node (node (lf 44531361882121) (lf 3326259) (lf 7231916403891613597738) (lf 44531361882121)) (node (lf 59926403915789) (lf 86871082516496) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165191) (lf 819754096684089396) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 6272631650169745866760) (lf 1925283) (lf 1925283))) (node (node (lf 1677910035) (lf 3539297) (lf 1677910035) (lf 1677910035)) (node (lf 92487031301390908245950482) (lf 7822194189957278826520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 8560027917512914272268) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 10134560903) (lf 7852597305) (lf 765702107344224292) (lf 10134560903)) (node (lf 123708011454609) (lf 13087522846) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341811) (lf 864777998329970718) (lf 4228341811) (lf 4228341811)) (node (lf 1777875) (lf 1004399483456716814) (lf 1777875) (lf 1777875))) (node (node (lf 5167521805) (lf 3408145) (lf 6494001601647080685604) (lf 5167521805)) (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592305) (lf 138549740404776) (lf 4362592305) (lf 4362592305)) (node (lf 8389369933) (lf 1004417077924724784) (lf 8389369933) (lf 8389369933))) (node (node (lf 114910844559503) (lf 3440961) (lf 7674701315354766327856) (lf 114910844559503)) (node (lf 1062944631225090188) (lf 7379472327789397770256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 954862085505450036) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 7674611221371986198536) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639475) (lf 819738703521300504) (lf 3825639475) (lf 3825639475)) (node (lf 113813078204559) (lf 954873080621727816) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590605) (lf 7010555458514021908492) (lf 139104127590605) (lf 139104127590605))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131407344877774) (lf 9002947933666353479692) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 3506559) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566751380) (lf 6715371534432717832222) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085573325) (lf 15033417824) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 84122371432583) (lf 8389566573) (lf 93469226237994) (lf 84122371432583)) (node (lf 99517413531813) (lf 11543085091) (lf 99517413531813) (lf 99517413531813)) (node (lf 532539) (lf 8264952085320225423400) (lf 532539) (lf 532539)) (node (lf 6510288969) (lf 10738098232) (lf 6510288969) (lf 6510288969))) (node (node (lf 1140973575) (lf 3440927) (lf 9002812838871671652388) (lf 1140973575)) (node (lf 90068884532266470469812234) (lf 14228676692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 55531042086981) (lf 102266124582956) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 1044957723055947856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403094675) (lf 3440973) (lf 10403094675) (lf 10403094675)) (node (lf 7449403407) (lf 112159850332176) (lf 7449403407) (lf 7449403407)) (node (lf 15772262603) (lf 113261912113206) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 720654015100207116) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1089541) (lf 7852679221) (lf 936826793187803150) (lf 1089541)) (node (lf 172045) (lf 107212048416784) (lf 172045) (lf 172045)) (node (lf 135802505322675) (lf 8264916051025648255006) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107))) (node (node (lf 6198790635083801870468) (lf 115457101795695841518534718) (lf 97867272749106) (lf 6198790635083801870468)) (node (lf 100616656707719) (lf 900827140072210486) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956091) (lf 8264979106917989695528) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007699) (lf 1004399484933111844) (lf 1007699) (lf 1007699))) (node (node (lf 927820697673220230) (lf 3260715) (lf 7010555472807673069606) (lf 927820697673220230)) (node (lf 59926403964965) (lf 6346364587667236257808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 7674512142180183867400) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283283) (lf 3539287) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 6641584554839210524696) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827885064449117683724) (lf 900822188511789114) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 882793497290637324) (lf 1925227) (lf 1925227)))) (node (node (node (lf 13221601413) (lf 1103514964915290292) (lf 6494019607249497178132) (lf 13221601413)) (node (lf 8191210140627843104910) (lf 1135014318682636312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825655849) (lf 7822239229252087496734) (lf 3825655849) (lf 3825655849)) (node (lf 9002984002601856041108) (lf 1004417075508805644) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13624254603) (lf 3326211) (lf 1098982773421408318) (lf 13624254603)) (node (lf 57727649128487) (lf 12482797626) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523341855) (lf 9298077839840896450600) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 122606955462698) (lf 2056395) (lf 2056395))) (node (node (lf 10035389090457605750796) (lf 3506487) (lf 855777391849963562) (lf 10035389090457605750796)) (node (lf 130304007577771) (lf 6715371526736136437776) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 102266661453876) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 7010501413119470108680) (lf 1876069) (lf 1876069))) (node (node (lf 2080563219) (lf 3309923) (lf 2080563219) (lf 2080563219)) (node (lf 133602945179827) (lf 6715425574329711493144) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707800064226900869260) (lf 123158187999296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250155) (lf 747674507715854348) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 11208351879) (lf 1693418338057388088) (lf 855774099891798052) (lf 11208351879)) (node (lf 1008911880453079184) (lf 107212987940894) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 3959840795) (lf 9298077834343338311710) (lf 3959840795) (lf 3959840795)) (node (lf 1777815) (lf 1004417075643023374) (lf 1777815) (lf 1777815))) (node (node (lf 95117487743115) (lf 3358995) (lf 7674593222366639472676) (lf 95117487743115)) (node (lf 92919941079177) (lf 13423370312) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575601) (lf 6862999537914772619308) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 1099000916437008432) (lf 15101305037) (lf 15101305037))) (node (node (lf 97317584773261) (lf 3547567) (lf 9003074054247129382960) (lf 97317584773261)) (node (lf 3288686607) (lf 774698309201002512) (lf 3288686607) (lf 3288686607)) (node (lf 128107132035269) (lf 12080627764) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 8560081958509419560968) (lf 15906676933) (lf 15906676933))) (node (node (lf 10330428896601853558792) (lf 3375481) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852171315) (lf 9297996766251510611992) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 1135017065716875336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598604) (lf 9002803818478277361676) (lf 1135037413930598604) (lf 1135037413930598604))))) (node (node (node (node (lf 1335429) (lf 1990771) (lf 747685508603494414) (lf 1335429)) (node (lf 253979) (lf 878285499884830736) (lf 253979) (lf 253979)) (node (lf 31339772796967) (lf 7527028273677414498334) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 1004380791356112904) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 110511187370119) (lf 16980599029) (lf 1062942981286101034) (lf 110511187370119)) (node (lf 125906229469349) (lf 94568939765804) (lf 125906229469349) (lf 125906229469349)) (node (lf 1024059) (lf 6863008542915004121128) (lf 1024059) (lf 1024059)) (node (lf 5973286937) (lf 116011228725310) (lf 5973286937) (lf 5973286937))) (node (node (lf 2080497675) (lf 3178789) (lf 1044925280483213348) (lf 2080497675)) (node (lf 837764100167843978) (lf 15033720928) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 1099008066416705644) (lf 15101305041) (lf 15101305041))) (node (node (lf 7748434236364146507923) (lf 3408207) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 123154966773776) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 9298113876334496874550) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 4630585349) (lf 7852433461) (lf 801728704534691860) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 878296495538143256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802505322663) (lf 6715425577628246376478) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1004380791624548364) (lf 1744981) (lf 1744981))) (node (node (lf 7379454317793767399558) (lf 16913268928) (lf 1098976176351641650) (lf 7379454317793767399558)) (node (lf 819747502366670982) (lf 12214255651) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592287) (lf 7379562412976084877352) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 1044957720103157796) (lf 1007643) (lf 1007643))) (node (node (lf 1187857) (lf 3178801) (lf 7010564480006927826982) (lf 1187857)) (node (lf 3288703013) (lf 9297843639466133225488) (lf 3288703013) (lf 3288703013)) (node (lf 6912811079) (lf 138550008840236) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 801728703729385480) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283269) (lf 3539291) (lf 117110136283269) (lf 117110136283269)) (node (lf 105564995944616) (lf 92369177608216) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912724082885) (lf 116560715481146) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 1071944681640542220) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 7231862348606289805445) (lf 1040503) (lf 855765297222058004) (lf 7231862348606289805445)) (node (lf 106113677910169) (lf 810734798842003486) (lf 106113677910169) (lf 106113677910169)) (node (lf 3825639465) (lf 7084387480700872769566) (lf 3825639465) (lf 3825639465)) (node (lf 729111) (lf 1071979316256817164) (lf 729111) (lf 729111))) (node (node (lf 11476885643) (lf 3383707) (lf 1062963872007028816) (lf 11476885643)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911309471) (lf 9298086847040151207976) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 1044957720505810986) (lf 1810525) (lf 1810525))) (node (node (lf 88520417992845) (lf 3277113) (lf 9003074050948594499626) (lf 88520417992845)) (node (lf 97318390243469) (lf 8264898028930557345808) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 6494001586253917896712) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671562903) (lf 3309929) (lf 10671562903) (lf 10671562903)) (node (lf 133603213631667) (lf 8264952076524132401176) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 1135012667670364224) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 7010528436916257636364) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 7305658333200028598407) (lf 8389615675) (lf 1062939682751217700) (lf 7305658333200028598407)) (node (lf 352291) (lf 878304193193394216) (lf 352291) (lf 352291)) (node (lf 105015911276699) (lf 954849990877544478) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 116009215361044) (lf 1827015) (lf 1827015))) (node (node (lf 112709673787525) (lf 3408153) (lf 765702100364902436) (lf 112709673787525)) (node (lf 128104447402121) (lf 927853686511222860) (lf 128104447402121) (lf 128104447402121)) (node (lf 1597507) (lf 98967589650476) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 1071979318806954034) (lf 16980353229) (lf 16980353229))) (node (node (lf 114909770817673) (lf 3293509) (lf 1044939574134423608) (lf 114909770817673)) (node (lf 7449485351) (lf 98965710602256) (lf 7449485351) (lf 7449485351)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 855758700152291336) (lf 15369543845) (lf 15369543845))) (node (node (lf 10330573028832560988168) (lf 3473785) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7852204085) (lf 109961363914776) (lf 7852204085) (lf 7852204085)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1044912086343680012) (lf 9298226494919463764140) (lf 9298226494919463764140))))) (node (node (node (node (lf 1335431) (lf 16577896691) (lf 936836692953399310) (lf 1335431)) (node (lf 2080595987) (lf 878307490117713936) (lf 2080595987) (lf 2080595987)) (node (lf 93694038668630720082395158) (lf 92369580261406) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 1004393985495842824) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110510650499205) (lf 16980549853) (lf 96767761121328) (lf 110510650499205)) (node (lf 8412526040113757855906) (lf 918841538447507508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 434221) (lf 8264961092519480180776) (lf 434221) (lf 434221)) (node (lf 14564368537) (lf 127558315409512) (lf 14564368537) (lf 14564368537))) (node (node (lf 113809185431691) (lf 3309861) (lf 8560145024297365651492) (lf 113809185431691)) (node (lf 1053944578863022218) (lf 16912449571) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125908377215173) (lf 7600977387255553949740) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 6493884492663606050824) (lf 15101206689) (lf 15101206689))) (node (node (lf 3556974613) (lf 3375445) (lf 3556974613) (lf 3556974613)) (node (lf 4362477609) (lf 6198817661073102192664) (lf 4362477609) (lf 4362477609)) (node (lf 42336231399437) (lf 1008906380545622070) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 8707529812508821061644) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 2483200005) (lf 134706483601589) (lf 1044923084413141012) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 900827138058944536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107986125593821334) (lf 7822230222052832739358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632852) (lf 1004393985764278284) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 2885787659) (lf 3162371) (lf 127554087092280) (lf 2885787659)) (node (lf 1035927981061849222) (lf 1135014320695902262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 105564391079976) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 1004399485067329574) (lf 1810635) (lf 1810635))) (node (node (lf 26939175854089) (lf 3195187) (lf 1062940778772758566) (lf 26939175854089)) (node (lf 7315267629) (lf 6641539514444890226704) (lf 7315267629) (lf 7315267629)) (node (lf 13893181639) (lf 7822239241346715402292) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 1044923083607834632) (lf 1892547) (lf 1892547))) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 6715389545532692463640) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1008908579568877626) (lf 130306155323589) (lf 130306155323589)) (node (lf 7181262891) (lf 6493992581253686394892) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 4764803079) (lf 16577781943) (lf 9002893894868871446548) (lf 4764803079)) (node (lf 123708011454623) (lf 1008913529518686238) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543129) (lf 837756400565698590) (lf 4362543129) (lf 4362543129)) (node (lf 974919) (lf 122606285078542) (lf 974919) (lf 974919))) (node (node (lf 1140957195) (lf 3293449) (lf 1071986464424575084) (lf 1140957195)) (node (lf 57728185999397) (lf 12885450816) (lf 57728185999397) (lf 57728185999397)) (node (lf 105565935550622) (lf 954855488435683368) (lf 105565935550622) (lf 105565935550622)) (node (lf 794717) (lf 1004400585250062384) (lf 794717) (lf 794717))) (node (node (lf 97316511015049) (lf 3277117) (lf 1044931877552980016) (lf 97316511015049)) (node (lf 792728653582860428) (lf 6641602564839673528336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135164195684672269221896) (lf 112162266251316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 7674593206973476683784) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282159251) (lf 3244397) (lf 12282159251) (lf 12282159251)) (node (lf 8929043885775664726162) (lf 6863008534118911098904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 9298086864632337252424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944442740780) (lf 8707628891700623392780) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 13745036271621) (lf 16980599027) (lf 792724804620124198) (lf 13745036271621)) (node (lf 1400995) (lf 11275624488) (lf 1400995) (lf 1400995)) (node (lf 102816351084699) (lf 138549069316126) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 1062972117538930708) (lf 1630359) (lf 1630359))) (node (node (lf 918813498284261508) (lf 3522841) (lf 792723698129174564) (lf 918813498284261508)) (node (lf 128104984289417) (lf 112158642372643) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 7527091331768779194412) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 127558314950712) (lf 778319) (lf 778319))) (node (node (lf 7674638256168252850316) (lf 3375433) (lf 8707800059272789360708) (lf 7674638256168252850316)) (node (lf 4228210727) (lf 819734305474789392) (lf 4228210727) (lf 4228210727)) (node (lf 8560262138234951729288) (lf 105565330604086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 7674701293364533772296) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520954929289) (lf 3219847) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852171301) (lf 116558433779736) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 954876379156611150) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735147) (lf 7231979437793722482700) (lf 8523735147) (lf 8523735147)))))) (node (node (node (node (node (lf 155653) (lf 8523735119) (lf 7674728317161321299980) (lf 155653)) (node (lf 720660063086346376) (lf 3408255) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134702322458773) (lf 10201579544) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 138552693194836) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 79790579942186610048679940) (lf 1135045111048913082) (lf 1071947981517602854) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 878304193461829676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126004372998013082) (lf 6862999535715749363752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 116010289201200) (lf 5973385289) (lf 5973385289))) (node (node (lf 1171471) (lf 3522845) (lf 801730897383931940) (lf 1171471)) (node (lf 1044931881915957384) (lf 14227767331) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 55530505183301) (lf 7600896322462261133356) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826975) (lf 1071979319612260414) (lf 1826975) (lf 1826975))) (node (node (lf 3422740499) (lf 3342667) (lf 3422740499) (lf 3422740499)) (node (lf 7449436175) (lf 7600923328666862616592) (lf 7449436175) (lf 7449436175)) (node (lf 5302214667) (lf 900819989488533558) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 8781587002582412951560) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1335443) (lf 9224480056519836713138) (lf 7674593210272011567118) (lf 1335443)) (node (lf 12550627475) (lf 10939924496) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 6862963501421172195358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229187940496) (lf 936823494854443016) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 110511187435657) (lf 14093884496544902398014) (lf 1062946279820984368) (lf 110511187435657)) (node (lf 3691323431) (lf 1135014320561684532) (lf 3691323431) (lf 3691323431)) (node (lf 1564735) (lf 7527109343968265453608) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 130856850292846) (lf 1007709) (lf 1007709))) (node (node (lf 113810124955783) (lf 3457321) (lf 7010528451209908797478) (lf 113810124955783)) (node (lf 59926672416811) (lf 1597566) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 113261241024556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 8707493781512778776584) (lf 942183) (lf 942183))) (node (node (lf 83418980840614172431630340) (lf 3359063) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416572945) (lf 86871619387416) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551661581) (lf 864793391492759610) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 801728703997820940) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221568645) (lf 1135041812513980628) (lf 738671706507608084) (lf 13221568645)) (node (lf 105014031999119) (lf 10939990040) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558553) (lf 6863008537417445982238) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 950363984375562252) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 9597722763) (lf 3252619) (lf 1044939577892864062) (lf 9597722763)) (node (lf 57727112241189) (lf 1008913531397734458) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 9298059825442386935848) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 1071979318001647654) (lf 1826971) (lf 1826971))) (node (node (lf 44533509398537) (lf 3359031) (lf 8560081977201117233194) (lf 44533509398537)) (node (lf 7315234829) (lf 9297870661063897497616) (lf 7315234829) (lf 7315234829)) (node (lf 15503777927) (lf 7084387492795500675124) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 6493992579054663139336) (lf 1990851) (lf 1990851))) (node (node (lf 2080579607) (lf 3162467) (lf 2080579607) (lf 2080579607)) (node (lf 92487031319405306755432466) (lf 8264916047727113371672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306960629901) (lf 113262583201856) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 8707601870102859120652) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 11208302727) (lf 7852466233) (lf 792723705108496420) (lf 11208302727)) (node (lf 864779649745617040) (lf 1134996726899245086) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341803) (lf 109961766567966) (lf 4228341803) (lf 4228341803)) (node (lf 1827033) (lf 122605076414478) (lf 1827033) (lf 1827033))) (node (node (lf 42334217707533) (lf 3440913) (lf 6567788577942053109796) (lf 42334217707533)) (node (lf 57728185999369) (lf 927851487487967304) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362543153) (lf 11275321384) (lf 4362543153) (lf 4362543153)) (node (lf 761933) (lf 1044957720908464176) (lf 761933) (lf 761933))) (node (node (lf 88520417976457) (lf 3473729) (lf 8707718983484380266544) (lf 88520417976457)) (node (lf 1062946280693858444) (lf 7600833256674315042832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 110514274869385) (lf 123157382692916) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 8560054936911655288840) (lf 15638241477) (lf 15638241477))) (node (node (lf 1253401) (lf 3228021) (lf 1253401) (lf 1253401)) (node (lf 31339638579237) (lf 7822257240352062128152) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 123158724870216) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 7231916387398939181068) (lf 139104127590573) (lf 139104127590573))))) (node (node (node (node (lf 1106053) (lf 16040935630) (lf 8707908114877520871436) (lf 1106053)) (node (lf 972865490711134344) (lf 3539327) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 134152566636692) (lf 6862945487022662680606) (lf 134152566636692) (lf 134152566636692)) (node (lf 114912858316945) (lf 16912466044) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 92918464454791) (lf 8389566557) (lf 855777398426681386) (lf 92918464454791)) (node (lf 95119098552453) (lf 11543273516) (lf 95119098552453) (lf 95119098552453)) (node (lf 483381) (lf 98967321215016) (lf 483381) (lf 483381)) (node (lf 794713) (lf 14161281080) (lf 794713) (lf 794713))) (node (node (lf 2080514063) (lf 3473695) (lf 855774093315080228) (lf 2080514063)) (node (lf 102815948431499) (lf 1135023667417153620) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412128261) (lf 837764097147093036) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 1071979320820219984) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 12013707411) (lf 3457357) (lf 12013707411) (lf 12013707411)) (node (lf 7449600015) (lf 113259361976336) (lf 7449600015) (lf 7449600015)) (node (lf 13758980235) (lf 9298086854736732602422) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 7010402336126691033100) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 872488965) (lf 8389566549) (lf 8781587005880947834894) (lf 872488965)) (node (lf 761869) (lf 878288798956634136) (lf 761869) (lf 761869)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 1044957718224109576) (lf 1728707) (lf 1728707))) (node (node (lf 7379382255801213173892) (lf 16980385985) (lf 855781796473192498) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 918841538581725238) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592311) (lf 102265856147496) (lf 4362592311) (lf 4362592311)) (node (lf 679963) (lf 122606552809508) (lf 679963) (lf 679963))) (node (node (lf 927828394321764490) (lf 3326251) (lf 7674638259462424887334) (lf 927828394321764490)) (node (lf 3020251149) (lf 6641512492847125954576) (lf 3020251149) (lf 3020251149)) (node (lf 8412670172895966150788) (lf 954857687458938924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 738678308946083848) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190661) (lf 3359067) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 6715371531134182948888) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947084) (lf 112162668904506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 936836692819181580) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11074183301) (lf 9298262528114529304756) (lf 7010555462912068419604) (lf 11074183301)) (node (lf 8191210140627843072142) (lf 107212585287704) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 1044951121422778380) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 10403045515) (lf 3350935) (lf 1044942876427747396) (lf 10403045515)) (node (lf 31338833174537) (lf 13087752250) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405495) (lf 918826691416653864) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 1004407181917274154) (lf 1663131) (lf 1663131))) (node (node (lf 10035389090457605750792) (lf 3522871) (lf 1044928579018096682) (lf 10035389090457605750792)) (node (lf 95119232770189) (lf 6862945479326081286160) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 9297996781644673400884) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 7674584199774221926408) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080563207) (lf 3342691) (lf 2080563207) (lf 2080563207)) (node (lf 102816485367955) (lf 6862999526919656341528) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854109071898132620) (lf 9298167925027583557696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 8560036924712169029644) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13355835527) (lf 1693417238545760312) (lf 882795697656070180) (lf 13355835527)) (node (lf 1008911880453030032) (lf 810740302842593320) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8254873651) (lf 113260301500446) (lf 8254873651) (lf 8254873651)) (node (lf 1728711) (lf 1044957718626762766) (lf 1728711) (lf 1728711))) (node (node (lf 112709673787531) (lf 3391763) (lf 8560036937906308562980) (lf 112709673787531)) (node (lf 128104447402149) (lf 1135017070347386952) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575585) (lf 7084360466799689891884) (lf 12953575585) (lf 12953575585)) (node (lf 16980386013) (lf 122607492333618) (lf 16980386013) (lf 16980386013))) (node (node (lf 114909770817677) (lf 3178821) (lf 1071954575231483954) (lf 114909770817677)) (node (lf 7449485355) (lf 6862999522521609830416) (lf 7449485355) (lf 7449485355)) (node (lf 114912455598217) (lf 1135006070600597556) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 801715504221143048) (lf 15906676901) (lf 15906676901))) (node (node (lf 10330573011789929414664) (lf 3408249) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64324987412501) (lf 837753102030815256) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297806) (lf 113263388508236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 8707664920497642422284) (lf 1135037413930598572) (lf 1135037413930598572))))) (node (node (node (node (lf 1597573) (lf 7852679219) (lf 792721504877281294) (lf 1597573)) (node (lf 221203) (lf 878294295977984016) (lf 221203) (lf 221203)) (node (lf 34638441930791) (lf 7600815249972386922526) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 116009215262728) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110512261111943) (lf 16980599021) (lf 1071950180540858410) (lf 110512261111943)) (node (lf 99517413499013) (lf 107213927465004) (lf 99517413499013) (lf 99517413499013)) (node (lf 532533) (lf 7527091329569755938856) (lf 532533) (lf 532533)) (node (lf 729113) (lf 104464342835262) (lf 729113) (lf 729113))) (node (node (lf 2080497671) (lf 3195173) (lf 1062939679261130788) (lf 2080497671)) (node (lf 1053944578930204834) (lf 15033983072) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111747322053) (lf 7600959372857044434988) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 720652915320127496) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1220629) (lf 3440975) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 138548129792016) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 954863185017077814) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1409392645) (lf 112434676543674628493180980) (lf 87970862792724) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 878300893584719896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855784546461073558) (lf 6862999530218191224862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327135043605) (lf 1004384090159480844) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 7379454317793767399556) (lf 16913268928) (lf 104464342564920) (lf 7379454317793767399556)) (node (lf 1035927981128999074) (lf 12215148598) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8523358271) (lf 7527136365566029725736) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 1062972118612672548) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9346855575561) (lf 3211569) (lf 855775192826708006) (lf 9346855575561)) (node (lf 26941055082509) (lf 684626316653428752) (lf 26941055082509) (lf 26941055082509)) (node (lf 6912860231) (lf 11543756844) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 87970057486344) (lf 1876131) (lf 1876131))) (node (node (lf 810731505810817156) (lf 3318163) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318323159184) (lf 9297915701458217795608) (lf 97318323159184) (lf 97318323159184)) (node (lf 130305886871749) (lf 954865384040333370) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255299691) (lf 1098966279404814348) (lf 8255299691) (lf 8255299691)))) (node (node (node (lf 1105927) (lf 974903) (lf 1044916484390191124) (lf 1105927)) (node (lf 123705863954585) (lf 878300893987373086) (lf 123705863954585) (lf 123705863954585)) (node (lf 3825639449) (lf 7822257243650597011486) (lf 3825639449) (lf 3825639449)) (node (lf 680007) (lf 1099000914021089292) (lf 680007) (lf 680007))) (node (node (lf 13624500363) (lf 3178761) (lf 1071971071261786192) (lf 13624500363)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 26940786647049) (lf 26940786647049)) (node (lf 105565935583414) (lf 927833890671411240) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 1062972119015325738) (lf 6510321749) (lf 6510321749))) (node (node (lf 97316511015053) (lf 3391803) (lf 7010564485504485965872) (lf 97316511015053)) (node (lf 130304007577765) (lf 92368640737296) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 6567788562548890320904) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268893319) (lf 3342697) (lf 10268893319) (lf 10268893319)) (node (lf 133603213598867) (lf 98966247473176) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465414) (lf 112163608428616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 7231889365801174908940) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 1122313) (lf 8523833459) (lf 1071946882005975076) (lf 1122313)) (node (lf 417827) (lf 900827139132686376) (lf 417827) (lf 417827)) (node (lf 138001528610995) (lf 123155906297886) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023647) (lf 1004396185324437524) (lf 2023647) (lf 2023647))) (node (node (lf 112711552868493) (lf 3424537) (lf 7674611236765148987428) (lf 112711552868493)) (node (lf 97318121808009) (lf 954875284275494988) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 810742499382820908) (lf 565315) (lf 565315)) (node (lf 1135030266232471756) (lf 116011227922488) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 114910844559497) (lf 3342661) (lf 1062953972912341048) (lf 114910844559497)) (node (lf 4228259855) (lf 810727106220032016) (lf 4228259855) (lf 4228259855)) (node (lf 8560262142083443769540) (lf 102266795671606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 936823494652919816) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10330573028832560971784) (lf 3506553) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638464533) (lf 112160387203096) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 138552156323916) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 1062926485121597452) (lf 1135037413527748780) (lf 1135037413527748780))))) (node (node (node (node (lf 1597575) (lf 16846332147) (lf 1044923084010487822) (lf 1597575)) (node (lf 3959676955) (lf 900827137522073616) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855654) (lf 9297915704756752678942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 1004396184519131144) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 92919001325701) (lf 16980484317) (lf 855780696961564720) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 954870335466537012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389042221) (lf 100066832859176) (lf 8389042221) (lf 8389042221)) (node (lf 15101272265) (lf 129753110380627) (lf 15101272265) (lf 15101272265))) (node (node (lf 87420906365063) (lf 3326245) (lf 8707718976887310499876) (lf 87420906365063)) (node (lf 1417261) (lf 16912769148) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 8265060173910305767468) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 630578718380752904) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5704458261) (lf 3391829) (lf 5704458261) (lf 5704458261)) (node (lf 3288670225) (lf 6346391613663047041048) (lf 3288670225) (lf 3288670225)) (node (lf 59928820162629) (lf 138550679928886) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 738678309214519308) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 4630814725) (lf 139104664461525) (lf 1062937482922655764) (lf 4630814725)) (node (lf 88521357615247) (lf 918841536568459288) (lf 88521357615247) (lf 88521357615247)) (node (lf 1107989974220062870) (lf 8264952079822667284510) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307415701) (lf 1004396184787566604) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 5033271307) (lf 3187075) (lf 129753110380600) (lf 5033271307)) (node (lf 1384489) (lf 107214598553654) (lf 1384489) (lf 1384489)) (node (lf 69823216705591) (lf 9298023796645367906344) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 122606687027238) (lf 2056413) (lf 2056413))) (node (node (lf 44531361898505) (lf 3227955) (lf 8781505954281794551846) (lf 44531361898505)) (node (lf 59926672416781) (lf 6715326490739862650896) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794375) (lf 8264961099116549947444) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 1062937482117349384) (lf 1892515) (lf 1892515))) (node (node (lf 954862087049461892) (lf 3473761) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439284441139) (lf 6862963498122637312024) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 138550948364346) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 738667308461096972) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2617368583) (lf 135805928259766) (lf 8707800032884510294036) (lf 2617368583)) (node (lf 106113677861009) (lf 10603487262) (lf 106113677861009) (lf 106113677861009)) (node (lf 3825541145) (lf 7600923336363444011038) (lf 3825541145) (lf 3825541145)) (node (lf 581655) (lf 1004392886386851854) (lf 581655) (lf 581655))) (node (node (lf 3020005387) (lf 3326217) (lf 1099008062188847212) (lf 3020005387)) (node (lf 57727112224777) (lf 13087801408) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015844192414) (lf 123156577386536) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241820749) (lf 116010288349232) (lf 6241820749) (lf 6241820749))) (node (node (lf 114908697059465) (lf 3350935) (lf 1062946276330897456) (lf 114908697059465)) (node (lf 1062946280693907620) (lf 6715389541134645952528) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527523827993837576) (lf 7822347327737772490804) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671546503) (lf 3260781) (lf 10671546503) (lf 10671546503)) (node (lf 8929061900174174208146) (lf 7822239225953552613400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644899552838074382) (lf 8265096218100487585864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 9002776796880513089548) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 22541666230281) (lf 16980599019) (lf 91270202982438) (lf 22541666230281)) (node (lf 1466531) (lf 13087604776) (lf 1466531) (lf 1466531)) (node (lf 138001260109995) (lf 10604232734) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 116009483894820) (lf 2023575) (lf 2023575))) (node (node (lf 7527046280383705464964) (lf 3375389) (lf 7010555471708161441828) (lf 7527046280383705464964)) (node (lf 792726454291169416) (lf 112163273293900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 129757338239032) (lf 1040479) (lf 1040479))) (node (node (lf 7674638256168252850312) (lf 3408201) (lf 9003074071839315427408) (lf 7674638256168252850312)) (node (lf 2886000655) (lf 8264979093723850162192) (lf 2886000655) (lf 2886000655)) (node (lf 8560262142083443769480) (lf 864791192469504054) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 8560145008904202862600) (lf 7449927751) (lf 7449927751))) (node (node (lf 88520954912905) (lf 3391869) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852171285) (lf 9298113859841822457880) (lf 7852171285) (lf 7852171285)) (node (lf 44535523123217) (lf 123159127523406) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449960527) (lf 7674701295563557027852) (lf 7449960527) (lf 7449960527)))))) (node (node (node (node (node (lf 155655) (lf 131407344877774) (lf 8707745985290935238668) (lf 155655)) (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 1134990677437808664) (lf 99517749035156) (lf 99517749035156)) (node (lf 53331750363153) (lf 14228111444) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 79791760605864921497911300) (lf 2072701) (lf 792727003643379754) (lf 79791760605864921497911300)) (node (lf 88255274414891845003001860) (lf 878307491996762156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126002723126591642) (lf 7379508369780556333096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729173) (lf 122607358967856) (lf 729173) (lf 729173))) (node (node (lf 17043571204107) (lf 3359007) (lf 8707664933691781955620) (lf 17043571204107)) (node (lf 1044931881915941000) (lf 14228414548) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 55531042054213) (lf 7822257251347178405932) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 950373883738456132) (lf 1843297) (lf 1843297))) (node (node (lf 82814444134824463330082835) (lf 3375437) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228177935) (lf 105562780467216) (lf 4228177935) (lf 4228177935)) (node (lf 99740291179273090748661770) (lf 112162400469046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 1597587) (lf 2007157) (lf 7674611224670521081870) (lf 1597587)) (node (lf 12550627467) (lf 9664225296) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841255) (lf 7527046288075924013086) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 950373879711924232) (lf 696403) (lf 696403))) (node (node (lf 110512261177481) (lf 14093884496544365527102) (lf 1071953479075741744) (lf 110512261177481)) (node (lf 6912663591) (lf 107214464335924) (lf 6912663591) (lf 6912663591)) (node (lf 4362592315) (lf 7600896320263237877800) (lf 4362592315) (lf 4362592315)) (node (lf 761883) (lf 1004393987374891044) (lf 761883) (lf 761883))) (node (node (lf 711647915559436422) (lf 3162411) (lf 8560054953404329705510) (lf 711647915559436422)) (node (lf 3020251173) (lf 138551552360572) (lf 3020251173) (lf 3020251173)) (node (lf 7822338331541218279556) (lf 927836089694666796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 720654014831771656) (lf 942187) (lf 942187))) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132547092496) (lf 9297870665461944008728) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344827939109294114947140) (lf 8265042167208377647162) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541313192) (lf 87970325921804) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 10000375941) (lf 1135041812513980596) (lf 9002749779680795328532) (lf 10000375941)) (node (lf 8191075032088930599054) (lf 10201096216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543159) (lf 7084369466302363254814) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 1004407179904008204) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10403029131) (lf 3285391) (lf 1062953976402378814) (lf 10403029131)) (node (lf 31339370061863) (lf 12482723875) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523341879) (lf 8265060171711282511912) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1004399485335765034) (lf 2056403) (lf 2056403))) (node (node (lf 10035244958226898321416) (lf 3408183) (lf 8707655929791062081578) (lf 10035244958226898321416)) (node (lf 97318390292645) (lf 711647914417700880) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 7379535397975390371892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 6567779555349635563528) (lf 1990819) (lf 1990819))) (node (node (lf 1677910023) (lf 3195235) (lf 1677910023) (lf 1677910023)) (node (lf 102816619602099) (lf 94568200896536) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132676) (lf 9298086860234290741312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 9002749775282748817420) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 13355786375) (lf 1693418338862825560) (lf 801730904363253796) (lf 13355786375)) (node (lf 1008894837821472912) (lf 1135014319085289502) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8254906427) (lf 9298059819944828796958) (lf 8254906427) (lf 8254906427)) (node (lf 1777863) (lf 1004407180038225934) (lf 1777863) (lf 1777863))) (node (node (lf 5167751181) (lf 3457297) (lf 747687701855387684) (lf 5167751181)) (node (lf 89464347826477860678582280) (lf 954873085252239432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1441187619047669808) (lf 1134999473530830888) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1024093) (lf 1062972119417978928) (lf 1024093) (lf 1024093))) (node (node (lf 97316510998665) (lf 3506497) (lf 8707746005082144538672) (lf 97316510998665)) (node (lf 3288686631) (lf 8264916043329066860560) (lf 3288686631) (lf 3288686631)) (node (lf 114912455614601) (lf 1008905281033994292) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 792708304966385672) (lf 15638241445) (lf 15638241445))) (node (node (lf 31337759301641) (lf 3277173) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187621) (lf 8264979098121896673304) (lf 3557187621) (lf 3557187621)) (node (lf 131405532684431) (lf 138551887888456) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 8560081960708442816524) (lf 130307497500845) (lf 130307497500845))))) (node (node (node (node (lf 1138821) (lf 16040902862) (lf 9003074034455920082956) (lf 1138821)) (node (lf 972865490711117960) (lf 112163272884259) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 122605076635662) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 110510650499207) (lf 8389501021) (lf 882798996190953514) (lf 110510650499207)) (node (lf 125905692598437) (lf 13087637548) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389091381) (lf 9297969753449839362088) (lf 8389091381) (lf 8389091381)) (node (lf 6510288921) (lf 14966587448) (lf 6510288921) (lf 6510288921))) (node (node (lf 43432789811215) (lf 3490079) (lf 882795691481956388) (lf 43432789811215)) (node (lf 129205167038635) (lf 116561319805012) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 105564659515436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 1062977070374420584) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 12013723795) (lf 3539277) (lf 12013723795) (lf 12013723795)) (node (lf 11142328850567661961230) (lf 9298086833846011674640) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 15772278987) (lf 927841587252805686) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 8781289767206029213708) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1409359877) (lf 8389566517) (lf 738678309751390228) (lf 1409359877)) (node (lf 1279072873453092876) (lf 878294296514854936) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 135801968418983) (lf 9297933719155262193694) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 1062972116733624328) (lf 1990867) (lf 1990867))) (node (node (lf 7379454313395251101828) (lf 2064608) (lf 936846589766008882) (lf 7379454313395251101828)) (node (lf 127004935774343) (lf 954870335600754742) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356211743) (lf 9297996775047603634216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 1004407181514620964) (lf 1007691) (lf 1007691))) (node (node (lf 927828394321764486) (lf 3440943) (lf 8560081975002093977638) (lf 927828394321764486)) (node (lf 7315234859) (lf 6862873421732043227152) (lf 7315234859) (lf 7315234859)) (node (lf 1630279) (lf 123156845821996) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 765699906710355976) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235077) (lf 3391835) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751733905) (lf 6862945483724127797272) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827939107644646129676) (lf 113262180548666) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8255283307) (lf 1044923083876270092) (lf 8255283307) (lf 8255283307)))) (node (node (node (lf 13221666949) (lf 1135041811574325428) (lf 8707655917696434176020) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 810734797835231262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543157) (lf 9297978755151535980574) (lf 4362543157) (lf 4362543157)) (node (lf 729159) (lf 1044957718492545036) (lf 729159) (lf 729159))) (node (node (lf 11476787339) (lf 3416479) (lf 1062957274937262148) (lf 11476787339)) (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405471) (lf 8265069178910537269288) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 1004410480452206634) (lf 2056347) (lf 2056347))) (node (node (lf 10035389090457605734408) (lf 3178809) (lf 8707718980185845383210) (lf 10035389090457605734408)) (node (lf 130303739125925) (lf 7527028265980833103888) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 837768495193604148) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349))) (node (node (lf 3691241495) (lf 3424615) (lf 3691241495) (lf 3691241495)) (node (lf 133603213615283) (lf 7527082313574408159256) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854107422429315212) (lf 138551351017536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 6494019602851450667020) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 11208417415) (lf 2056315) (lf 936838893184614436) (lf 11208417415)) (node (lf 303139) (lf 878301994170105896) (lf 303139) (lf 303139)) (node (lf 94905178124557991190806554) (lf 927828393113272350) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 1062972117136277518) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835723) (lf 3178773) (lf 8707610890496253411364) (lf 112711552835723)) (node (lf 97318121824393) (lf 109962102554696) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953460897) (lf 7822230229749414133804) (lf 12953460897) (lf 12953460897)) (node (lf 14832804045) (lf 1004407182454145074) (lf 14832804045) (lf 14832804045))) (node (node (lf 114910844559501) (lf 3195205) (lf 1098976173398360114) (lf 114910844559501)) (node (lf 4228259879) (lf 7084360451406527102992) (lf 4228259879) (lf 4228259879)) (node (lf 128107668906181) (lf 7379535399074901999670) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 7674647250169005228040) (lf 16443547845) (lf 16443547845))) (node (node (lf 10330573028832560988180) (lf 3424633) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639461) (lf 105563317338136) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092566125265038) (lf 9298086866831360507980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 855760899175546892) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1138823) (lf 7986896947) (lf 87970460139534) (lf 1138823)) (node (lf 221195) (lf 878301992559493136) (lf 221195) (lf 221195)) (node (lf 65424767508519) (lf 7822176178857304195102) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 122606285029384) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 84122371432581) (lf 139105067245805) (lf 1098971778305130538) (lf 84122371432581)) (node (lf 125906229502117) (lf 878301994975412276) (lf 125906229502117) (lf 125906229502117)) (node (lf 532525) (lf 7600878305864728363048) (lf 532525) (lf 532525)) (node (lf 15101272277) (lf 122608298491966) (lf 15101272277) (lf 15101272277))) (node (node (lf 5301854223) (lf 3227941) (lf 1071946878650089508) (lf 5301854223)) (node (lf 1053936882281627786) (lf 1135030264486920288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125907840344261) (lf 8265042159511796252716) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304993) (lf 6051162634893771505672) (lf 15101304993) (lf 15101304993))) (node (node (lf 1677893651) (lf 3457359) (lf 1677893651) (lf 1677893651)) (node (lf 4362477613) (lf 9664708624) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162635) (lf 123157516910646) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047028777) (lf 7010429357724455305228) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 2483134469) (lf 139104664576213) (lf 855771900063236116) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 878301993096364056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1107989974220161190) (lf 7379508364282998194206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632900) (lf 122606285062156) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1138699) (lf 1835200) (lf 107762877497400) (lf 1138699)) (node (lf 1035920284480454790) (lf 12214362166) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823350956063) (lf 7600923341861002149928) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 1071979317867429924) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3244337) (lf 936839987327336486) (lf 26939175854093)) (node (lf 59926672416805) (lf 6198817656675055681552) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302181895) (lf 1135001672554086444) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 855771899257929736) (lf 1925351) (lf 1925351))) (node (node (lf 954846693886673028) (lf 3375457) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105564995944592) (lf 756688308737998872) (lf 105564995944592) (lf 105564995944592)) (node (lf 112713566560397) (lf 123157785346106) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 6125057699778824273932) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 1006706695) (lf 8523800631) (lf 1071938082557067284) (lf 1006706695)) (node (lf 106113677910161) (lf 878301993499017246) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737953443865) (lf 8264979101420431556638) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 1004384090293698574) (lf 679959) (lf 679959))) (node (node (lf 7453250302387237781643) (lf 3211529) (lf 1062977066146562152) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 12885426211) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144299327646) (lf 116559507521576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 1071979318270083114) (lf 6510321741) (lf 6510321741))) (node (node (lf 114908697059469) (lf 3178813) (lf 855780690384846896) (lf 114908697059469)) (node (lf 130304007577741) (lf 9297915697060171284496) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 900818889976905780) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 747672308692598792) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282175639) (lf 3178861) (lf 12282175639) (lf 12282175639)) (node (lf 6863008549520194945170) (lf 9297969744653746339864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100948774286038799349235726) (lf 9298077857433082495048) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 7674611223571009454092) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 13745036271623) (lf 8523833451) (lf 1098968479770247204) (lf 13745036271623)) (node (lf 1351843) (lf 954870334661230632) (lf 1351843) (lf 1351843)) (node (lf 105015911211163) (lf 9298167906335885885470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 1004399483859370004) (lf 1826967) (lf 1826967))) (node (node (lf 112711552835717) (lf 3473689) (lf 8560054952304818077732) (lf 112711552835717)) (node (lf 128104984289445) (lf 1008918479804039244) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 6863008545114027376684) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 122608297689144) (lf 1826911) (lf 1826911))) (node (node (lf 6493974569610265067656) (lf 3293511) (lf 1062977062656868408) (lf 6493974569610265067656)) (node (lf 7449600049) (lf 6863008529720864587792) (lf 7449600049) (lf 7449600049)) (node (lf 7969930299079227113608) (lf 9297996782744185028662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1044909887320424456) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520954929301) (lf 3539321) (lf 88520954929301) (lf 88520954929301)) (node (lf 64325255864357) (lf 113259898847256) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 13691240524) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1071933684510556172) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1204363) (lf 16443662515) (lf 1071944681774759950) (lf 1204363)) (node (lf 10671579283) (lf 918841536031588368) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 756691607272882206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 1004399483054063624) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 110511187370117) (lf 1139548161054703836) (lf 882802294725836848) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1024053) (lf 9297978760649094119464) (lf 1024053) (lf 1024053)) (node (lf 15101272217) (lf 129757338665068) (lf 15101272217) (lf 15101272217))) (node (node (lf 113809185431687) (lf 3162407) (lf 8707908128071660404772) (lf 113809185431687)) (node (lf 26941055131685) (lf 16912449603) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 112161729380396) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 7010393326728413020168) (lf 843877) (lf 843877))) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477585) (lf 6641539518842936737816) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 12214845494) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 747685508469276684) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 9463472261) (lf 139104664461493) (lf 1071944682177413140) (lf 9463472261)) (node (lf 105014166282383) (lf 954870333587488792) (lf 105014166282383) (lf 105014166282383)) (node (lf 9076653868811560468630) (lf 98966650126366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 1004399483322499084) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1812062219) (lf 3195139) (lf 130852622024760) (lf 1812062219)) (node (lf 26940786663461) (lf 878307492936286266) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341791) (lf 864783495888109608) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 1004407181648838694) (lf 1810587) (lf 1810587))) (node (node (lf 44533509398543) (lf 3277107) (lf 8707908129171172032550) (lf 44533509398543)) (node (lf 3020201997) (lf 6862900443329807499280) (lf 3020201997) (lf 3020201997)) (node (lf 13490512007) (lf 100067638165556) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1071944681372106760) (lf 1990891) (lf 1990891))) (node (node (lf 954862087250813060) (lf 3490145) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 92484965266054652776169490) (lf 7527046284777389129752) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323533) (lf 12483280954) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 7010501415318493364236) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 4765048839) (lf 7986913337) (lf 9003056024455457079316) (lf 4765048839)) (node (lf 123705863905425) (lf 10940039198) (lf 123705863905425) (lf 123705863905425)) (node (lf 94298575369917379513745432) (lf 7822284265248361283614) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974871) (lf 1004393985898496014) (lf 974871) (lf 974871))) (node (node (lf 1140957189) (lf 3244301) (lf 1099009161700474990) (lf 1140957189)) (node (lf 31339370061833) (lf 1135014321366990912) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 122607358115888) (lf 8389369941) (lf 8389369941))) (node (node (lf 97317584773263) (lf 3375425) (lf 1071953475719856176) (lf 97317584773263)) (node (lf 8707655931444491223180) (lf 6862963493724590800912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485877768) (lf 113261777895476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282224791) (lf 3342701) (lf 12282224791) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 100065759117336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858300559) (lf 116561655005256) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 6567833600744187363340) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 40133852274697) (lf 16980598971) (lf 855775199403425830) (lf 40133852274697)) (node (lf 1351717) (lf 107213659029544) (lf 1351717) (lf 1351717)) (node (lf 855786745484361882) (lf 1134993975972691998) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 122606553661476) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 918828891648401546) (lf 3391773) (lf 7674638258362913259556) (lf 918828891648401546)) (node (lf 1044931881915957412) (lf 13826023502) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663171) (lf 100067101294636) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 130856849883192) (lf 778271) (lf 778271))) (node (node (lf 7674638256168252833928) (lf 3424585) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449436199) (lf 102264245534736) (lf 7449436199) (lf 7449436199)) (node (lf 8560262142083443753096) (lf 7822320307239519846454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663))) (node (node (lf 119307817394325) (lf 3416479) (lf 119307817394325) (lf 119307817394325)) (node (lf 99517816152213) (lf 954846692342661144) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412305) (lf 138552290541646) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438291535) (lf 8560145011103226118156) (lf 69826438291535) (lf 69826438291535)))))) (node (node (node (node (node (lf 155659) (lf 16040935654) (lf 8560226075896518934540) (lf 155659)) (node (lf 972865490711134356) (lf 3473791) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 134152566751396) (lf 6641584558137745408030) (lf 134152566751396) (lf 134152566751396)) (node (lf 114912858317001) (lf 138553498501216) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 79791760605869319544422404) (lf 8389615725) (lf 801734202898137130) (lf 79791760605869319544422404)) (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224227823600260169882) (lf 7527082322370501181480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 97867272970290) (lf 5973385241) (lf 5973385241))) (node (node (lf 1140973579) (lf 3408159) (lf 8781451909986754379812) (lf 1140973579)) (node (lf 1400875) (lf 14227767363) (lf 1400875) (lf 1400875)) (node (lf 46734143692805) (lf 8264979109117012951084) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 1062972120760156228) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 7449600039) (lf 109960827043856) (lf 7449600039) (lf 7449600039)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 8707908112678497615880) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 7158066364012550996100) (lf 7852679253) (lf 792711603501269006) (lf 7158066364012550996100)) (node (lf 837756402512576650) (lf 13087408144) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642841239) (lf 7600833264370896437278) (lf 105015642841239) (lf 105015642841239)) (node (lf 679955) (lf 936823495659749384) (lf 679955) (lf 679955))) (node (node (lf 110512261243017) (lf 14093884494345342271550) (lf 1098975076840013872) (lf 110512261243017)) (node (lf 88859811120682653817520134) (lf 878307492667850806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 7822257249148155150376) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 1004396186398179364) (lf 680011) (lf 680011))) (node (node (lf 7600770206283894702214) (lf 3244331) (lf 792724797640802342) (lf 7600770206283894702214)) (node (lf 24741897609229) (lf 6198790635077291409424) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 8265096202707324796972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 7674485120582419595272) (lf 942147) (lf 942147))) (node (node (lf 117108257235091) (lf 3490135) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 711652312464211992) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344237589254090412032012) (lf 109963645616186) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108407095464) (lf 855771899526365196) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 11074117765) (lf 1135041812513849524) (lf 747678905762365460) (lf 11074117765)) (node (lf 8191210140627843104918) (lf 13087473688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 7600878300367170224158) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 1004410478438940684) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476770955) (lf 3293443) (lf 1071961175657136190) (lf 11476770955)) (node (lf 26940786663433) (lf 12483584058) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 112161460944936) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 1004400584847409194) (lf 1728667) (lf 1728667))) (node (node (lf 10035389073414974177288) (lf 3424567) (lf 9002803834970951778346) (lf 10035389073414974177288)) (node (lf 97318390292621) (lf 6641584550441164013584) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 8264979113515059462196) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 738665109437841416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3691192343) (lf 3260771) (lf 3691192343) (lf 3691192343)) (node (lf 100617462112403) (lf 774702707247513624) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117504253868195217548) (lf 116561118134336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 6494001588452941152268) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 10134610055) (lf 1693418338862694456) (lf 90170691354660) (lf 10134610055)) (node (lf 1008911880453079192) (lf 89620801896478) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 3959840811) (lf 112160789856286) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 1004410478573158414) (lf 2023641) (lf 2023641))) (node (node (lf 81000834017446539126980612) (lf 3522833) (lf 7010510435711887654948) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 1008916280780783688) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691323553) (lf 6715425585324827770924) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 1071979318672736304) (lf 15101305045) (lf 15101305045))) (node (node (lf 114908697043081) (lf 3522881) (lf 8707908134668730171440) (lf 114908697043081)) (node (lf 4228259883) (lf 94567664025616) (lf 4228259883) (lf 4228259883)) (node (lf 128106595147913) (lf 138550545711156) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 7674638242969750470664) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759285257) (lf 3252619) (lf 31337759285257) (lf 31337759285257)) (node (lf 3557187605) (lf 102264782405656) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 13422805064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 8707655913298387664908) (lf 139104127393965) (lf 139104127393965))))) (node (node (node (node (lf 1204357) (lf 131407344877774) (lf 738678309348737038) (lf 1204357)) (node (lf 1269787) (lf 13087260707) (lf 1269787) (lf 1269787)) (node (lf 34638441930803) (lf 7379454321087469649950) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 1004379691844468744) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 92919001325703) (lf 14020088513050675347548) (lf 1044928582776586282) (lf 92919001325703)) (node (lf 99517145063557) (lf 94566456066083) (lf 99517145063557) (lf 99517145063557)) (node (lf 483373) (lf 810740300359565352) (lf 483373) (lf 483373)) (node (lf 729161) (lf 104464342736958) (lf 729161) (lf 729161))) (node (node (lf 5301739535) (lf 3522847) (lf 936838887815708708) (lf 5301739535)) (node (lf 129205167022219) (lf 15033172003) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681115941660810297348) (lf 864785694911365164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1071984269629177960) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 12013756563) (lf 3359055) (lf 12013756563) (lf 12013756563)) (node (lf 11142328850567661928462) (lf 116557896908816) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 13893197963) (lf 116560447045686) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 720657313635139596) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 2483101701) (lf 7852564565) (lf 765699907515662356) (lf 2483101701)) (node (lf 1302559) (lf 774708756306296856) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 774706005782396958) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 1071979315988381704) (lf 1728659) (lf 1728659))) (node (node (lf 7379454317793297612932) (lf 2064576) (lf 1062947379332612146) (lf 7379454317793297612932)) (node (lf 127005875298439) (lf 1008913531129298998) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956087) (lf 837761898123837480) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 1044951123033391140) (lf 614427) (lf 614427))) (node (node (lf 927828394254614662) (lf 3457327) (lf 8707655927592038826022) (lf 927828394254614662)) (node (lf 59926403964941) (lf 83572547584016) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198343) (lf 1008900882987483180) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 792721504474628104) (lf 1990885) (lf 1990885))) (node (node (lf 117110136316053) (lf 3490139) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446778294416) (lf 8264898033328603856920) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100344827939109294114897932) (lf 927843786276061242) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 1062937482385784844) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 13221798021) (lf 2023543) (lf 801722101290909716) (lf 13221798021)) (node (lf 88521357598865) (lf 810737553727979550) (lf 88521357598865) (lf 88521357598865)) (node (lf 31339638497305) (lf 819742002056183838) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 1062972117002059788) (lf 974937) (lf 974937))) (node (node (lf 13624270987) (lf 3547567) (lf 1044949473497514064) (lf 13624270987)) (node (lf 57727112241161) (lf 918841539252813888) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 113260972589096) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 1004417077522071594) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79724190736521) (lf 3211577) (lf 8707908131370195288106) (lf 79724190736521)) (node (lf 130303739125901) (lf 7600815242275805528080) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268893331) (lf 3211625) (lf 10268893331) (lf 10268893331)) (node (lf 102816619585683) (lf 7822230218754297856024) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898083468) (lf 12885934144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 765688906225369100) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13356032135) (lf 8523849851) (lf 1044925284241702948) (lf 13356032135)) (node (lf 319523) (lf 837761900606865448) (lf 319523) (lf 319523)) (node (lf 105015911276715) (lf 116558836432926) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 1071979316391034894) (lf 1728663) (lf 1728663))) (node (node (lf 95117487743109) (lf 3375385) (lf 6494019616045590200356) (lf 95117487743109)) (node (lf 128104984289447) (lf 109964250038344) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115624206496) (lf 8264952087519248678956) (lf 106115624206496) (lf 106115624206496)) (node (lf 16980353237) (lf 1044957721042681906) (lf 16980353237) (lf 16980353237))) (node (node (lf 97317584773257) (lf 3227973) (lf 936853181466918968) (lf 97317584773257)) (node (lf 3288653839) (lf 7527082309176361648144) (lf 3288653839) (lf 3288653839)) (node (lf 128106595131529) (lf 7527109351664846848054) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 8707664918298619166728) (lf 16443547813) (lf 16443547813))) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639445) (lf 7822320290746845429784) (lf 3825639445) (lf 3825639445)) (node (lf 8781650092016033906830) (lf 116561923440716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930401964) (lf 936825693676175372) (lf 1135037413930401964) (lf 1135037413930401964))))) (node (node (node (node (lf 1204359) (lf 8255332403) (lf 855771899660582926) (lf 1204359)) (node (lf 483355) (lf 878304191582781456) (lf 483355) (lf 483355)) (node (lf 34638307680295) (lf 8264898036627138740254) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 1004392885984198664) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 92918464454789) (lf 16980549869) (lf 801737501433020464) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 878307492533633076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1024065) (lf 7822239234749645635624) (lf 1024065) (lf 1024065)) (node (lf 14564368585) (lf 116011631378500) (lf 14564368585) (lf 14564368585))) (node (node (lf 87420906365067) (lf 3260709) (lf 1098968476816965668) (lf 87420906365067)) (node (lf 8633913990596238000266) (lf 123158389571680) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713432342661) (lf 109962706092076) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272225) (lf 6124949611188743929864) (lf 15101272225) (lf 15101272225))) (node (node (lf 5704425491) (lf 3539279) (lf 5704425491) (lf 5704425491)) (node (lf 3288702993) (lf 1134986279391297552) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710789) (lf 9298167919530025418806) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282128667113555558440) (lf 7674512144379207122956) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 4630618117) (lf 139104664576181) (lf 936836693356052500) (lf 4630618117)) (node (lf 10551960982613777367054) (lf 878307490654584856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1107989974220161174) (lf 7527082316872943042590) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762089264516544363790356) (lf 1004392886252634124) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 1006739467) (lf 16913268928) (lf 114359947362360) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 13087719478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228341815) (lf 8265006128515753967656) (lf 4228341815) (lf 4228341815)) (node (lf 1810643) (lf 1004396186532397094) (lf 1810643) (lf 1810643))) (node (node (lf 44531361898509) (lf 3162419) (lf 1044926379994841126) (lf 44531361898509)) (node (lf 3288702989) (lf 6346391609265000529936) (lf 3288702989) (lf 3288702989)) (node (lf 98531217785703672605851654) (lf 6863008549512073887796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 936836692550746120) (lf 1990887) (lf 1990887))) (node (node (lf 954862087250813074) (lf 3408225) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105564995911824) (lf 6641602569237720039448) (lf 105564995911824) (lf 105564995911824)) (node (lf 130305886871693) (lf 9298167921729048674362) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 6272631652368769122316) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 2617319431) (lf 16577880247) (lf 1098959680723943444) (lf 2617319431)) (node (lf 123705863954577) (lf 878307491057238046) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362543145) (lf 102265185058846) (lf 4362543145) (lf 4362543145)) (node (lf 778263) (lf 116009215311886) (lf 778263) (lf 778263))) (node (node (lf 1155085) (lf 3227913) (lf 1071984265401319528) (lf 1155085)) (node (lf 31338833158153) (lf 12886237248) (lf 31338833158153) (lf 31338833158153)) (node (lf 105565935583390) (lf 9298113868637915480104) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389402717) (lf 1099000916034355242) (lf 8389402717) (lf 8389402717))) (node (node (lf 88520417992841) (lf 3244349) (lf 936845484885475376) (lf 88520417992841)) (node (lf 130303739076749) (lf 756683910691487760) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 7600977391653600460852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 7010510420318724866056) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546515) (lf 3195245) (lf 10671546515) (lf 10671546515)) (node (lf 8929061901273753084066) (lf 810731504266543128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929465358) (lf 113263120072776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 8560054939110678544396) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 40133315338247) (lf 8523833403) (lf 765703206855852070) (lf 40133315338247)) (node (lf 1368227) (lf 1008898686447255592) (lf 1368227) (lf 1368227)) (node (lf 138001528610987) (lf 1008893186406088734) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 1004407180440879124) (lf 2023623) (lf 2023623))) (node (node (lf 774698310208405636) (lf 3490073) (lf 8707628904894762926116) (lf 774698310208405636)) (node (lf 128104447385737) (lf 13691805772) (lf 128104447385737) (lf 128104447385737)) (node (lf 614467) (lf 7084369473998944649260) (lf 614467) (lf 614467)) (node (lf 794719) (lf 122609505796152) (lf 794719) (lf 794719))) (node (node (lf 7674638247921714299016) (lf 3342663) (lf 8781587032269226901566) (lf 7674638247921714299016)) (node (lf 7449485327) (lf 100065222246416) (lf 7449485327) (lf 7449485327)) (node (lf 8560226109437932765320) (lf 837769594705231926) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 1062924286098341896) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 8265096191712208519192) (lf 3557072917) (lf 3557072917)) (node (lf 44535523155985) (lf 116562057658446) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 1098955282677432332) (lf 69826438324303) (lf 69826438324303))))) (node (node (node (node (lf 1335435) (lf 16577880243) (lf 1098966279539032078) (lf 1335435)) (node (lf 10671579275) (lf 1008913528579162128) (lf 10671579275) (lf 10671579275)) (node (lf 93696104703966975552176150) (lf 6641602572536254922782) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008921229322190992) (lf 122604673761288) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 110512261111941) (lf 69827243663423) (lf 936845490254381104) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 12080930868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1024045) (lf 819747499614322728) (lf 1024045) (lf 1024045)) (node (lf 14564270233) (lf 130852622024787) (lf 14564270233) (lf 14564270233))) (node (node (lf 113810124972175) (lf 3211559) (lf 8781695104366632828964) (lf 113810124972175)) (node (lf 3288703019) (lf 16913031292) (lf 3288703019) (lf 3288703019)) (node (lf 117111747289221) (lf 918828890439909420) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 7674476113383164837896) (lf 876645) (lf 876645))) (node (node (lf 5704425477) (lf 3473749) (lf 5704425477) (lf 5704425477)) (node (lf 26941055115281) (lf 6862900447727854010392) (lf 26941055115281) (lf 26941055115281)) (node (lf 59929625501773) (lf 1135007170112225334) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108541542568) (lf 765699906978791436) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 10000343173) (lf 139104664330421) (lf 1098966279941685268) (lf 10000343173)) (node (lf 87421577519247) (lf 1008913529116033048) (lf 87421577519247) (lf 87421577519247)) (node (lf 31339772813337) (lf 9297969747952281223198) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206549) (lf 1004400582834143244) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 2885804043) (lf 3219847) (lf 134151156957240) (lf 2885804043)) (node (lf 31338833174565) (lf 900827140340645946) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341883) (lf 8265042157312772997160) (lf 8523341883) (lf 8523341883)) (node (lf 1827019) (lf 1004417077253636134) (lf 1827019) (lf 1827019))) (node (node (lf 26939175837705) (lf 3309875) (lf 7010555475006696325162) (lf 26939175837705)) (node (lf 7315234853) (lf 7084261372214724771856) (lf 7315234853) (lf 7315234853)) (node (lf 15503843527) (lf 9297978767246163886132) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 92487031319406406334308386) (lf 7600833261072361553944) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306960629957) (lf 109964048269376) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 7674584201973245181964) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 9597689991) (lf 7986815033) (lf 747687708834709540) (lf 9597689991)) (node (lf 123708011454617) (lf 10603749406) (lf 123708011454617) (lf 123708011454617)) (node (lf 1531963) (lf 105563719991326) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1004396184921784334) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 3020038157) (lf 3375377) (lf 6272640672762163413028) (lf 3020038157)) (node (lf 57728186064937) (lf 107215269642304) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362592313) (lf 1008898683964227624) (lf 4362592313) (lf 4362592313)) (node (lf 761941) (lf 1004407182319927344) (lf 761941) (lf 761941))) (node (node (lf 114909770817679) (lf 3408193) (lf 7231979457584931782704) (lf 114909770817679)) (node (lf 1062946280693907596) (lf 7084324422609508073488) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99135754527527676485861384) (lf 116560312827956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 765686707202113544) (lf 15906709733) (lf 15906709733))) (node (node (lf 12282159239) (lf 3285391) (lf 12282159239) (lf 12282159239)) (node (lf 1482805) (lf 9297978751853001097240) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 9298113886230101524552) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 792710503989641228) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 40134926016521) (lf 16846315707) (lf 1044926383753330726) (lf 40134926016521)) (node (lf 88253503491431971867082756) (lf 878301994438541356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126004372998078634) (lf 7527046293573482151976) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 122606687879206) (lf 1777753) (lf 1777753))) (node (node (lf 918828891447050372) (lf 3440925) (lf 8560081973902582349860) (lf 918828891447050372)) (node (lf 8560081976655523119240) (lf 113262784921678) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 819749698637578284) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1044957721847988286) (lf 1843423) (lf 1843423))) (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (node (lf 4228210703) (lf 9297996761853464100880) (lf 4228210703) (lf 4228210703)) (node (lf 1663051) (lf 109963377180726) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 8560226073697495678984) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (node (lf 134702322573477) (lf 123155503644696) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 13825458254) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 8707718963693170966540) (lf 8523735143) (lf 8523735143)))))))
set_option maxRecDepth 524288 in
private def p42512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c0258e251c5248dc27e86cf0c7e06ea91bc747004e0abc3a3802710b248d60ef843aa447007418583daa43b09d43b7881d053e003c1ec520b903a2112903c3ef1ee531fe1b38f7880673dcc63f8f2907de00ca49ec2e704ea22fc14d872b0e5a48d245fc00b001a0ad439a83148067482c01982e7117e3e147b98275127a011c91d493d98fe492a49cc7870f3d22fe01982e718fe3ca490582750ede491a393c7c1062915f60c083bc8067482c7ac80330afa1c9c7b048bd918a24f2393c2751ef20e1c1c292068afb00cc7bc83791eb1016e9228954806731fc7949223246e3e149208f8100663d8419687b10ede3d641378c7f1e52482c7b98275053e0ffc7b681810822119c1de893b1186249c90e8308806748dc7c292410ede3d641378c7f1e52482c7b9827524a20a6c14f82bb05ea0ffc7bf8f6d0302104492980b5019a031c7938f1f00b600cc2be891f117e22f449c80090e4e0f02929cf291eda06041378e251c520c54188873f0f961f1c22f84751f060ef449c88bf123e15f41c480531e4e009c0c886790486179c09752519f02011c0278f1f1efa17242d183431a39493e49b89f7129949067ac92371f0a1dbc90588972481493627c804f0ee2149a924c4f9009e1dc4294523988de203291bcf73247248da917d22f1e6d48de7b99249246d492e9148f1ea493482c63f8f290eca09d4923d223053549164fb8924a4871f043f6522f82ba0ed263fd20b04ea012c63f8f810ed60a6c14f8403245e3e12920c7eb0f761f047c1837d1ec148fe4fc893898ff012c9058f7304ea31fc2018f85245e48ee14d8765246d48be91c8f7298ff31fc78f804b241609d414b82e71eb248bc7b0923b01ee48f60b48f36a477030c904522fa41609d48c18c7f1e3e031c18a4c7f8096482c13a8c7f053e1d943b78f85246e3dca63fd22f1ec2012c9058f7308063e141a18c7f2472487a63fcf8501ae1f3c9058f7304ea3df42e485a318fe0a6c91cc2f5246f21847bf4c7fa4163dcc13a872b0e5a1d941488f7f18fe0b347ac9235856a005418a522f81720cbc917804b24163dcc13a829f0eca1dbc918d2371efd173e334843a8b93173c35c85c8a41709d418d835306a20d147c08f1f1ec21ec405c922b24163df43b89231053a0b9c17a8f591ee63dfc9108f29246a06ec320923790c23e1291ac27102fe062c7b6846708220c2449389e707c224ec1de5233847a098a918c3531f020d4478f83451ec202e418d9229245f0f7c3d8827107fa100c7b98f6d1f0a119c44488130612249449388bb1186255449d84a1088a0efa905c3511e3e0d147b080b906a63e043d8827106361d542d1920b245a3db42338309124a22ec4ea87d70452222479484031f0948b61fe9228a4170d4478f803706a63e042d1875509e60d147b0922b01721ec4138831b04ea48b414e872f0ede3e1444487d713aa276445d88c3124a25bc184851108be119c3198f6d24163ca2916c3511e3e0d4c7c085a30eaa0d147b087b1063609d417382f51eb23dfc3bc922d117627543ea522d9f023c7c3aa84f301721ec4138892513860c24394845f08ce20447b683db031648a2915c04b245308a47945227903a0f6a912cf292447011c910c2291e3d487e13a804f0ee20a6a90ec3791ef202e478f8351243702fc793815324330ed490bc4e71e6d48564ec921393ce2452908c75700720a1a907c7cb01a60c5a906c3f11f09482e0c583daa4130dec79352079e4e3e0c06692058f8e0c523f9c6e70d2a1c6a3f7c7ef0e5a1fca901c8df2403280448251ff8ec61e72096c65f121227bc4d2412b8256005409651fd903a0ffc42451fba3fa47ec5c485f3171547f65c38dd30bee375a8fdc6010bf637aa8fcc30305f61d943ce51f78f3a0bd43af8360a3eb20743b08842a3e7033c36751f1819a1f0418c51ef8f161eec40751ed90a221a48f5c4e513da27bc4b047a78f4e318a8f4cf591ece0d947b051e78dfe1a6c30c871a8f4f1e5460c47a58f4e1cac3d251e58dfe18a434a867ca3c70b2415e8f4ca3c31bfc30485870bd1477e07c86e904d146c638091b08adb031c1a380f68ac315b42b0867c9c87390c722867ca3bb11bc1ee873d0631476e13d846f07b61cf418951d98f920c528ebc4d91d59475624291d3910221fc3a351d1843e009a2bec779054d15de2be86650aed1f1627c86410eda14aa3e1c7c50f861b3a8e7c69f0411473634f820aa39726dc8e4c9fd1335471e36f8637238b08b44ce91c393de23fa8e0c6d9045a1c248dfc8fd13fa26da8dec5810b4d46ee13a8277060146e63c08806a36f06bc10446578cba195c45151b58e0214e42c386070bd146ce37f860d236314e42f651af8a7246b637f860d0bd146ae43e889ca3533d447b282cd1ed120363e383189017203439a880aa34f07c48d2c905140223ba8d1c6fd043621dc11a91a19146467e48689bf141111fe33e88590e8d08363e586ce84070834334820288fb11fc366847ca33b075c10e824ca3370a343cd82fca3331d843ce51978fb61f843a351958dfa08448c651938fba1f8c3a351918442091a1ddc3bb0839463e349844b10cd46362569188a3171bdc34086d30e1546260e68232a30f1b5430185a68e0f1a343835185818a032436751838e821cb4025829ea303062c1ec517f84da0a0a8bec04501f1) (q (ReplayFast.packedGroup 6 0x497431f8f6d16da3d847b383671ef210c4217840d06d23c9c1b58f8308d22a14144828d05d63dfc7b98271244211ec7128e2911861c943d883bf1f0224dc1ab88bb1e3e25542508861110a08a47c28f2923b62132461d261006607f492e863f1eda10342348a8505120a345b682eb1efe3dcc7b08271244211ec49883571e3e02e41848925124e22ec4618955127612841df8861110a20444228f84926349840fe8f6100663d9c1b38f7908d22a14144847b126249546a14931a4c211a45b6925d05520aac01981fd0c7e3d847b383691e4e0d9c7bc8a8505120a2c146847b04ea132c54b8931018649948ea493183fa3d840198f6708d22db41758f7f1f021d2c930827124420aec78f80b90612249445d893113aa0e9407087d4a4c300cc7b384e31ee52a165b68a8524c649847bc525d96da07f47b080331ece09d492e526383fa3d8401983671ecd2a1693180331ece3dcc27181fd1ec23db42338367150a3de2934c7bb0fd52a162348291051e2db40fe8f61244200cc7b3827506d60da47c18f270f1601a415c8a8524aa3402542c4cb150a4754933c22524cb088c013526380663d9c5b68f7309c607f47b0922108f609d467592631eda119c674847d09964972931c0331ece07f47b08c7f16da49860fe8f6100663d9c13a842524bb0dac1b48f8324b73c9c3c5922d80d20ae25b6c1fd006647a25afc73d100d22e645c800883fb3dcc0198f6709c607f491080331ece09d45b68f79245a3d6492d8015018e033478f81771e4e04d45af83771f061f1c3c5831309960ae292dcb6d1ef248b47ac81fd244200cc7b3827506220c543e38f831a1a132c1bb92071e4d48363938f80a40f01a418a873505712db65b680331ece03349064b6d80663d9c5b687c706ea3e0a5b6d20703fb3dcc234847b00663d9c1a582891e3e138c0fe80cd16d907f60198f671ee6138c1a58f1f08d20a2423d81fd16db3c9c0bb813516da0dcc7bc925589d63cda0fec0331ece0d34234922d1eb20bac23d834b0512496c7b984e305160a3413a8e251c5201a40fe8f831a9e0dd47bc925d0e6a0ae42679254a4bb09d49168f5900d211ec234828900663d9c7b984e3069a0bac7148e25051a0a2c1a5925b03fa353c7c183751ef20c642669255824a13ac0be41fd80d21e2c3e3880d057207f43a383d124a9496e78f8f8109f23df42e485a3153149563a1887f004e4946111848083fb01a43c582b9101a1f1c237847708ea132c217843109a22a5c092812f0e8e009c0be85e51046064433e91db03fa06f2916c03308d20a84181922d0f8e46e2916c0331ece0dc47c15225847a3cda910c31b00663d9c13a8337063e0ce478f8f611f02031c393520784ea0c526e5c7c90d9d278e4f389d893bb13e4295c5c10a55276e34b86468b7f16fc2d986ce88d300cc7b3827508d20c6c4ed829b008e0cdc78f49db88d200cc7b3876b06723e0247cc9f7126d233e46788f891a31eac3ba87d30e5227544fb89c2919b1284930893688d311a47b947a39aa61e54645446988d2012c7949263244111a623487a324b5231627c852a8f470d344ee4469a4c63c7c0198f6709c6481c7c2847b04ea38947148f810ea62224912925d0f4613e4027923b06be11a42c9852b249a18c434b922907fa3db4409883313c6230c4ab84a108be118492a8f791eb2494492382b5086210bc235c06f0cf911a63d1923b24c63c7c234922d1ed911a63d1923b009e13fc27c80331ece138c9038f851f022224912925d0ea6498c78f847b1c4e388c1dc88130812064c93289d913b6230c46289e312b220cc250863110c611842358469045614ac7bc86371e6e26644cd84eb11a223344d589b70d661c242bf85cb0de21c546e55265a40e3e147c088890ea61f623d1d2071f0a3e04444875324c63c7c7be85a30f4623144ed87d88f473df427992631e3e00dc7c085a3240e3e143a980331ece138c444922524ba11ec1148f2904ea012c14e83fd1eda499428685470b922564250846110c23de479b8f7f0f4613ac3c38cb3058a3d62932d2071f0a3e04444875312de230c4ec87d8a44b498c912925aa4c7011c92d834b13b949864fb8954a4bf164c07c525d88f600cc7b38765052a3dfc16f8c8aa4b700cc7b3827505361d947bf82df1901496603482b4a4af27e4499525580663d9c13a837106de494e7c18f27019a2032928c0331ece09d439a878b06323e0c06683771e4d491e15882b3002a1cd418c520793ba481c1a58f1f0ede09d4912829d080648a2915c7871efd48969158f1ea40f1dbc13a82990536100c91249dd9ec200cc7b391e906d227740348f2693bb3d840198f6704ea47a41b582b50f163e0a465c8cb13b924764fb891c88f711ec903523b84ea013c3b8829ca40f48ec1ef82750ede0a7402592071e51460e3c0879e9243230c490447b88f6460c7b651db8c7a190433e857709f601ac2f287890a89460e1f08f7288f70f7c0198f6704ea481c794804b031611ec8c1829f0e5e460431f831523b603347bc920d86e63c9a23dcf73240e3ca41ef827508f6460440e920c88f711ec019863ea4831fa43de87bf0d9d18fe7b08f6723d20d9c2128f7888f7481c794818b07be09d423d9227247511ee146846f08f611e4185830d0c7e207491d463f87be18fc91dcf8507e23dca31fc2752302) (ReplayFast.packedGroup 6 0xcc7a583f307ea3ca41838f84845709ec212878705de0aca0dcc783103e10a442d40b580663d2c05a8f6106923e043ab822b1f0609b418d8f7307da0d1c78f8035050e24544f389d903723e1444489308373178c22f81b88bc702d47b083471e3e0c1c91441b99ee602d47b083471e3e06e426f82291ef23ca4237830784f648420dcc81d04563e0c7b980b51ec200cc7a5826d06360fb41a48f810eae0d1c78f8035050e244c4fc894f0372078c13d82291e6e3ca4276818b08020f646a1840d08de11747bc82bf05b20e2c7ac8f7f250e3c9a115cf73016a3d840198f4b06360fb41a48f81068e3c7c3e3822b060e3e142f1846f1ef2137c4b847ad8eda2112183c0331e9609b47b983ed0eae00d4143891513ce276444487d2845702d47b08f7300663d2c136831b07da0d247c08757068e3c7c01a8287122e277c4f2891513ce255c4ec8e271c4638a439287ad0f5e0c1c7bc84df16da3e1444484a11066085c115822910c61acc4d58a01133218dc2d187d896db02d47b083471e3e3dcc0198f4b07da25c61148f371e5213b42008d4e8bc7207405a8f6104f60c64911840112e10c1e3e3827b08de0c64403880b019a034c3c485e8816b02d47ac837d1f062db41d483a7006602d47ac927b06f63c9c1838e251c52178c3dd836101863cdc11e84d7024a11c400591df0f852db601980b51eb249ec1bd8f27060e3894714837d1f0613a493f85e302a611ee3dd8360816b3dcc0198f4b04f602d423d82d91efe1e1c94392811e4e0dfc7bc447b9ee600cc7a583ed0372078c18d852b122627e44a7847b0bcb09ec5b682b300d21e2c90440b586360ea42f2878b016a48267c183831e4d17960dc81e305760c6c7b980331e960fb4295891313f2253c23d891113ee24941d3827b04da0ae40348f27017e0dfc7bc83831f06134c22f83090f52201a23dcf7300663d2c1f6840d084a117426f8f78837309ec9048f59246601a4915847b03723d8418d8f7300663d2c7128e2907da14ac48a89e712ae2db41d383a9016a0ae4212842b085a3de426f8463070212847c18885101222dc2f2867d0e2e3cda05ac06916da48ac7b980331e960fb4295891113ee249439b82ab0f163e0c3db83811ef202d400e9224816b09ec0198f4b04da0f7422f8309016a48925b6c27b056a0ac43c5842516d94a1e3c382ef24b148ae7b9827b00663d2c15d82d924560ad2919d2091eb211ec0dc8f611e4e0e0c7c192178f16201a295c0331e9609b4295520983723d8493d9217241114ae140893704fe1d5c7c2852b1f01178e8dc92870602201c40584d724fe1cac2f1847308e2054c367836111361fa437488b2a42f485c9198f36a50f46e4180880b023e49fa941c917094225664ef8958a423062c200922688f706e47b0847b1e3e48447ac83791ef24a0c1bd8f2702a6485c94384d104c63cda943cf37250b08f426b528383723d849088f5908f63c7c1bc8f7925060e9c79b837b1e4e08f426c528386f23de479b816909ce0eda93fc4e9076d48467b980331e9611ec78f83ed06aa3e043ab87a90e6a06e47b0831b04da49fc1439211050200a40008f290576062c9408f7909be118c184892513ee255425088891f0a10040d9528184f61094159527f8f520c6c0198f4b04da24444fb892524fe0c2422f9276a4ff24544f389571ee600cc7a583ed0e6a0c6c13d80bf1e4e01a415a82b9074e10947bc84df08c6128444288aea4ef1ea40198f4b04da0c24231927f1ef111ee3d481b91ec20c6c7b980331e9609b401a80b924ee3e043dd8f8307da11ec48889f7124a0c241c0845f06fa3de47ac927f884a476a23dc31b1ee600cc7a5826d050e09fc3a882bf1efe11ec7ac5277837200cc06b87cf06c148ce0ae9232a4971b9c32341b9868e3c7c0dc922892e30d1c92541b99ee600cc7a5826d06360d247c08757068e3c7c01a83ed050e25c448a89e713b209ec0dc84011f0a222493b927ea3bb09ec21283dd23ba1cdc00a82b8a4ff22240c580331e9609b43ab80351ee60fb4143891713be279448a89e713b206d431888330e4a1f4a93bc0331e961d5c006804d1efa168c3eb87a9063106e60c5831b06923e041a38f1f12e200cc7a5826d0eae00d47b983ed050e245c4ef89e504f60f6c913873d10223e1444488330c6206e4006831892e300cc7a5826d0eae00d47b983ed050e24644d98971122a279c4ab845f08de3de426f84a1111208a47c28f290802062c0d981b7009a49da93ec0cd062949ee1bc8f78a4f31eac3eb52779efa18c427985a30a2149d60059225a44a0492939c9b312e149c6019833d1e9549be44287e924db1cac403526b8ebe460a932c72f0e7a1fb22e1c5b70b861b3a931c0450365497619e8325067e3c7c7b08f81018e1f0492e5261818e0c4292ec347062d495629e8026a4731cdc397879ea4430da47b051db84f61cd439e82b9002e0f725b6cf8307023de2542c27b002a007415c873707b927567b3827b1eb20dbc8f4837106da3c9c7c18f79019a48e2295c76700663d2c014803b007200d47be8f291e3e13e4320852a926f09b43ad83f9050124c63d587d29187222425048bb8d2e19f23e2c04d0c8206ea23dc78700663d2c136828704fe1d2415d879e88d301bc15b41fd809a1f12019c1fd1ec200cc92e863f1eda119c930803303fa))) (q (ReplayFast.packedGroup 6 0x1b3a984c1a7004d3c9e345918b10623c9a983c1ab004d4b2637b86d710de4b22982c90513fe08cc35888a2a60707b448a8866886b0ecc2774433886619ec21a52bba57621928d0d1a104654c060ea92ff8d32081a97ec6bb0d7a120297dc62525f320ac31c46478c5220fc32352098e06482297bc2331c4b389427252338d7a1ad491952f581464732979d1c913d54bc604a8089004d254e4fe8952a5df18942808634a5db28044a152eb93d6219a7c1c6250da6462c4188f82a5d348a44f452e78a5e268e50089a30cbd4b963589210a45f48bc27252e38d624832970c6990c8d4b7e1f2906692cf25a44b352dd940e26564f08994a5b7066c4158f66a5b301f40f852d384221bf496952d7833607b294dc6fd098e4a6a96ac2110dfa1a2c969c6d90e1626d4500890525a3130c8c452cf81c23eba1ddc85308820eea966c68b0db21c2a965c6f710a621dc25d92c9914648ac38552c78772112c20e49cb8e9a1ca44e5895b12820dc420d842103060f0a962c1af0c8d4b0e1e28408a5830f1421c52bf8c5a1b3a95ed185004d4aee32c855ca57321bc90652a58df6215495252b78eca0a62957c703255d4ad638184cf256a017c12552b58e06133c91e8ceb25670874013529b90de4a6c8c452b18d12181438452af899a4642956c6d923d14aae0d28026a49718a492552a9a3d2070c4e08233121f25a448752a78dd2185c38d52a5898a228a951c9ef128d4a8636c868d23d207b494fc9b9253b27bc479529ba33e483294cc3e91402250c20e4e239c4627fa94bc3710841494e9298904a52b01140d99293803a03fa948c11f0bd14a3e31486ed0c8d4a363148646a517144c32152898c16161c2e35281a14a42141be9078a4f71d7c3f55277a166138c84d52758c52190a938c9bf137949be0c583d4a4db23f447840b3a34a07b2058c0b1001602ca930c6fd021608da92ec07d0ab1496e1e2847ca4af0f142404f598df63d62929ca01136948f638184cf246707741234f598e1626d4500890513fe3d62918c21f022e09127b3c6870c4a3d9a4a5c969129548be4de89bf12c93dce0c9840493373dcc4cd522d90de462c906922b936a48a650089fea44b07f4866521b878a10da90cc1330459484637d8855095e228a906c6fb10aa131c451520989a207748c851e98d1a1c2a8eec5390af527ee4fe89fa9f07472c31c4f81933627f44bd499d93de26727bcc6250d0218e48e5918a9ee727f45014f678c7207b47b0c99b13fa23c27acc2330cba228a79bc1d5040d24364df890c91fb27f447e4f2790ce389e4de89bf13e538964828e23940225726a1c4ad088a42ca680c1d123211fce37f87f299ef14bc2ac4ceb843e091a141c03b050531fe37685130c892db622c869303e127962c791ae93ab031c90249718f1e1e3433e446984ee1e3c234494f8e821cd403182b4924b011407f491593e6218e4df88f69067031c07b47af91f2244231fc75f0f3d17963b0879e84571d7c3f6410184da0ef40018286816b02d44ea8101016a09ec019822b1ef210948ed8a850bca0c647938f6107063e0c3c582b323720c122f2c06907e60c1415845e38f82031c1a78316845702d47b3822b06ce3d822e1d257122508ae08080b51ece09ec1ba837324a5040605a8f6702023de41158f6106da0dd47ac8f830a571e2c239c7c7100d0fce3c3922c845702d47b38c7f0203117c05a8f6708de11cc2388f6102020dac7c141019ee600cc7a583ed016a3d9c7b0831d09c60b44295891513ce255c2508885122227dc4928e251c5208ac3d487b11f0249bc08085c306b108ae05a8f6700663d2c7b0831d04f609b418480bf23d218fc92d41019ee61ea43d88f810fd61d9c3af9230816b3dcc0198f4b07da00cc7a583f31e3e00d41158101016a09b42f1845f08de49c47b0827f0172244448a89f713ce249446e83090f521ec43db8f811f0617942c980e7026248622f2d26d0fd9178e2f285e31ec1179608080b504f60c44189801d019a1f1c8ee8f271f060e247ac45e3820213a405a83b51e6e0574793837b07063d647c1842523b6485a1fac0d10d9d0fce13d83f50bc609ec05a83f524c23d841f98153020202d490c43f38bca3e0411583f507e614ac48889f7124a040405a827b1c523c9c05f837b1eb2109493b83831f061e2c15c8809002e01bc1ee85e90e5e16dc3f645e5820209ec2f28015018620ca2f2c0b510c604043d7886307ea040405a827b06f63d641c184251f0617943c582b9001603ec1d684d290c71ec40198f4b0eae08ac1fa83f30a5624544f389d9122227dc4928101016a09b42c987d709d248bc79380bf09220c221fac22b020202d47b980331e9609b422f846f1ec20fb4192852b122227dc49283f51f021ec490d83088f5f1ebc793422b82023dcc0198f4b057e0b647ac822b1efd0fd67148e25020211cc23885c3016a0fd2419cf2707060dec7c18f590f16109415c47af82a649d407d43f5a47a03f2080c3f500663d2c1928f6107ea49c478f80b504f600cc7a580c7067e483207ec0fd001a04021fac7af07ea3de405a8f7300663d2c1f684df19d60f1467b84c51a1d1f663e0831287eb0fd43d7c4ed1e6d0fd613d85e31ee63de426f80b51a02118c1fa8f608bc700cc92e8f4a87eb3de405a827b06220c4c06687c71e4e0e2c7c143f39ee6) (q (ReplayFast.packedGroup 6 0xcc7a540b5816a3db21edc27b07b50f7613d83dc87b309ec1ec43d584f60f521ebc27b07ad460613d918084971c0c12542458e0609128c8c7032321091e381824684931c0c12449bd8d3626f298ac4d12629178e13c85e2a50f09dc943520f84f2483a49ec34512794676381919ca74b073c102424d8e0609329d1c53b0cf94e8611886af0ba94e7e0e387078d1a1bdc0f8929f0e0d4e762c385caa72b4ba44335329807a02a2982c1c708414ab6314883b2651156e3ca855aa4631c0429c867ca3d3081c10581a725e13e06381923093c713440ee8436937b1bfc37486130e3525be4f1896e92ff084494d48f79f02155a479c6f723d226f44dc89bf13de27cc47993048c871bdc956455b8c520204349845b272a197432c81f111ea23dc4f089bf12fe27cc2ad886b09fe20943214117822e046c01352f98d261b9497c53058d26116c040879526091c2e37b870aa737084496853998cf215ea9cbc44910a6219a9cac6290d26116c3ca939110d2196c4f889f313c226fc4bf88f70ab607a427f81930c894e4e26491a0a7231a4c22d80810f2a07c448a8868a71f094c103538d8dd218242e2538b84a648229c4c6ff04a634029c3c70511614e160d79300a7071bf40e18232a7032f140cd8d28a56f09d495b537f891234229bece2309c94dee0c9928c875f343424483af1a1121ee43d88790e8d4de630585c4a6ef1af4366889c92fb27bc4be4969a53e07a2481c96912054c1698281f09a3717cc68d537590d227a44ffca010df627fc451493b93ce24ea9b9ce2710d14dc643b86fb09762154451536f8db24db643b821709823d667ac86510c9e46829b5c0e11f554c6637d887710a221a498c89e8a66701fc99952918e0614e43079290a6d311249b3c85310d14d961cd9331854641e28d4c69923514c4e43b86fb26254c6e07880268c6f189431b4b2990a221dc98d43af96520ebc6868c81266234ca28cc643251614643f65331a6622f129b0c19b1ecd4cbe03f814c96532ca469952f78dfa4bda482c6fd09ca25744b08a0113de24144f68233260b19744344b29a65e0ebc68686eb0dfa320425a936516524d9c328864f260a28044ae9360a6cf32041088b29096a1bf422b885123da4d843ca895d16ce345c500890513fe08d44538103021a1fd48d98d22a6cb320412e935b0f4a115c68b93638f2a42e24a3c90913de251c995536188ae1392999d333029625f44f788e2a6bf1e5468b535d931e237a986c6e326194d6e12e91e6a6b309d42035357912e17229aac04b03694d26203934908114cbe9978d2ca66312d442884570dfa070c34993312609231e00489b3118d4d4e36c821125531bf495451a9907e46a2902c27924094d460e181eca5c318a437792e0a69f162c367532f875e3434640845709624cba9a6c07b03e1462637e84c723114d2e31281930c714d26025829aa68f064c06b822ca5a31bf496849658cf208121d7c965075e30aa9a0c2291f594cfe0708fa091cf25a4473498f9402263a1d7cd0d1902115c1d749438f0220121d7c9431a1a320499f825707320ebc8aa84b31a65409e43e925696530e8c5b34943990234349a086eb10fa128c268933f04ae08f41cc83af204e0e6476d86ff0e3213948ab895d1402250c594813702763f7c7b29345a30a4d0e01e80f696532ca45ad8b6910a2071c99e533fa67e32029a0cd0d1902094c99fc3b107324262393c2790e4d07ce471814a83d307cc32881e8a67b1314995533ba5da257299cd29d12c14cde3128685034220c436f8638a51718a4945533581c217dc0a44c7f8c5231fa999c7950d1e01fc29785fb0ab94cbe1cc922f8dee48ba994c5190c851486290805093b718a4377883f13b54c9e1cc92d789661392962c68725ad46a631486ef2589343e0e88703049e09141058207022e343a873d12d05c646a2687c1a525e1259643e8c8121ce343c6978c2f08ae1bdc9668221137a26fc4b2932709024ca41e2849319e54ca634586f7259a26d45008943137a26fc4b289f3265212ac67f53298772115c24984e519e60f1467f885308360b24434532789464c9a873cc811a1a4ca487384b30df630a496689bd137e2594885c457264d439e37d887d04421204241827b0772442c98a9209078a12cc0668c8108ae4cbc0ab815d062a3dc48aa872d0e6a0b4c163829924b2439a997cc81265e25944df89bd259a124c677532f88ae124c27283a316b1442e2598c8108ae214437d932f221633ec5e18693038e10744a19331940225744f488ef09ca21a417081f0a217115c34592cd137a26fc4b289f309ca21a417082c905aa3dc4899910b00c60adc020872b05354cbe381845710a21bec680824f265e2d9467d83a309ca257450089430546106a997c4570d164b344da89bd140226fc4a1896513e6139443483a30592106c5ad532d92ce1392995c2a308414ca625186fb1902115c1cc84e512ca26fc4de92cd1a5948be91792cca64f0e64272492f93c224ba992c62925894c8e26091a18df64682981c69326054c860f591c38dc6038447991c304594c7e34986e50c4a066c4158639263b4bcc433531b8d161bdc36c870b136a4c6650089ff26254be6312819b25f14c5e0d881a9004d4c5638181dd04420932989c4bf11454c4633c8677086d4c3e377889ca61b0384116530b8b0e) (ReplayFast.packedGroup 6 0x51d603182fca8e750bc478547191fa08b2a17c0e1285d51be0398144a8db070c1089444a8d7071c22592c4a8d31b2444e5467932a281c4535465821a2722a31d31d0c7151863fa88a0a8bf0124293545d90424602a0ad415140d516e2e992dd114151668e38304a8af070c08681eb28ab4a744fe54539d12268aa28c52f021a51444fe53a1a74218e2a28c97d0ab9513e4be8558a7f71a44412864b09fe157c9fd8558a89b1b242e6544b855621643c85449808602aaa23c29110f551160858230a88726644d0922912062284358822ca777086c9dd5441815650fe00b81b2a87b2654485543b90de4fa2a1cc87b0d9d4d2e412934aa86f114c0f694358cba219aa19c043007a1722a18c5c5009214a2a17c6e311fa260c11686af0b4d50b602280f6a8573d840f454298b121d1aa11c98f2452508aa13d33710624c72a12c8570792208aa11c5d328431ab4450541f8d62228aa0ec09f0a3615d2a0dd20124524b8e9719188a833114c418819d2605505e11083c5262a120423e888124b150564ca85d6a82721bc42888a0a823042c2648237233e228aa07c2210499503601f80aaa81713144515409803a06caa03c8cf141550163b0919928071cdc42153c383b24f0aa00c0cd240927f6484899313f924569f88915231d4ffe45c8910a7fb14b48f053e9898e4fa490653fb8cb621840f853f990ee4fde42888a2a7eb200c453537b904a4dea9b3c44b26cd4fce2c585c6a7e3071c22581f0a7df14bc2ea53ed808614929f5c5890d9d3de60ef8f78a7d328244868236a7bb4f744cc5357a516144c9ab53e78dca066c8e292f8a7cb13249a953e38386084411853e1a40226d438553df8db21c2c10889b527bb480411853db8cba07aa9ecd1c9136e1c2a9ebd2dd0ba54f564c5899ea76f1b4c41893b685ff0a8417f53d38bb24b7445253d18c6e4f3e8e489b70e1123de36d850111ee18da4d2c9a514114f360eb8026a79721449e4c86f11454f1e122822109a54f164bb854b0c6d4f0e1e38190a7831db429353bfa5e618d29dec7f5109b161c2f34847909a1cbc42352eb8d0e20ac36e86391ece472432e92eaa77721dc25c91a08b87170c1d253b98d5e17529dbc709239618e29dac1d703214ece325924d081547de371819b258a14048fb53b1918e26a29d7c7630a4d4eae349819b25f24e867b081eaa46b0aa491a539f818e03fa9c9c85110de4e4a99ec04f0ee20a7a999d201136a1c3a966c5810ba54ad61fe82eb08714ac62a68868a5431e4c182529f8db24eaa923c3c50865488e93a928d0362149a903c04d0a4d47de7b08636a3d314e42b951e3a53e190a8ebc447273d471e01f80430c8947060ef80650cf946de41281930c91468e29d87469ef307640134a01a3ee1e924fec6f9274127e634c91e88a3318a428c49f78bf64cca4f7c1dd256927b637b92a093cf18948e349e18dee47024efc8552679275e3698f7893a71a2c96549cd8e06475a4e4c4c12345271e37b92b085071d7414149c58dee4b324e1c279248d26fe13c920692631d2c49847d984f21f624d9c2c723c515f600f922284e709cc2be48bf84f222fa4d8c699236d08d637e82348e1f1bdc38743c184e60f021dfc273077d0f0e13983c2877b09cc1de430984e20c22286c4f30a19143e279850e8a2313cc288428184da0a02143c26d050d175637c85d48c73189431c46358c4a18d2386c6f70e19228e37d88a284731bf411c42318dfa08c211bc6fd046d229637d88a491431bec45048a98df622a22edc6f90bb5176637c85d88ba71be42e945d78df2175a142c26d050909fe136827e934b26fc4d24975937e25d2460c9e71181235e4f388d6934f27e44d3496d93f225b2489c9f9122526be4fc89d6931727844c548e593c22392491c9e112451dfe4f7877e92ef27bc4bb498793de27b24c0c9fd130123264fe88c8930727f44c3495b9402260a0c2ca01030923ae4ad88ea91d3256c47449ad92b6274a4b9c95b12e514de4d9853691b326cc46c495193be25424d5c9f7135522e64fb88b88eff27343bf4729938e1ca24d5c9c30e5126a64e48728934f271439446b393621aca4d2c9af0d65260e4d586b2930326b4359465f9352197a4bbc9a50cbd25d64d3865e8b0b26042c248eb9306161229bc9750a6d23a64bb8536830b23a40c248c991d60612004c8c9001123064608008a6472144153c87704364c8a137c26f054d4eb60e682338dfa08ca9d5c68d0e131bdc38453a988de0c4c39e8311274f00741ed528b8d2e1bb494552ad83a2091a453c6fb114d463e429918ea31b1bf48c652a78dde4ab293ec6ff254d33ae3818ceaa4df09ec9374d018e0634021f9c27707e5496613c927ca44f09dc92c49d584f227528f8c27923e147f63b791fca43b09ec91351d987fe48727b6c27923b1203613c880c853f09d414f429d84ea0a72291c4f90a4514a627c8528904718b441141918c5e064214cc27505310a6e13a829a852f09d414b42b784ee0ada15cc27705710c4613c83108e371bfc38d42b584ee0ad2159c27705650ac613b82b08c9718a432546458c521912324c6290c91164627e85908a4b13e4292452789f2149a2f4c7010bd1151627d8544863309e418c431384f20c4a18bc279062d0c5613c83148bd71c042f545e78e02179a2f6c7010bd917be38085ee9e97)))) (q (q (ReplayFast.packedGroup 6 0x4dec0f655c58d2a1b9cae1881d23025712a93c8532a4d57263b38844ab8f1a5437395c1a4ea570494655c5908a1db432255c3a51a49d40c595c1809a06caadfc6bb0d7a120aa78c4c729e24622974c86f10ce4ba445055bd90f652caaddc971057156e60708601028d56de2c78026ab6b1a5c63f55b386de420aad8c045009219129ebc8030a5e16049eb88a8822f568408b42ff8f260bfaa2ec48328ba11f208bc1172b5f5684125824903b64742aa8c0472aa156b60618128ab5722242d543d78e5e0f5aad4c4cd04421202ad3c2210491569633486790af1568e4dc929e9c4f463c7138642823b150408e85e88fef21d43fb88a085ff01cc17f55758e7a21224a5c94b07ce55d24a5d03107ee41921ddd37112960eeaad0c21d03ae091a9ecc6d327b14ed610e93b4ab3f1334124559d83ae4abaacdc7e70b99546e06e951aab3323644e85597936e190aacac1c713d9564e2fa95918b02175aac7c499017556364129302a84f1a14a13558b84221a4c0cc84c30165562650588a6ab0f21f42405585838e070c6185299a53223baac1c82107b14f360ed93ccab03066c343821101652fbe342868f17dd5316a628868aaff1a6c30c857aa5cf1be497353618dbe071c9b0557d84224e0aabdc69300fa4fc2abcc19b17a54c7698e8634aaef16443675507822a541c11c53d58db614049ea557587ca40b2059c1cd01664eb2a2bc52f28ad55ce0978611024954a64299528aae30d648f8d1f106c555be42988511b3d55b6ab68331064a0cf47e6556daada3ee419590eeaadb0c7c19b8fb6aad7061c0f051479fd20cac8a355698096559e3b7829eaacb558c26484bf1885558e26184b7098a31625fbc68b17ed55860e180b32705557e02688c4a8af01f4a2b555da54628149b8555b8d461c2aaacc8a724561c225fbc6850d262fdaaabc7850f0619f2aaac6d30c7154d64c185aaaa6754cca9a555395121c22a99c3e92a6555463b58357053d553e3699462aa9b071c0f65535aa6a42c2aa5c8512a51552634288310db6518aaa3c5010c6d55161d38f6ca72b21bc9ca88a2aa8721444298d92aa83219c7138708aa7f21444298be0aa7b21444298d98aa771a4c4c3929d10d219740f6553989023db423e5537801a0c52a9ac3e520e954ce1fc9064aa630d3c393552f8d4a1a8c8d0552d874e0d8aa95c30d0e8d252e4a58a0aaa531a1441586dd28c5549e0e39302877712ec1dd4f899f123c9409f9012aa4b1a2c4f0550f8db21a2ca5b550583aa473205dc0bb1a5153eea7d8572a7bb0664a8240bb81762f12930c4cb078a4bf25e0c1cd24c102ee68680bb04b209845b38c2b27ba22ac6984a8b90a221dc8c584bf151327fc4da49a9a6da2eea464d1cb266d1ff622d81bd80f607a20dbc1bd001e06da3dad22927f1161630180e113c1152e3c382b881772f0436f86251a1a13aca878bc527022a245458d2d1a661bdc8c58851136a26dc4dc922911fa472494e93370c6e18e4a358cf10eb220944138cfd26aa342410b936f10ee256c1168c2b1146228405d87b50b32118401b825516ce152c0e081c51182231c2c287fd1351152e06e89a303d6232402c854b2a35548e0e182112725543e5e28d2d2a1e34c2a90c00d015548660e182110d0e066c36f93a10c7226644d0920112064864118551f92b623ea9eec1c304224f9c97c93ab02664f72a8ec19908a627b2a8dc0e101b25466286951792e60022a8ac04701ed544e0668026aa23024c01349bf819a26fa20fc4ed083d505e2679416aa17066ca85550fa31626dca86d1c925f1542e22592eaa37f46fc321550984224b4490089b50c85541ea1e85d89e4f114c7935505887e07b29a6c45b2699540e0638314aa03506c4da54ffa5da23baa7ec063265153ee02188c4a9f313f436754f78ede210aa7ac115046153ce3698708a9e3467c453491590562452930c4c324c153be3e58314a9db1f2ca75c0d30629486e33486670996486aa74c21b29cf12f411a52c7a58e1202a72c94925462434971ca0525c5538e1109026a6ab0f148138409080e06249aa54e1808e0a7aa6fc85110cd53764289312a9b71e643cd8746a8f30434a3c85d6a9b31abc2d554d7821a051a693c10d0461107e4dc929d136a4bb40e381ed03e2064c039840906060ee4150841e9787086c25e938297832f0c5e0868d1a4d2f0e34386811785475e03d91d6a9ab25cc48d54d38ed2149aa68c027299f087c0908244a31308448c454cd842208caa65c5450cf94eee0e693baa7ab18d49ea85aea99318d4979d2f310c9531e07085011f5153164ba89f2a98725dc502547fa8fe08c2a60c10b046952fe3b09199297b1cdc42254bb8eda148aa5cc90f13e952de8df870aa96b27cc938870aa967206c42254b183a602b2a57c0c301ed52b62208866a95701cc10554a983aa082aa53c5390bcd529628090b4a94719ec10354a18eda14a2a4fc52f2599527636986810bfe14049e8549b823a009a9ecd3d90c71526629487690b95525e03482b8a92b218485d54938f2a4da2a48d44d11394aee03f87952575523e0508202a91b0284105548b87a2208aa44c6650cf208229e4c8552791521e3b888c4a3eb10148fa840aa90b19ec1055483932a26eaa40c1d1041551fe32d85d4a8fb17d4966547b8972086c9d654798d5e08c2a3bc5390c3d) (q (ReplayFast.packedGroup 6 0x1c0c6098b3502d603cc0a8859b1821167e3808b49192a05ac07981511926166e2fa8e688b2b193c76383572cce0a2414a82930dea1bfc38186b50cc6337c60b8b5102d603cc0a88cc51cda3834734859b0b2a167c1088e67118a214460a8c99098e4eb448388fd130208b443781930c8e337260ac7030dfe305c66f86c30d8227246648ca88c9f3b1c5a68289182a193c66b8cd990a2272266bc21b0e021bfc66f8cd30bfa335c4da920108c608d266bc6ff19be1a2c3874a898d0253ca327c2890e021b0c36086ff0d6a198c3278cdf19a632bc2fe848509060f141fe83ff0946327c94681cd1d9e3362327c35705121b0c36086ff0d6a193c6548485078a0ffc64c889d039a50ec66e464f86ae0a241b387010d861b04544865d10aa08dc90089b50c9e329464a8cc9878a1212327c64f0bfa1c3a544c701199232942fe8cd7195a1b5c4378a890e19335e3808ca50bfa1b0435a889d107e329c34586d326661ac4aa94cc98e021b0c36086b50cc612141e283fd07fe22749468cc919a2327466b85fd039a3b3e34094f324a608da664c86f2592194434093e9192d30565a6835705121b0c36086ff0e061ad43318c1d182e3324605848509060f141fe83ff0946302444e928d182933263818289183a21dc37f8c170e02304c2fe86d90e1a26d41b3836b19913b1e1b48b4c999348a44524cbb8e021c0c605810d1949305660a8c1b10aa1a049644cb38f16203a5a7ccbb092232825a6c3572cce0a2438086ff0e0659b46648b4d1c362d3c72f81391d8e09a40b580f31d923b3c2718cb7196a17d46594ec79da61b0433a86b50cc6096c10484031dae22744448b54969f3b4c38086c10ce619d438186b50cc60544061812700d23adc764820908060ff476b889d1d8e10e4444841119392d3614487010e06058c5a680ed169e59c472f567386de3ada5a7c7010e0659bc59a8115169d59be380810f199d2d360b195dd1cbe59bc767813d169959be37f87010c3d3326664966f1ce559c602f8126969b1c0437f8b51169e17d45a6566f86361bfc381826704ca1374098816302d603cc0a88e1b1d9e397c02a802d074a24d446b80850a8e15449268ecc99930d5c76982890e021b0437f87030d6a100c1328ed7113a05ac07988891d9e337466885f5199159b6b358ec506a238eab35c345069638f2b33c2891c6a0d2c1a88e811d0a0dac75196671d0959a6380880aaccf0da41b28e591cfe59963c59226acc700d413f565f8e021c0cb2f56618e021c0c1b383731daa39bcb2fc0cd2cbb01a40975119a2323be476e82d51d55596e0e684c729ca108a8ced19d09d6091288cd1191dc60b64754511985a20b7c7584f7b9dbe3b141c08ee68837106c16c82d71ef53d2625f84c91845106e88c82e31e91106620d865d083159662248cfcacaf07dcab5517f805e45fab2ac7c106924962b29c03522fd5946926852700860c12827d651209e0fdc881565187ce0f94821564f8d3a097493e5333821a17f49998234ac9b200c452564b8a5e17e42ea56498d3a097c1035647903a0f62aeec03d029e57726f5d6471ba617e46f556478bea17fc6eb56458bce17bc0ad8622ac5301840fb9628a8731bc4a1c456f8ade1d8c0218528a9af17dca6b53d58d064f52b21c6890bf21c22b20c1890196009a468c74b11a1508e344852f0bf2200c3879423136958fe0ee84cf04aa092ab1eca071412265493885d30c9a1c22b1dc699012a06b4102563986260c640638362ac6f1f043b5834d0fd958d61a5804701fd58ce15184c5226558c618c8358abfb2adc523844b2bf958beb17911121d60b2c7a6562fac5e0afc16b8f5aac5f3dd41609136abfb2c2455b9361148d3d46008801f01ed3d0e7a182d505920b8479f4f439e860b6c1618f509e8757f47a1562dac5a0c7c19890f4ac5b43fc1929142ac5758ac7f283311f8158ae19e833721fd4d7e9af8c80ac5300fc05750f3803a0f627dfc32b064a3efa7eacfd5067a43cab13c40b2c4b062c1ee5623ac460cac19e90f6ac473f641928fc2ac43003400e81b4ac3f002c00b81b4ac3b08ec0658124ac37008400980fea29b586c8a6832b1ffd586e19683431fa158661489617907a101ab0ac5bd0c3d584e11386cea2c707ec054511ba2c60cc419c911aa2c743ec19f9162ac231dac14d471f88ce128438f895712aa484c92282872c1f0004184471f8e4a1c7c23384a112ae484c49d828700060f0ab06c8e71381582e1288246ac1303840a656078ede0a62b02cf9f064a3e6aaa8c047052d44e687291392aa23f22b01d1852859580604d95ff811e009aafec2cf21c157ee151907aabf30bcc14b55f7803a06eaafad1852b6203daaf9d275037557c63b58298abdf01140dd54978f16525aaf6c78310b557ae597860317e557a6345870aabcf175c3508708abcb1b5438455e391221b3aaf0c1230242009aaefc0492bbb030c07c55db818e03e24e8c9d10f2d5766025864aabaf012c027864490131ce439f8808a6e74dcc38455d58e6600443a281b3108a4a32ae9c8db135b26b43cb552f839a214c34584c72a5e5406a80870aa6f7261c94e937a98ff1a5c9458c7f104a064ca9355d188fa12041128314ab9f242c4ca89090dfa043429789770d4f1a9c2ea5471a8e2241aae6c90701c21b8ca3855cb8d2607b29bdc693231e) (ReplayFast.packedGroup 6 0x198c2098005102e0d1c72184e91169205e00284130e021c0c40a8e451d9659a47818383101e399240ac4e904331c0c5a584d8800b1c043818e3d000a3b14b348ee707063984061812f00d20df475c4183829e04aa002c4131c7a1bd42aa831b069e0f7c77287570502246446c891111f23b7c3818183000a31b45a7870318a2303452b8c4509b100161ef86ff0e06137426c84d7081a117c2378ed9077a000c0028e8504d2099c098816303c6020c70e418387be3b943ab8281122223e448e8edf0e021c0c5a884dd09b2135c206845f08de3b641df83bd0e46205440b8005030608641378eb92cbe39848d0811519a62bfc4e64b5187be3b943ab8281122e256448888f91dbe1bfc3818c4716a23a1427584d9196e2b4c6224b518e062d42623cee51dbe1c0c6238c6d88be2d42623cedf07be1c0c25082110db2221c7428f5909d632f46d184d915be311620689cc96a3135c5a7c4eb1d092736063827907be19cc33a845f08de3b6421c8405077a0aa4022817f004d167e40b818304324682209c5550d861b0425189cd090612041e28b4f1c7a167c76e84131d72597c3278e6107163b9a2cfc7010e06167c6048c47189e200c77385950c9e0bf22cfc7010e0613246c681151cc2167c7424b4f86920d1c5a78b51099212c464f952d1af52d465a787031812313ca9684b318892d3e38184c5098612ac5a88c1c939b15544e68b4f06920d1c6368ca1194632bc258952d1b45328e2648ca198da1c0c62c8c0b096654b46284c6d897e12f43818c1d094a2d46a968c60969f27345a78e3c89731c0438184b918da12ec62344b98e02130425c8d8c969f031c4068ee7070f0e1c75c965f071639824e6c701139a3b141c0880b1dcd273637a83df139a2d3c48d88cb16a20e0418d86ff19423b444988885115932861c3838b1d6e4a1c72f4b51870238ec1aa8ed2969f09b418d828304fe0a0401780390ea21d6c3ab8b4f192a0d547238e0f1c662d447294c959c5a39e47888f0716a319042b749cd8e02202c4e64b4f9e1a0d5472649cd8e021c0c7288ed506fe39bc407c15302551bd62aa8e370dea3a9c5a78b51139a19d4331816902ca082c4074b519d4e1c043818b51075604ac4058e5b07063ad25a8cea7169f3aa4b34836b1d69273675387010e0604ac72d837f1d5a27345a5cc9509ad250e381956491671f7c3a3480f8dfe1c0c1338e7c8deb155471b83471d521bd4b2f8e5b0c9e0ddc75a464f8e02193a37ac3470e021c0c37a8e5b0256054473e46f59d4a0dbc754464f8f8e32ca2cac7010f8e250a2aac2890b2a0d2cb35855508be193c3808cd30e06307408a8e31019a597c4068e3906e23942327c2890b2a0d2c2aa845f2cce19c433986750e06198c32784c11c8613ac26b464f8e021c0c6098803101639422aac5950696599c14487010ce21bfc38186630c9e337c6668c1719520c3440181151ca238c4407812b0f02055c0af8e4d1c1e15ec7248555197d193e2ca966b06960d34b3382890c9e1b0436188b309021bfc33a87030d6a198c5a584cb169a227420186f50c8d2d3637f88b096971c0c27584d89167393c36087030d6a0ffc23783c51ca62274722888919ca306c2638c9c8c9f193c4598e0f0e0232943818c0b1696057c08a8e3096971c0c3808b4b027204ac71848b38e021c0c0b88b4b197638c406696708c9f1c0465286bf0d6a39242e5864e8b37084436c822c8b2b16542cd8e3b2cce0a2437f87030dea22cc13283ab02ae38f41b48e3091670a24b3385950b361ad437a87010d7e1bfc12d88b31c922d3430f86210ad617325a6c7010dfe187c3f388ac91672d4c38086ff19b6222e2fe8cce8deb1c0437f870304ce09a4051817102de39047248e3d09c632dc65a85f91961166e2ca86f51c7a38ecb33828906360f7c36186c10e0622cc729888b1c82138c5a683fd090a38fc2cd84671026302c65784a112ae24eca9783be969b390470786ff0cea198c719820903ce2ebc36c8b4c911722cc729888b110a383c71d86c30d8219cc33a87030cc639042718b4d04120ff40d784851c7e166c5a7846709d6302c6578ca7086e48b46484b4d9c8238ec36186c10ce619d43818b4d07fa121471f859b08ce302c6578bad19421a342759501086e32425a6c6c30d821bfc3818e3304ce079c2758b99176a2ebc241936d175922ce7078e3b0d861b0433a866307fe100c1048e41090a38fc71981e708ce2eb237ad6670dfe0d4c37a84ed11651bd636086ff0cea1c0c35a8663113a100c27686478412099a2cdce3b0d861b0437f848516a238fa2cad66705121b0c36086ff06ae0d445a685950c8e1bd42cd84851db22d462338ca88deb1c0c37f8c170e0233340b18b51021a398406196708c8f0d5c1a885951dca2d34b3382890e021b0438186b50c8e1bd41ff859b113a3ba40b1888918362d540868cd08deb1c0436186c1090a3b642338cbb194a2d2c0b580f31dc2193e2fa8ca28b37387477286c10cea1ad433183fd07fe39d444e8ee91dba0824444859a8c8f0d442ca96670e021c0c730859f82a204aa2cdc1e717651656b3382890e023b1c32785950c8e166c37a859f10a2272464a8b4b02d603cc0a88ca31cd217d46524c958d861b046644c15825639a237ac59b2a5e191a2cdc70119a62d5c0b580f302a2166c66546478e02))) (q (ReplayFast.packedGroup 6 0xeac40580350b42329477e8eb505260d4470680d51e1e0b8c717806305620ad40548739004e06949e14e0d800a0aec3c382950f3d329665e8d8d07be001465d80350e02202c70b8e5f194a383270bc3df000a32ec6c6803507160e0c7658e0f89ce3a022d0c3df000a32ec01a8701101609f46d185a11c1e385c16c83831da1383e00287011016168415d8787056a018c70782d71c2f0e0c7644e0f8706386a2d0c2bb0b423bf201ac70110160eac15d831b068a0d241a380351dfa3ad42d0c2d905ae3c3c1b7c36f1c5d00d601a84ed1cf900d638086ff1c1e3bec72087ab0eae00d4143891b11961f5c2c985a10c3e3bda707c2bb0e021bfc16c82d71c1e018c15a87871c9a3c3401a87ab0eae0a1c48d88cb0fae164c2d0861f1e11383e38086ff1c1e38b401a87ab0eae0a1c48d88cb0fae164c2d0861f1c51368e15d8e631cb60b6416b8e6b06de38426c6ccbd000a1c046c6880b1b45383672c84e71cc9368e6d18e0d1cde3b0c1bd8ed49c1b38341c4837d1cbd383672e83831d6d368e1a28da31c1a39741c584e91d7938361c48e63057e396a6d1cec31dfa0afc75a4d8d997a00147308edd1d720b34771838906f63b9c2ca8ec4997b00143808703020604ac1d58edd196e3ae41658cbc99af13ac73f82c51d19334e33986750875332603482b0998b1b043398703284a208c1e684da996f0aec3808703196e398409592270f0e3b8c76e82e3197b38740ab8e84996f0aec65b8cbd1cd61e1c15a80631cc60b747084cbd85be398a65bc2bb0e021c0c09592270f0e32dc0ab8e9905be3a3265bccbd196e38aa65ec2e105ba3be2628c0390e0631442648da2997722142094cb785be0b8470f481785763b7c77a82c505ba0b7c40b8ebc996b1b0c3609256996732cc17182d71d6132ce71582d91c2d32c601f80ac98db1e1c5a64c61a23232c46368edd057e0b5c6304cb1a2320aec7548eab058a0b74752836f1c2d31b615d82bd05a20b4c75d836f1c3d318615d91191d720dbc70e4c1380c60ad240bc2b305621e1c0318e2a901b018c158475b890a136a1b7c0630f0e0ad2002c55506de0014275870110163a8c252c70119c6200c667400586de155400280d705120e9c1ac9669094a1d6c2758e588eb72d3c1bb8816894b597c066875b05f50dbe2aa800501ae0dbc14483a706b213bcb348937070f0334630436f8d821b0c1b78481078a12942aa84830e021bfc381880d1d2a09941d5838710163c0a406c31b000a15541b786c10d8612041e284a5101a23540f187010e0608a474a8e7704b60ff40fd812b1d5a38847328035010704cc02a8082901b0f7c48996631d5a08a41fe8e76894b1c0c252870310193026252880d983a130c64f44a589921314604436f8aaa129465187010e0620347328c6d2cde304c60e8b3510060eac7818edf0c9e0dba636c11518d920363808703025603341d5880d070e3c0a651cca3099212f46574ca38e06307425f8c0a894b15543808703094a0eac095880b1946329e6528e5f07163b52652c38106fe39ba651c7030e0204ac7658e6519430e0c78144a5800a035c1af8ca1194612947654ca38e020d9c1b683751d6e47bc76a4ca18e023b7c76283791ef647bc75c4c9590aa4eea636c7010dfe1c0c6668c13194a4dbc6694c618e021c0cb2f82fb02ae59c2623c6ff0e0604c41324c458e0611bc26b4937988a0e1e49b8375070d24de49b8ede988b39bc78183731dcd0dbe1b78ebc982b1bfc3818268981b04ac72c4b518d861b0433986750e06120421c84d8969b0ad400d874696971b0435a889d16992bfe4378f5894af0abc21c49cd835e329a49bc37706e23994b2f8ebc926b12f425f8c6092670bb4031878b05691d26380870302b204aa252c36b0e023c0c1b291ef1d790e9638184d680731c0c25984b1094a3162002c0050e9200e43808703074a04c409c812b101639ba1d2c70110160e923eac05704dd1bd64289422874b0c6c002874900720f7c37a802f04fe244c49987d507491d4644e88ac8aab1bfc45a40398e9200141c885550e021c0c01c835b06b21d440618183025e386c03483651c311d46380875123de24d472f83651cb924d61b496728ea33b541b48e6e83071c04381818280731d240028039069e394470787010e0647bc71c836f1c6203343a840398e9200141c886f50aaa0c6c1ef8363018e00e448989332cd238bc3ad8e6f0faa0dcc78187010e060e94085810f18b6205e2758ea28fab138c77e475b8e021c0c3a8c05f025d1d2600286f506360f7c40b87490eb60d3c49a87d4807309b4141827f050224dc01c87510eae27323eac0c707be0dc41bb8a5715fe3844736803d0eae1eac1d282810262246c465925f0fa92bfe38087030256597c0a78e18926b0d3c1ef874906361c04381837106ee295c49a812b02620e9249ac02f04fe246c46587010dfe39b43ab87ab074a1f5409889350b26187a52bca5709c6398a52bc7010e0604ac0a8965f1cfd24d638087030262050c60a475b800a1d6c40b47758eea1e5a3adc7010e060dac1b883771d6e397c03480c3025d1d26136831b126a484c141827f050200bc01c87490ea21d6c3ab89cd069e0dac7668e731dae1704320955e939b32547864817800a0e442aa835906e20ddc71c965f1c61104e37f88ac800b19c433986ff0cea) (q (ReplayFast.packedGroup 6 0xf7c76f8ead0b863912209c413030624d4407874906da0f7c71a8e7d1d0a170e2e196628e3f1c0437f871f128634842fd8d14928717f43028d128e3f1c0437f8b6516c617e45b044bb8e1a12e6929823486d3243c50593f4855f1a8c35892a883070014407893519021d243808703055e060c061965d05f50abe1578749000a0da44ea8e851cb20ddc75143698e920da4157c2af082713ac01a42af88260abc3a4803509de0014407893519020db438086c10d7e1bfc33a86b50cc6227441f883d0176096c07e84b90412029c01e86210a52171225cc0350e9213bc1b68005126a1b0435a82af113a20fc05d825b0ce6221406b83df0d8619d40c98045080203dc21b8481018e12e47568f011dda3b2c3ab871e89731c0c25c8c2f184612ec61044b98dfe08443c884b916d234bc2fe95248f23131c2608cf4855f1d2401a84ef000a203c49a8c810d6a198c20988970816101c02282af03160c1417d875f2cd21e1c3ce8791036a250c28c47918ce2198c12d91a90f2227742ba49438f82250a157c1fb055d2d4620587671697101440e8842928738cc76f8f0306d63b2a49ac7491047204462880c72a62191a408c811063e0cc475348119d520c94762480f8e923182323c64706620cfc77246479d520ce475940358e9200141b68d0d006a31443238ea9064a0cfc7628e231dc9191e3a4800506da343401a8c510c8e0c7c19c8ea71c463aca323c00506da0cc46864035928624d401a88110c8d0e9639f83148433023c104403587fa208c002836d1a1a1b0c36086730cea121410c83a5086e00d44078eca9047100c00288230fb22d2a411c6730d820ff4201882312860a4413a86c30e0612045a587c1194200843a38b5105561362650c0050e4d24d6002836d1a1a1d247428935063e0ce47408e231d390866002836d1a1a1d2436186c1090a08643398675086e00d465d8ede928700141b68d0d0e92385c14d80470096010432389359d0a0cdc71a480f8656391225cc701097236ba3c8c7010dfe58523a4c0050e021b0c3608791101e128c24189351286334c3a4880b194d1d2638087030e9204ac1d68ca31942489c943872b0536193a4a1c703128638ecab184bd1aed32863808703102b002c006812e901f1e4465088150f2232dc10c84e71c1e203c72c4e0f9c1e0cac71a4e0f800a1c043818e591d1a1d240958e15075a320417182cb1d324a1c73f4cb78e021c0c732812b02ba3a52650cecb1c1e086240ac791102a3b2cb348ca0902b20543c8c36d000a0f7c3608e2f1c7a59543e096690626574418a845f196a0f3400a800d0042031c3c88cb71d5a39947818e45067a0e2475e82b905621cac15d87eb2cc622149414e3f9ca20cf475a4cb78aaa38f47178e33000a59a43e083130d8257441e68315001a00843c880c709da32da3c8c76b0f220bd414d4e3d8aaa13b471780051d2a3a747198e2d068638d40638047062a15b439683ad053538ce00287031c7a30bc7198cb51e9138f600284c9097a130c6858cb519fd38ee38195631286313a71cc4bd185d38de1fe84809c671c0c61784c518411e463e082790ce219cc49e876b0f221d1a6c6c311062600346c6436f86de38dc19f8e4e901f1c04381880e9c5f13a42aa4e2d9d3a0cfc73e4e2b862a1212714c27b04f21212711c0c72a61388642a965a86d33a1472c83691d01387e74283311cf938760b294fc9c371cd418a4e1989ca388c4534e178ed61dbc5a54e0d9c1a385c75882bf1d81385e16682d91d49383675d8ef905863aaa6e8c7650535371602396109b1b1cb414d4cbb86720c7c65d4cd7818e0c42662c765197b011c14d4cbb9e02178c7654cb79c6a0cf473e4cb382ba04aa652c787056531b640983c298a3314471e83311c6d314619e83371d51311600a8314969f235c49348118dfe1c0c40882688c8f1bfc33a87030cc6191a4abc041053500e6178803886df0cf41b74817878a1362327ccb30c9e3aaa408c0a104cd193e70f82db1df1165639a87ec86df0d0c759436d89ba1552157c6ff0e06058c13240358e0600d20bfc17f1dba3aa415f8eb882ff05fc75282d11d7505fe16282bd1d5500e63c38063056d00d6ab18943007235ea002c17f006a0e4400282bb055e205c1ba836d06ce0dbc75d8ec31d6e0b7c2ca8ec086df0dd42d09660855f001401a8391055e05fc38184d9000a335c01a417f806a0e44002817f055f32dc15d837706d20abc327878b1d920ad416e80631c350abe15d8efd055e0b741b7417f800a00d40bf8cd719a50abe78782df1df905fe01a8005073232942068c51052a0a4c13a80351976001415d831b07be1c0c63684d70432311422f830b061a193c2508957127605fc1578b4d102233141df8837169e3bc20bfc2bb056a1ce43c3802702fe0ef477582df1ddd31b615d86730cea32d421b893507923bd416f82dd1dfe38844a78c6c994b19cc33a843b0872311410c4c51800a00d41c88c608f5f0ef43d78286806b00d42aa4b4f8e0237444018dc4926b1c0c01c893518a116863c582b2806b32f400282bb0ce619d46c680351cc2318476e96691dce2d3c77182e31c3a018c2d082b0969f00d4b348ee7000a318465e8e611b1a0aec33986750f0e0acc2d0c3832cda08a473a83fd086e2d3c01acd8d04ee32f465d800505760f7c38086c30d7e) (ReplayFast.packedGroup 6 0xa24964d47501554aa626093f8a54f042c1cb8148a5070a2417e52778e560ae292fc7d101c616aa92bc8511b39494e69e922d8d161c2c4dc8987253a50da906c44b2a4d47be5598ab7004d46762bc94770aed45ee08185eea2f311445a9516f8a7224d28b5c853295927ee01e84ef0876059417680630159165e4fd91c90dc21a1441586350b2e3ac28b1c76f108944662f585ef0a72188a883cb5300fa330284ec45b08a6322a82dc82b105a357a7f4cfe92519223e1d384ee8b2f165c4474fe98d2e4eca7eac06305713efea59884507a212027bdd22926253d0e39695749e4f17fc5c34f11906218e228cc6970a313c3e9898c569e1b064c73f4f099b7a51ec6ce4f07904e4ec2781c2af11453c06780844b08a634f2780cbd308822f7277fc4c91c113bf635882349df7471c10242a783860a9a77cc4e321393bde005800d02493bc634d860d23b93bbe08584b11c4a08da776d0b30e3245ba775c581021a08c4a1e85d49dab3b5484c4ee989ca4cec20e4ee3838621447718ed9a40248a476c40b3838e07b405988ef0d6248a49064ee7a2f6416c31991789dcb216429f91e49dc7116434989e911de219c1fd89dc93ff214425a84e525ee257435889fe9dbf536c76ec69b0c1a14e42b9857b0086544276cc4b51daf4fdc35893829dab1c648ab4ed3a40248a411a86b127ed3b46349845910d13a9675284411af13b3e8808325228935ee42988511af53b3614482fa9d9713ec315867c9d9303a407780269d8f1a640d393a490d71a144354ec58c7e1d7c2ca4ec387963af2760cfe90c663e4a75ec1cf03213aee330866f040d3ae633394a29d6f074c03849658cca259267ac0a31c8233d275ac57b0aea1d8c4624eb38d3e081a758c6250db62602755c82f104e0f0c394c8bd0e513aa645392dd2b2121ae9df886a9d4f0754a464a658816101440e83dc94c7298c53280269d4b1a3c36d850110624c72751c69b0c1a1c6a74ec7d118553a5612582490cd21af438d4e8d8cca1c6a742c6fb2452268c35493f69d03184438d86650cd217a436582449cff1b6caa34e7d83b6061c0134b4d84ee2d3273cc6d92a0139de42892e89ceb071c9ee4e738d264d32737c68b276d23de34188f68fdb1f043f64e6d8ec2460a735c03f22c5075e0eb919c9cd31a5ca0e48eb8d264d9a313c69327e10616313818489ef13dc47548e989ea23a229bc4f50a6d1ad63b686b49c3b0bb470e4e6783a2582a732c0612cad398e06396349cc30104afc4bef8d262fba72fc0cd06210a0e26894e284db09b41414e5d8d021b4c9e84e4983a23922407c695101d396e20195689cab1a5c9534e5390ee12a49fb4e518dca4b6a727c1d52c9127562f685eb0a8256da148c3c505220a3c4ea4e4984a24aba45dc6291175174e2fc852f0ba5158e03285630a892d2e5a5840a9c8f0884381887d0de21b3a722c221048938f612781d104163e0497844e1a4ee137c270909895470c542414a9b9c7a2a6c4158aa29c831ce4398879e9c7b20c44168b0a951b2bdc3e88a8c9c77280c4fd888e9c6b13e427e938c9c67128c2774e318d2a1b9c93a4e0f89fa1cfc27d87390c22383a717c4f909f61ce4398869b0c3215cc2ba80a50f3d385e27c87430e621a643229275035e211270ac1f70cf938466138ae89c1f201c2f34daf8cea082a682c8070bdd340e179829a99f7200c5914b6589f213f431586ef2bc649d24d9cf4316ca26cc87582d31eb533d627c84fb19a71a7c2bc4cbbab4a473265bcfbf1fa9329e26088a319471974119427d84fa0cfcb114ca188ea1b3a623d63906b52bc643e86ce95c72bc42fa85ff15c52bc657885f915c1309e27c84fb181b028c34f857496cb3d0c7b490ff058244b23f6c3490fd92d8e14483a706092d865b083e107ca44525b0d10707da45aa59bc29f074e0a7253fcafb15de140458649dd88b2572a4eac43305520aac93391d3090126c614484069287214479349358232163c2f4480f8dce19123c8c0df01c2309235ac6410a51170e38087030b86309c0878b368b8704540858b6289731c0437f87031852045469044138cea198c052825b04150e1e321922b26e1060e00287010dfe1c0c49a841313aa12e46178c29184e1b642fe870d136a48a40c188771c6659320c1c935006a1d244ea84ef1286001438184b908261c046138183101e320436186c11846120c1c3810f1cc238c409f82291c2207ec72a44b98e92275420981310306001449a821109721c7c2e186d90e1a26d49008e331dbe391409a82348b8727542098131000a24d438086ff0e06277469044b98e9200d44ea84ef1286104c002880f126a320438086c30d821bfc05382fb054212e46978d21021a21444e48d0716c2120467d83b91c4112e6002880f126a32043a4803513aa13bc4a180a70cea26c41088413097238cc2e144b98dfe1d2401a89d5000a203c49a8c8109de250c0538305115a0bec13b82a10cea26c433182090422104c38086c30d821ad49b78b610972120c24083b908020f34710889d14fe1f04a6d44b99a0a340c3c884b896c327542098131000a24d43808703196a340c4eece330256043473249d58826060c01a874909d604c438087031c6a3a1409a8c0c9287311c20945c38e02349469584b98bfa043434584b929e5104e0c18935101e1d242098e3306da))))) (q (q (q (ReplayFast.packedGroup 6 0x5092435c5ff0b491b6e1d584ee8a631b6c3428625039a214c37e879510d6524cb4b94c513d227ac29892ed2452472420e93f72a8e21d475554938d1e524abaac22f09b242caba9c0e10a02279aba8c82513615d3e5058371114d556eaad93f69d87088c761459f877a167c1df5499a932171aba6c0a10752082c18282fb03a6152aba5c09b0356080aba4c4ad039a4bdaba3d55723315d1630b87f28a0f141c31b4eeb9dd608d2ba1c82528695d063988026ae7f12c49a9573d8b0e182c2e5573b8c1a36229a7cab3156e4d3c8f757398fa233f2b9bc1af0fe61b9c34e880f251a1db42b58202ae6b0c2c242573380d20492b98d5b101f1014628d91c72b62575c028549f8be6527ab97c39d165d5c6e4da971b23415c5e3459716a5f71b7497d408d8a261a5c92a808d0ae95cb66e98795198d5cae22c9560ae5303cc0be4e8d8dd21824746884ca69f499c9a75727873a2dc2b92c6090e355c8e30c87f2ae431a7438d571f8a3a38c2a27d44f13715c76061817cae371a943855719908e1b2435d94b30a3a1d9c2e257178dae1c2aaa0c68b2a8150d632894348f5b19143d6928cae2b13744575713842212c41194bc9888a113422c8bc88747115c1d184e4ae23353c2288cb89d57060475557098a025c22b87c8e713415c1625a9704ae1b23940a4570b9af211046a757098d0a1b6c31a56a39332267c914898b2d46228ab83c65d23d55c1642889ff0ca247aa9d1c85927455c0e08584c91da55c068e38208adff075410452b192ee261c95856fd8a72183c75a56fb83aa5be605391ce8aaf1a3c36d85010c6a21842ab56d98a72183434d94fb0ae61db4b6c889ca9931a14a6456f787e22192b7ac793104a2192b69c85124523b4cb6988a6ade713944b3898cadc34934b708526ade312d41ce810b09ca3b4c4ae51eba3d6219ab77c7cb0b215bb62fb91bcadd70e740a44eef873a11140e68eeead6b0f144d8524b8d2a492a82dd6b520b6359ab74c65925995b9e272933913b95b9634d85390c1a15d292ac4fb24a95b8e2a68976adc31da41ad4d61905a358292ec60124b95b7e71894d311395b7634a95b12ce55b6e2648ed6a9f7183429c869b29f63bc2b6cc7690ebe15cab6bcf792d0248c2b6ac96109c9507e22c869310a212d4a0f56d382061fd48d94eeba4060522329c6fd0b0204342fb8eeb0462194c4c08906ada33c7c38c8f12ad9f184408e56cd90a6111443356cb8ebe1e72b64c5811d61205e242881709055b1e26493caad8b20ec9464efd896a21444f489f5240248a44b388a727ee13941bb8efcad870e7477756c190761f8c44e4ed7a40248a476b56bf8c1e46c2b5ec7330e8a2112b5dc047274952f639594bcad730fdc88b56b78e621d0c42256b5a0b620c470155d18e565742b59c7390e86216c76556b18e661cec3ce56af8e621ce43ce56adaaae1e721f9c2fb07e60c12b55c739056935864158d609a0b1ce427d873f09fa3412b54c7330e761e7ab53c7330e7609dc13a879d05f9518e3429462ad4b030cb4f56a38d5a169a6ccc4c31b315a8634f80acad3f017c092569d887610cc42b83daad3748a44535487809e521ab4cc453089634fab4bc85110ee13049ba56958e5a1cd43cf569380960a72b48c7670fd95a3ea7284c70839507e43389e9240248a4a0f93828ae315c43d2568d814a0c0a9ddc04b27755a2e144840aac4f589c203568981860492b43c72d0e5e220ab42c18b07b55a0e1538bd0ad03216442b9192acff4b240498304acfb1e9485c567ba49a38c2b3cc1c3282159de40c88450e56216ab3ac2b1056601b44b856738d2a492c9e0880eace30ad403684368ad715ac8e38526acdf3de433e566d81a60c62b35c53d117559a63e083168117022c15482faaccf09d413c8358acc30c14a6d96568b5f09ec1e792368b5316a435085aeacbb48a49fb565b907e3fa2b2bc30505f61e1c8cc564d89d242cab1ec46f06b558d6144952cac17582c3b486cf11021fa29d7c569275d58560c58480a5f71a1497d56118bba1b3ab05c7690f7e1fa2939c45b176d126e3b5829c850b00ec3ae850f24e62464136849b050957e63e087e8abcb1d7c3ce95d18e6a1fa2ae4c7c1063156de3e88d32aaeb199c3348436aad3206c441555f83864c0aa98c72d0e7a2112a93c10d0ba954469f495c8a9fb017c0544e3b90de38eaa3bd477217553ce4298851193d538e396873d108552b6342869317f1495e4299256a9471dbc1a88cbca937280c9894f77a2ea444c16d8f76a8ef40ec0f38f3aa8eb116c671543ba8760d6aa1ec2fd1faa0c12a1dc72d2c711ca69f4872890e321c44378dbc9c7738ec9e5541d8cc61b3a9fac81d22c54fc63b387690c954fa6397873d0fd1376e342868f1bb54f762c085f5100658f445353d18a7a15ea9e1c82d2459274618589d0a77f17d4af253bb8ed60a7a059c4c701654ede22581cd2605046608c949a9e0721442648f02a7670c2c24153a58ede0a723bec4c9097a36e2394c76710850f0e20e842107861df439452e392124b8a9c6c44b10a6261c951918f083a20941dc8408a6db15042f742a790a20a9a9b3c7010a7222ea435c7950db6140443549d18552009a29bc53713a14d3626d84eea5934b24182533b9ada01f45ba533388a22e6298ec4bf2aa54ba614983628b9f199c2e752db96c6) (q (ReplayFast.packedGroup 6 0xeec26a97951af614c47528dc68a635d7445786eb120a1a7438d861109aa5e546bd97550d1e0eec6e38dcf1af22b6456a8dc3098e073429785311d0a32e44cc8f0d291d5e56baa83bb120a1354457975d0dd61a7438d8ea70be218446e38cb91b863cdc3ca852f11ef064c47b56df8cde074c95e43bbaf2e5e6c45784d5120a5e54bae83bb130e373c9718d788777373c34785471af207348b583bb104a3684718924b10fa0134b6f575dadc65d72bcdc4d51b825e5c26a88b50fe61844bcd89e9131e5e746e756df8dde5b7abcecdc31006527abcdc8af09aa2414bca86991d4e5e5c347979b10a25e4c65c579b89aa373abccc53f0cf95e5e45784d50dde22d48f38dbeaf2b46a46a748c99192462abc9c79508a221a2bc5d5570f3d5e2633c8eb5009a15d29eec6d527b95e1643b8eb0aebb13546e456f789163682a41d4830e1114c62248530a90b199ca4256db891e3432995c85308924caa9e2d6f710d12416b6d84d5042222bc45a89050c2e1fcc37891e71b7e371c0cd86df1b9e132442886250d26070c37e93c4ad63066c31c52238fce03ccbae4e878022008c0d9490589aa2fb426a8dc109aa22bc45a86eb23ce24146df86931b8e5ac46e74905aeaa22d434a88af0dd6479c4828e87107e38c48d5876924453a1e26a87f30c22370c26a88af0d2a1bac297869303861bf46e78d4f10a2114c0cc9351260623bc41289a32b860fa47434905838613544825755916a22bc37591e709aa36faba8c44b26f64b8aba7c83f23555b6e26a8becad631b8c280819b0c6e5b6c4cc565ba30a03fa958c19313b53bf60c9965a9d1316647584d83a51a192c34b924c920b373c9918da08b3f1b4c0ce88312459138eb5891ba89c31da446244d589aa241427180a10b3e12546c184e1075233f2270c22f09b213826c1c4e3120a3a9c34e88b48b3f1a3c37e81cd10a611148ca8f331d124ac448444e3920a22bc6c18445089a116425882bb17ba2f4c6018851091212542718be7178a0f141d482891362425c83188970b3e428c47c875712220a026c1c8af116a241426a84b11dfa5ddc108868f1b0655840cc8d689dfb12c4108868f2eaa300c4288efd17ba07348ca94e52e92243cba784209dfb12245f38851078a3bf424a88672ea22f12baac2110d1e360cab0819303365e0c702567d80e60c0ab0bcec902e91ad602686b49db30aa40384d8383861a3c37e8851096a3b646b689e911de1aac3588d8310d1556e2f887f2a94b0d0485152b5872a2f1277cc9e92ab627ca76ac303256a0bea6c1cb6d27ee1534a6149059b063b542228c9b115e13544828d832cfa3b5422685470f4a0754baa8c8b23520f1466a96e319b61bacb27869d0e365cb4b0b820b0a0205cc77c4ed58422360c48284d50d1e22bc37e96e31daa53cc64d8ce319b6073425691950dd61a7438d91a1121e1844354865f0a5e333a76ad6e32cfa360c48284d50a8e22bc76a8cdb2c9e5cb4bc291a9078a3354b0b94a49dab3b5426a57858926322abaac8b50dd61a7438d820b02e6138c85056e38e0a22d2b3ecd83091232aab0bd24d2c2e148aa5ac64527824a322abc5ff0aad4dd6428936910d21a8ca5a536990a24dd29b1c6f101e61f9cb9e52f780960a5a6c1c4571b053b562a3967c920b3b545d884d50d1e1e5422b821109620e644824ed589aa3b541088d6d19c53b5622c8d8389aa151c3d293629adb11640e1868f0dfa214476c84b5234227a447793830d5221a45b696e31211350ea128aeda32e227226ac8af116a1bac8f39789115e5e1445a869d0dd6479c76a80a11d4e135443e82110dfe5d2c761820b0cde074c57684b52eaa11146bf4aed95de2bb46c19267004e1114ba486cf230a0e44bc744d5845e13541058d43037e35b49918d829dab22d445786eb2f0a479c97b8cc108ae1bac8f38cc10dd61a7438d91e70be21a749b494a902e60e6476a53699bce12d44288ddd26d235fa97bc8b5115e1bac8f3978523525e2cbc288af235222d437591e70d3a1c6c2f892f702e63b541cc9792a5ef5e1445791a9116a1bac8f3869d04221e946f384b52f2642e41058f33037e0b8497b5793892632129b4c68526d13b0e0d28ec2a6d3073497194e513fe261c21082c926d15e460ba817d0c1e04babc7c0cf02e95e3634f81ad00a1556e91492712ab55e2e226845719095e262498d52aa0b028ca8257878912369abc2c8b5115e1bac8f38bf1116a22bc37591e72f0e5e147718d52af0f22bc22c8693116a1bac8f384b1042255840c9819b2f063772bc2c4931aa95e0e41f924aaf032094925577f84220664ab052c383264b0abbec19f27615dee41a948aaef30a4c1ac577789262f4abbac48917cd5dce13d827908f95ca630a9728a61f20fc98757718dde596ab89c1c32e255d9e429976729255dbe4c3916aaecf27a42249766aedb0474933576b899208d2bb4c2892e995d9e976932aaecb1b9c34a81af2ce6471c10157639d8e009a995c1cd09864caabb0c7690ece49d24a3c1cd0986251c96853c59dae4e0c477899912124f140f5575f808a06d24cbc997121e08c2baec28907520d8abadd6752bf55d663ca8cb8aeaf1cd43f55717ae2e27ca97dca05130e21924cdd3cb13364beab8bd2712e2d5a5e91d85ccaa8f147c2e351a78386469c11854c58c2a144c2e34eab9072) (ReplayFast.packedGroup 6 0xadc036867ca023404485295b3203940468088377071241e2808d01306e24042c0dc0f7018a0912c0cc015001a02b2054c015001a02a2b11d62306860cb47db41a38302068ac0bc411300545de8bb8719218d5536221954ca5b31a4496c58138d3e495401380910ae95e461b884189c7b07441058e3d2ed3056c10e8244a85750ac73f5729931e4804108944e9d031844740568f83a6093c08d8244a7e7028c34f86ed0a2656d430a978d0aea069c92a80eb27e552c610394b10405590642a968ea6bb1db4a2f4cf5880246023adc017003a04a2270c189044d104e1d5825b014647340e7981303a65da467a8ec902ea07549ae820308265ca4bc8800d019603340dd84ef06b20d7c1fe829509c25904ae888930eb55da612d80a3040647340ea81cf08261a7cbb4974d051606eac0ac0cd02e9604e209825b01460eacb9487330e7600445b288c52c83028c3cf8cbaaa4b0844429894696cb09d413b82fa8827104c12d80a307565ca45b24c27936629e25b2c27504ee1cec399827b239a080c17d81af0f3e56944d981fd2a6629aa209c25b2e46028c76383ab0d3e59046138cf50be2104c101935d032622b427c80210dde13bc93a8b65112e083c113847506be035ca928b12ac83096c0518ec72c823b240e992f4a6e71a2c9b958118db2166c47e89b70e19603e24e8d3cac835904051825b075605f430c88acb01b1a2c9ef448d9ac6381c2468db48977084425d56418146096c1d5817d0c1e05d431486ef2f1a4734101935d09de19d40e981d5025e59040678af109b5602e12a9809899a13bac03c25723cd038e30180e3300b1b54bf6d60d02915f9ebf397ecb007247447c87d50e460f026a0c85110a63502ba0c20b040e017c01f9640a27309d4ba0829ca24344841968325065644e2c00c62f0c5206eabffceb9086d3bee34c81ad1df55ff62019692893755c4025849b053a0d7c39697fb819a0c62bfcc05f01565fae0068128afd35facbf4455d8d22196c0f2855ca64b1a6499240518d2e0142bfbc25f017545b62658291078a11f42198405080e0aac1549317108220e418787468523132c14851178f920c5a884d11722120fb48b6511787c20f9488b57dd931e48a4bee57f58d261164433578183265e02bf9c2a3071d5ba6914898f10065ba445047bd8f821ef424157f18bce17ac2a0812481cf02dc07357efa1f2444416490e4afdb418c83382df20dd5fae198833f067a3f9abf4d7e906720d0c7dc57e9a2020cdc7e157e7afce0b5416890b8afcf428416c9098a99725c4a6557e590aa1082bf1c7c906254d760e88251239947a630391e88dab1b54301870ca66b16042fb810f0bae4d7499a57e1831206ca9e3c25303a24f1cbeb54e78c0a539abefc4dd07755f762ec85d70cb25082740c11f1d02095c35c86bd0bd219e412257dbafb2228c5028a0912ee24343558238afb31ac4354812d047151e645392dd0bb5386640184b3073a38624cbc9b5245227044b392ed08b221440e384af0842229c1b884e48d4b17f4a3c89b50d4a265a11bc237046a196c32e86af0d62176c96e88a8afaf0744129824aa2771314151913a8e9700ac3a585a30aa61432bead05707f2410a687cd0f043a38f2be9c19b2ac15f4612d8ea6af9f070ca8e54f7a9ee1022be6c20b09de018c17682b4af9709440ea91cd013a27babd1c6d90e154b3e07e92ceace310cc39b88572ce151e64c7920128f14bce48592f3132a19342ec49978e1a1c3c35089969d03095c74055558d025552bcdc2232f4559b6340979aa917215ca454ddb8d16376a73fc6831cfd075e10e81d6a3b71f2cb364a85884a11bc54291db06314dee225937a852309d414855f58c5257d2aeac0232ba94aee34792baa86f1a4ca1b4c7f889631faae7c5fb2b9d4f5e2f993d6922b1a1448a554f8d0a553a8fbc68723ed4e8634393a0a8c35c0c4da4ca78a5a1964a3085ee8437086c914920110ee329abdbc1cd2f6d5f260669732932f19444cb46a58d4a1c324cbc10d132e175a651c19313ad22969009229114a229c3588ca2af8f26d438657c58eca5f0e025829ea777396c9dd889caf8321f424157bf89fa13e42e645af87a216babdec62f0c5a0f62bddc1151b115ee622389dea6db161c9b657b580f65ed2157c68d0386131c42a9501055e1a948d057b790aa4682bdac44703e15ece00d802109f604942f457b1873a2dda788c68b1e215ba62fa96e8af5b029cbd64ef98d163be2bd7c44d08b22f5ab8dc2af03861a2c4288ed72e355bae08596eaa2df183c8b757ad8d3e569410457ab85121012bd4d3e11e1953e631594f8a9ef53dc202569bad3626d2bd3c5cd0b92161c31057a5811e5bfabd1c3cf1d79473e04891ceaf43182cbcfc5870bd55e763f3889c9e231b4c78854698b92172c32094689f071a2c69e8f831b1d5e6e369863487430e8467e57978bfa3622985c70126155e5628f8644971b04545c6558d83265632baec4ed06095d563f0829a92db1e5c286896d139d51e608694790cb61762786c21b1e19579e2c38607294d539e03e814aa96f01ccb7f547f846a0e34497890aa57f1d1c8e992bea89f1604086947ea5e7242c9008995136a579a786c10b29cd06461e781909d4b17e4a279642877724141dd8d7bac9e22d2298c6d9296e166a26ad2f30c710eee26a8dc12eaa))) (q (ReplayFast.packedGroup 6 0x8442cb8d9d096a125c6cd91a91b1e125467e97030d0a495c07086e30b2e25744f488fb13320e8c1168c9b03260a2420588250c6a2194b8484ff0f265eb46bf49f78b2e1a7426e89918e36233637588ae8b2f35e425d8d950d3a097c4668b77132235fc4fb871b0dd23614300859693ef12ec6ca85f10b2e36143048d9d1af212ec6ca88ab1b3621bcc4a89f709464fdc504890d092235cc7248c4b2f7608d24fbcd89132235fc6bc84bb1b2a22ac6cd88cd16ee097c5598ab73056312c08684ef072227dc64d83a73111165e4c88d7f24ae36746bc84bb1b2a22ac6cd88cd16ee21bc372825f312a1bec2c980e1289e40e46c7882b0b2e1404b8493d513d625ecb5197392576128c4478c9aa89f35e425d8d951156620a4c8cd790976365412f89bd1b0a36744558d9b119a2ddc437869d312a1bec5598ab72eaa1c6c3f986b91b1e165c483899114064fdca0984a30fea60aca538c4b1b1217dca2757559af212ec6ca825f137a361492b8d9d1156366c4668b7710de17c430690979b1238ce2c09414919b23346bc841309763654b2788ab1b3638cc6c7980f2073097cbb24e339af223341d584bb1b2a593c6c28d9d1156366c437825f312a1bec2cb8a031c664fda466c4bb1b2a35e445598891b3512ee25d87051af2233445698930d16367436c95e919fa26d4900825b091e35cc7248c4b212e40e497a81bf312d425e12d80a1075a523c0ba819301ae14c281ccd7f19fa126469e91a91b1e1b64af489b9130e495c3458c9b0f4a1e5443290970a62527481c833d068636140d5906f2eaa435284bc825032618cc205921f2195233636c8d79312657a44da825b07564cbc442831b2452495c6bc8d9d09de128c9fb88a710ee21cc6b98e4918963b4c1c18377210a4264237909707c223341df532f8e0a22b21cfc39f265d627e04d8208b13b042cbb5589b89fe064ca1758998c065e5c8da8d84b12f1324a6644bb9af212ecc49cb770db2367434592570e1626d491497032626624abc2d1c90c7218dc4129784b12b084410b9893989639246b953e183264c3225dc1030db236749f0868b24ae1c244da92293126312c26484bab12736747249891a62635ca9f0c1030db23674c488d7f0d1217e46c4811f1896084426493e10469624612d8103082633f42478d731c92312cc0681bf25e9623e2488d9aaed307441278f812ed24bc2c46c4891ae55baebf6870ca407530490196eab1175ca447d5889893e33f2c43c6f12355621624b8d78b107603c6cd56d5892e366aa62c0df0299530625894c0a7e712cc9ee4189a53a5b52046d8830d961af430a95b5298a4fcc0c497e101d6023498b58838d961af430a8517310561fe36c86cb25223624c3f870ab10703c42e35881845a124406b848f1b36172c3f38cfcb0ff08846b989b524523674c3ec4bf100621dc454578591fa13fc10b8491045a366c06b94911b0a36742cc9784a9231bc43f39490ab3713fc12a92af1ae6085c2488d9b091e33f46ce8877130215fc2cc8d850de2566ac3dc59b045a312c10b8255255e35ca2efc5df10153bc6778880ab0f361e425e84bf183961e660584c9195d61de65584bf19c5482e3b7847d07fe482ac15c1d130555e2e3b2978aaffb1dbcbfe587587fa49bac39c67d0ace082ac38c27b04ee10ca3d0c6710cca19e4335955705f2159c3d0586f90a2229ac36c75f0fd161ae37685130b89536607094d913c12086bde918110421b3ac34c0a723995fce1cd97f2b0cf55b41ac8d0c88ab11540cd8081285525a64b4870ab0cb20c42299462b0c70f14265924708fa101cc30c93d09dd617e90787c107ea0c5ac2ed07d06fa431ac2dc193249561661089748b0af031407c58558032007c094585384f609e42434c39986a140461c585183aa10ec1058207309f018c658584d819e04a2c25cfa102663cbac24c32f21dd5d5e3959756b08f15940328544b08b073cb6f58439006348ab08c2412c2152de070930d028a064ca5b58418b0e2134bf8866b044a4c2ac1fc69d04ba3a9ac1ec11f2c7d60ee10f8244b073214497d92a8afab11bc3ec56b9afaa0fecb5c510387f2440ac1bc3e922114ade17a92b6b06b062c8c084cb07b50246048809d2767009c93393b299671bc43f391aa8f5f08f465941018202249c1848001000e1eba080d21312760402b29c7570682594aacfc2592b3d60ce0e882531c895056401810f282a2282c18c1d5086d5c963749724b05f00fc0dd5507804e1e4cb3f53758a5e541a333c6672e8148be0dd820893971ffc25788550d1611144339375139648babecc6fd0a5e0454bec93d6a7d74fac3a3582b84a61a74c1597d6b05b01bc15a582bae82091ac14c1d3012247320f6c1c7089607b2c13c80328b53a96344852f1d4960968e394b4acab1b9c8e396728adb03b407a8026870b0e1484c831f06720cdc2b64385870a419c19f8325067a15b685d90891c463e921c2c56d1f4a0cac1a190892176595480a83852c9915b6023982505360b9c1d6907b295e15b480a837b21116096396876b21760cb41a190892a063e92b6dc4892db50e161bf8385211224f483d53f1a7e2192c94685c10d2e517ac11d82320660fc481f582387de0fec85f58218ec614a2c0fc7870bc960763f98569101d56ce2308467211524e63d8830888d31d9449c42b788d2) (q (ReplayFast.packedGroup 6 0x66c36f8703104a2acc55b86eb1062116469e81e9235623c446791c913ea495c31b886909fe1e4c2a78d7f0d361c6c2b9823d0cd614e429d848309021b3c06983cd232e5bba1d0c58f0b2e363c2858d950b063e0c6bc8103104a5b7c10c8bdd0d0e066c36f8b7708b207a447888f52392239431b8e5d029613fc06b80e1074252446c245838a1636542cb8d8f0b063e0c6bc458396ee08645ee807d1afe01d4039850b1b2a165c6c7868703361b7c2c78103156a2ac42c184891ae64fec46f88e111c6263c8e4929d0c6e255427f87590cb60704b72951b1b124ee4116458384322f7403e8d7f00ea01e4039868703361b7c55a8ab111f623fc4c7929d133a255431b865b0382160a9fdc58f020620949fd458389fe1d64b728d890baa16042c19518a7f72ddc72e80df01c233f46c284971966366a72ecb772f6205224aac21917ba066c4ee450b84322f742cb8d8f0d0e066c2c7810316ee2ad45588a891cba27043ac88e70a1636143a980d701be33f410c8bdd0336397427f882529225b7a3a9c14713c201e403e807504260854a8c450b84322f745bb85971b1e2a244e088e7136e260c47e944f0336397434386df0b1e040c55a8ab101c25364986850b0292051c109821500ea0ce444488b912aa5ec42cf84a08b2f163c081882516ee165c6ca875321b3181430195268ea708645ee868d0c62209455a8ab1253e26dc4dc89c112fa4a7447385b31b0a03840a4814707360e5c03c807d00ea326c67e875303260664b458d3c8ea7260c47e86d929b250bc98687530a1e084c10a95168b67209410c8bdd25161bb49fd45978c52163c381882515662adc3738e31249601342cb8d7904b222ac3f98d9d1b3612444448d7304424abc9e685df0242362440190d90b72582a2cbc6290e062acc55b8489092e124c24a8d731b3634f467e8221235621f465987dd0d9e033c2c88123262d163e412821917ba163c2cb97651ae60884acf8d7908b25b542d8c221249638c427f86e70c521c0c5bb887d0d9e15fc2d891ab1b3a1f3c2d98d852f621b8c25996f30b5916c6314887d0d9e035c0708d850b6216fca345765adda5d562448d78addb22acc4756e9900622a292ec21917ba14b429c8d7f0d22497267bc901131623fc4be821917ba5b9c6c2928b1afe1a4403e85fb19ed5b9e37180e12dd9165e2c78d8f0b2e1bacb6fc82b1b35165e2c78d8f1f0635e4412882b1b36363cb6f821917ba1164343819b0dbe2ddc38c87171b3a495c37d84891ae621f4b73940f09465ec424a8e1923da139467e8d890f26257c65991c91b0a5b642cb8636adcf08645ee84590d0e066c36f8625037e19e44ee88ef11e2233c4d191c913ea18dc43484ff0a921e4c2b98d7eadbf08645ee8459033612246b982211c8a09240df97b109465b9a7c1c82b194f22ac6cd458f84322f745bb8d950dee1b6434689f70e1226d44db89b9245223f494e858f1b1e18940cd8e5d09fe513c6b996df099a3e0ca0786b90cd206fc33c92c503d601cc03e8d7f0aea20ac42e8d9b13461bc46ce8d850c3e4c343588ca6adbf2ddc6ca89f7289e35cc10c8bdd03361b64346870913724a746bc826b1c8a06fc4ee4f8393ee363ca278d73044208645ee819b1cba13fc36c868d0e1226e494e882515662adc266940f037e07ac039807d00f635fc64d95a50f321e6c4158f8323a6366c44e84810f7a0f34a6d544f84322f740cd86d90d1a1c244db86f7042e278406f978519f9163e6ca8b7713ee08645ee86d90d1a1c244dc929d12fa20942c78d73289e3bf46c2928b27f735fc03e93fb032607a40f588610ab93bf6a27821917ba1b643468709136e23f42458d3d042e164c248930d1dfa366aa27c6ef311d163e6ce8b77104a08645ee8d950d1a27dc36c8709136e26e494e944f1af21334a0796a30dda36143778d9b03b619e40df8669044226d491487032a3a34f42c78d8910de5ba2b51c1bf0cd208645ee9275251a13fc0c981eb285e01f4a93cd85251635fa2c7cab3156e549c35c858f262e4a32a93d2570c5217bc3fa94131142366c43694ab8dde1b3aa27cd9516ee27dc10c8bdd0db21a3438489c112ce137413584891ae6088412497b1094608645ee845909c9165e2808d7e8433086469e84930b2d4c1e6c492bb8b0214bcc1342198b2e62342cb82192f62165c9838c4b2576365412e97dea60f086495d8d950d3a165c5598ab71a1e5ec210ccec32576365434e821915662adca55825d289e312c0e898331f025da408d93070409513e12e944ea9574aec6ca82190b2e36745bb94ab189612d408582110be208d4485890f132a2394505814901c2361430986091afe362429795270d5a4fdaa55cb771d864aec6ca869d043217c46ce81d104a660cc08196a329563622b51d2bb1b2a094c0e8859716ee1a7410c84dd15662adc30481210246361401380e103565d2c10283b72bba3e82a55c8032fba237ca55814aa89f5f7c2cb53d583a2093c72252bb8b2e1c141b649f7b13218146bf42198b2e08641b6c4dd116908662cb84dd0d3a08645bb825d1321086695d8d850d3a27dc38a85971b3a094c62584b506da2acc55b8497091212546cd8d7319fa46a443e8ec30fce32cc6c788250d0a1b7cb81895d13320e8c31a8639193613fc0c985c901ea03b4b6f821923dd4aee4fb82531896) (ReplayFast.packedGroup 6 0x8841248b770dce495c24e8d3d06e636140908ea3212d04865bb8d8501c21fcc373821917ba2acc55b8d7f0c3a01f409093172caa5b7478943738fe6367410c8bdd16ee26f43048d7f1b1201f4bfc85df10063cf2084c13704322f745bb8ab51562365436c868d253e26dc8e496b11b1e04246c283730a06142c69e8199091635cc11084cd0a3635fc94595b5301e366c41a887d2302120228dd29f1382239c4dc929d12fa1a3403e81eb03d206fc32d81c1038a1574a0785590e9e040c28d87528a17140c09b821917ba365436c868d253e26dc8e496b11b1e04246c286ed1382239c4dc897d16ee1c1c945850b1afe064c114807d251a192c0a681470cca13fc28f839102063a942af8d890f261e542c385e9193616e42dd92db201a0ce467e4707826e08645ee8d950db21a3494f89b723925ac46c7883f1159142e2818373026e08645ee8d950db21a3494f89b723925ac46c781091b0a1bb44dc929d12fa23f45bb8ab515624a2cb518d7f00fa07ac0f4865b038207142ae85590f261d3c27f864b0362116c64d850b0206146c116820f042e09342668d728a37037406c88b912d61442285cb7704322f746bf807d0a06365494f89c111ce051c0a580df07224b6c67e45038212361409b821917ba365436c868d253e26dc8e496b11b1e35e42498d3d1af21bb424b8489092a366c6b98cfd0fce5d3a1b9c21917ba365494f89b524022ddca368c4a850f0e44277410984322f746ca929f136a48045bb946d026e08645ee8d950db21a3494f89b723925ac46c7850b021222b441f92528213042409b821917ba365436c868d253e26dc8e496b11b1e064c0cc8d3d13b622b2084cc4b0a16164c10c8bdd1b2a4a7c4e088e716ee2ad45588d7f0c4601f4adc851b00520dcc07e935d007a011418d8f7d1e963ca42818199032a041c08493ff050d0dce625821917ba365494f89c111ce2ddc6bf807d2c1256e42c9862301c204dc36c868d136e4724b588d8f1f5609ac77e8d73099a0dcc7fd451b96ee03842c9862304322f746ca929f1382239c6bf807d2b72582428d8103026e1b6434689b723925ac46c78ab3156e03e49e68fab04d63bf46b984cd281d146e5bb821917ba35fc03e8015001a02ac78f80c72441142e5bb80e10b26365409b821917ba142c625851b1afe188c03e90091f0a16ce01e80ab0b2f005407c451b826e08645ee86d90d1a4a7c4db91c92d62363c5bb86970a36366c377928d313649d228dc13704322f7436c868d253e26dc8e496b11b1e1a5c5bb80e10b26260c47e8ab3156e12446b982210a361abc8c3925f0b5613fc67e87cf0c9249d435d8497301e35e40d884cd2b7e38dc1858e7d01f24abc27683628a3703842488d7304421a5c5598ab7261a127c0c98497301e33f494686491af21aec27f851b099a120c24091bd06160f2c6c493cd23de048ca07450b96ee08645ee8d95253e26d411dd20128d904de10c8bdd16ee209411d8c4b0386084409b850b00fa35fc2cb8d950db24a7c4da89b7240223f44c18d27046236240818133236a0e841168d851b1e064c34b928d0c921bbc27f8d9b111216a22cbcb7704322f74285807d1afe01cc09b823b189620942cb8d85251626f46c78f8304c5165e108821917ba03842c78d8f03361a1c4f383a109fe23ecb7297291b11163e07086e3042208645ee81c31c62492c27f8193285e4c34483890119ee08c44c58d890206169c2bf91ae8a1704dc11d8c4b042208645ee81c3104a2ddc2858d8f0b1e361437180e10b2e38c492584ff032650bc986890712f623c44808cf7046207ac4c58d8902061a442d3925d1afe15fc8d6459796ee163c6c286e3026e08ec625821104322f740e18d9504ca4a7c38389b51382480447393832c12128c26f839109de35e22c7cb770476312c09b850b1b1e08645ee81c3104a4a2c6bf86910b1e07ac0c9924b0b6636544be95a28b1f2ddc11d8c4b042208645ee81c311de4804a22450b842208645ee81c30dbe066c34381eb11de23c494e920111fa47244dc8d2707424c3431b929f1b12035c6c284ff1b2a161c37486090b8d04de11d8c4b042208645ee81c3104a2ddc285858f1b1e066c34381eb11de23c490088fd046204dc1d0458f96ee209411d8c4b0a1617c4108821917ba070c86c8d950d2a1b9c925871b0326098c4558d9b0d261b940f588ef11e2480447e8231026e08b2285c21104322f740e1807d028204ec6bf8231120e23f41d08d8f21b24a2c6ca8d8527c2492a1d0c6df033608b211dcb7704322f742c785971b1e0e84285807300f201f403d80750282326cb6f8d7f0be21ef46ca86eb04751ef610c8bdd0d0e066c55a8ab10c06565c2c1c6df11fa47241168637042608543ac9518847720945598ab70d3622ac38d88311af208f411d8d3d091235cc43e91ab09021ef41e694db0aee15ec3b491a28a170e8410c8bdd0b2e363c343819b0dbe163c4128b770a1635e44158d9b0b0622ac6ca45839b3a17c430286032f2e35fc6c28587294e1bc43fa85831ae60884266887d090622743f394008b0708645ee8217310221dc25f88fb11fe48a494e93db1151142e2cb8d8f2dbe623426e83a104322f742cb8d8f0336163c5bb850b1b2a09ac30197971b0a048409185871c8e18bc7388e13007e47ba285c87d044217c410c8bdd0d0e)))) (q (q (ReplayFast.packedGroup 6 0x93610c8bdd017a064c0cd8d8f06e6066469e97831b2a190c6ce89b5245209347818c4a849b08645ee80bd0326066c6c78373033234f4bc18d950c8626d491492571b3a1bbc41f928d0cd2048412a92af31210716af48f7b136902f61b980bd1b2a147c6ce821917ba071462581c3042212d41198909253a27720e2c21917ba02f46ca81211d02095c6c484590383202c06dc803217902f6b7180bd1ae6367425f80bd1ae6367443b821917ba190cb2e89b4817b0dcc05e8d8f0dde18a40908ab3156e21f406d8c4b0e06095426682213016045c24186cf07560034a7740db84322f749f28d9c817b08645ee91e304322f7405e89b90c8502f6312821917ba1a3436c86f70242267431b84ff017a362406d92c503d601cc0e08d7f0a72183c2ba866913ba116c3218d79193626dc1d688fd30f6035cacd81771896040c9ef41c18db208645ee868d0c6e13fc1b9812115662adc73f85511b0a4a7c378860b0b0e26dc08e85c711fa035c07880eb045a166c0138217189618bc7238d7281b71c0436c821917ba1a3431b84ff06e604845598ab70386312c08f80db1afe39fc6c286f10c16161c2f585e9023a171c2e287890cd603c407587e110f64acc36740db824208645ee81c31896047c32e81bf0d1a183c8d8987f0fea09342518d9d2d36190a05ec6d904322f74346899d0c6e13fc31286f702421c1c6bf87531b3a02f46bc80db037e19740e18c4b04aa4abc6b9821710ee2694c3e40db9b3a1c1c4ce95550db208645ee868d0c6e1d6431286f7024204c455a8ab1258a07ac018882710ba57a422d8977136a14cc29a9229010a234c3fb89aa817b3674383821917ba277410c8bdd0c8626dc47e89b524521b64346899d0c6e02f4018803712d20e8435884df0cad02f610c8bdd038a07044db899d2aaa1b64346863709fe35fc3a9875906e6048455a8ab1017a36142c1850d0c2a035c4b585c911721f9c06d8cfc817b17d44db88fd136a263c10c8bdd0cb607040e2947d0baa02f42d8475384322f741b981210d5e15fc2c08d850de218542e380d7237e0e82383c6f51b3902f605b80bd074116c655a8ab110021fec783458f80aa07140f543739b3615746c7821917ba066c34383731b2a20ac9ec437384322f742ae8d8f0336366c090882b25f226848e488cf13d60dcc6bc82611b3615746c7821917ba4be44cc92291b3a495c24b931f1af2116c2c78c9a8abf4b74966455d8aba36144568d9b0242125c6bc82610fe65c8c6ce92570be218446bf886f260d157645686951b36048493e82613109142e1d5828784aa13ba09bc6e503324f0a090c50b13d604dc6cd821917ba27cc93886431b2a472409085f116ee4be46c787f3050e157a09bc21917ba142c4f992710c8636544f591c913d248a409085f1026e1a4c4558d7908b2146c6c787f304c636747298d730b6220fc2ae451b8dbe5ac2285c13704322f745bb86930a3636542858d8f0dbe066c90c96b1189626644d09229119e0dcc6bc82591b3a495c433845b1936329c2c7c49f279633f4251888e8a17146c6ca821917ba04842f8813716ee1fcc2858d9b092e157e6bc82591b3a495c625886f2cf1142e10c8bdd1156142c6bc455d9a7a603c2498d9b0a3f22ac6bc451b84322f7434981210be204dc5bb8ab3156e1b644fb86050c065e5c3218d7f1b0a161c29c95e7136e4724b588d8f0d2e1bb428995b530d647a42ba85c7032649ac04980c3245a4c5c69e450ba4ae5fd21b9c459286a2772090c1211af20a1e10c8bdd08b204dc6ce92572fea27d44b397b125ad048608481212dda35ca090c109026e08645ee8b770242312c10892191b1e142c6c2837301c2128c9c189071216042c47e88e502924c340a392a70736064c0cc81e700e601f467e8c9b101e34f46bf8b63050e15a4814450b82120484625851f0a162ddc10c8bdd026e48646c786e70d2a18a437f8ab3156e01cc03e807b1afe326cada86132516144c0c985770aea495caaf87610f3214f478091d3036206a49a7450b96ee08645ee81372432363c084850b1212242c4be929d11ca146a28fc2190d262f7228dc21917ba070c0f581930452203cada814709fe35fc081810d0ab24ff46c4450b96ee0864a368bdc86e72ddc10c8bdd026e048462592191b1e08440e181091b0a03841b98d7f0d2201f499086e70d2a064cb2a96dd2da10dce0908c4b050e2ddc6c2821917ba04dc90c8d8f0212163c5598ab706e6140c6c489e5235e46cc36486cb0b1a1fd445584811b3a366cae283cb103a1a4c73b8edf08b6326a281c0e12e52237ca6b43738242312c143837304322f745bb807b193601cc6c281372432363c084858f01c2084498688fb2e52362430689e52dca14e473480f90c823e5a1b9c21917ba2ddc03d8c9b00e636140908c4b026e48646c781090b1e03843738ab3156e064c0cc81e7101e014469e97831072366cc448289074e2d8cb30856911020c347f7985709050a1e5bb8d8501c21b8c10c8bdd026e48646c78211038604240818231120e242c47e898311ca4c340a3819303ce203c27f95df237a5cec7f74121821204dc10c8bdd16ee096411084cd255e09240df81031156366c37281211b1e066c34386392742267c03e88e51afe26f46c280e1050e0522090c1091b3a096495786691156366c43781db099a) (q (ReplayFast.packedGroup 6 0x5f922cec6010a070384901437386e6345c4c889bd19f203f445587ef0a062da468f80e11f5e56dc69a450399f22d9c28189bd11561e44724859c8a0726f4455869d042230940ea8e4f0416064c03985031a4618347518d310d6e1ae44379231294e213c3fa88a1140623f49868d1c8a0734742fb8502984b26f461249919a2e0dcc69989bd119a03f44c8860d16ce3a740708d1c9d3b202cc218fb093231a744c848cd919a4d6a67cd723137a1a7430c80a304165e24101459d9a121244698437386e6345a243c045252606d21b9c3731a1a2f142ce8d290dce5c8c7518b671a4611642438d328b3b0dcc6868bc508b2217469886eb1d46479c6998d2316ce121e4288e1886e7345c4558d310dca2f144de8d1d090e34cc42883730c1a3a0475187f316ce1ae4694938101c2529c97c87f528850dce69988ab1a62214467c923d06e6112c98f8d290fe617c42ce4cf9844230b62488d088b3b26f468e8d230b022144437941530862d9ca099723140654346944487978a30b461788ab137a084467c84870fde347cadb8b690c325c8c8688d2b03364f9c415903b0b3a489486d448799f222ac4de87ef1a3e56dc2434cf9915634d2616c8ab1856548c6984c259a62084494d8cf90fde5ce42434791826203f46168791184a1fbc74e8fae9e3f127467845d18ba2610c6994f1190de3c1e42a84c527ad3bf6ae789770d56349a775c21131164c32765c4b115693a9608685fb0a5e070ca2a92d89cfb14949f682029cef575cab34e71904a486272ec69100fa5142709c27704ea0bf26cec459156911ae23594ca9b2b14bc6914d8f833601f473f970f2c11121e09892ce841b08342434cf5903a33d26c4d07f05b2417a6c2cd8522ae44d415e910e9b0b361487e82c521d1361615f82d1225535fe0e397b89af31c0c26682210d9e53ac2414d739e66203483d4d1ba5be42a268ac73710b20f6c21b4d11807e5102681c0c322f933de93692c4994f0eb4b464c9b84b65232636c0e11dd5312e8aa83652265078600d802503c23b2a16ad13705aa449a5eec6510e112dde30a85ca956f0a8c25b8467224525ae151896a8a4b01342924ab584221a1cbe94ab3999205ea558c68d1ce927de34689f3838e5ed24d2c2b319920ac439c800b2b5d25ae25b913092cf0084012822729f125560ce8f109203132445c48ed9ec207ba46dc25924111ef6b0387bd052d22e61089560915322a42fc8d1a915334542fa8d10911f0e7440193348eb32f143ac8cfc8ee3090406597f102551d2e2dd93ae84e3218485041a3837606cc0c0c69924e9015e167907a809f404c85285df213d00b619690890f9e0cfc830802d009e425418d88e3198a2402027c31b0ede0a6c02388e2805b00b484681a30a8e0cfc83087cf06360aec19c908505e60b9c79690770062015c02782711cb60ffc1ef8954809f0cfc8308339210a0bd44809094805b0cfc830831b0ee200b4796899f111d00b6844833f20c2013c18d8771053e0f7c90f82bb0346151c3a590951cb60ffc8179087005a079c19c8181210a0b9c83b805711b51d2e19f90610636487c19c908505ea24020d1c33f20c20c6c3a58f2d111e22a415d82f505ce423c83b9089117242343b8804f053e25ac1ef804f0ee214a431886b507fe40bc843802d03ce06040d1981711d922e6447833f20c222a417a908f05ce41dc3a58f2d00ae422415d831b0062154c45c83df10c2425472d83ff12ab40bc84381e70302236e043981711a522e63e7833f20c2223c45482f5211e4224138896a91530cfc83087cf063622a48478cc511c522a619f9061111e1f3c47194a312aa42523a5c74b111f0ce4842474b867e418418d80410f9e0bcc47181650e951de600a80f68e97606407b432f830231b2138c31b2c0e396c3b7956729c20aec014804f0082223c45489a5256e0b9c1979091207643344b390d528ee420413880b909e61de402b808711a6247445c87d5030210348ec90ae865f0cbc817908d211e422483b85530e96079c02b897311b6021a447c2bb06363e3c4478faf1f523c4c95b82e70eaa3eb47ce8fa50aa61de402b81e72ba6021a471c8e31f3e0cb47d749e7a0c20cb483849e58c6643324d5c33f064a42424d2cf3b065e3cb24cfc0411a05262e02194d292f70cac19e906092d7218484a4967a1aa154c866495590c24222482d0db292a4352471c34306564242470c8e111c60cdc18f8f9e9203218484748e391c242141958fa091c30c6c07e48a991520cec19790849153424419090a2911f3e847d783231f3d220612e83ba90f30744ba598690416081c30e808f10d70694a68485d83364baa400c25724111fee1ce91ea8fef071c9bd426da9aa09b23dec04f2bb11d6625684432b011d4e1d680a102e91c1e29785fb0bb11a8640193d28caf1a2c2fc85d52c96263c4ca89b5140e1c2435193f68bab1a2c42886ad0d42554a2e9c01b004204a22d8c6850b0720ac42893948aa321e4a124535872e5312299d643100626d44c792292842174a28fc19b0c6d02f610c8bdd06e602f40c9819b0332363c69e86290dde20fcbc189db0c964a346ca8d7f09fe198c36c89c5136e260c26f851f1ae621f411091ab0d9e16fc3e7857f10d6361228fc24d2ea9137e05e819306e608645ee819b1b1e066469e9783049a048462582671209) (ReplayFast.packedGroup 6 0x2bbc2d385a5293e039446846f38d161c143818afd23c627745868afb277e26dc4dc91c9253a1bcc99b8aa505065acc55d81d128d6292a4eed1e315fa1c1437989dd10a24b3c9f98af2a59f27144db91c90e064cdc9678a9905065acc55581d1132e28ea967c85127e527763458703159e2b449df89b71372472494e9337152e0a0cb5981bf03a2277451b51e389fa18ac7239386a36f478c57245d98d1617645719482a03b463c8db81ec93bb066ca3589dd154d2b865728aa928d628e22eccafd15c656442ec852f15c129ce1e294f6942729cc5094af5822a4072578c6ff09fa18ac3758af0846b084411a488f962a391c4478af4a14700b485152b5a80e07aa959ce4715e94a7ebee97c6a05733ec8155293890245841ec4237822a200c26492f3046d49c608a976aa4db066caa6525f83860844a7a525d80fa5b4292ac2212b3d494e30f8f96a443008400d916182524c52887c69f09f213ec2b98575014e3902708d1610db22bf43459221221e282493887092c8617c470891d8a21f443c591522195fa45845918851148e488432151619626458424888ab163d48c626f8128a457035c1d05225955651ac5795221936a48a4c3e52038d2e468e37784f9002600948d18644a3df2ba43ca8a7aa3d32c244158b1ea3c720ac57551bfa37e289a8ecc5fd144d46fe7178b12a363093c0e892f4a347468c93a51ad89f2004c012880f1c62468e41f81b2a2c3122456d4a7394e628b28abc85110ee1a2c98e513590562b42898c2572e89448e42893d6a21f21dc4288803114140964078e5b1c61408e812902306fa40aa539c07d00f629ca884d5b32155440e2fc8a1a84fb09f4b1150fda212440c1f891088ca7070c32950d990fa4362874c4b327ed4366381822129f1420612f8013004a393cc3181ba9f071b9c70b41c590a207124f3c6991f0526ae4d589e6a053225c3f4500984225734a664f4b8d8a1b0433e47d38f561d5c3e9921522fd3cc6bf687089cff5834a7344a7894e36f272ec6ef24e936560e18e5c9a5f05ac07e4d25a39a1a7c9cc4c4b847a5a7a1b3cc4b06f20d9c89348ed8d0623b473f4135826a3c4a233cf2d08ce3cc267ec1bb00165faa5adc44b0b052ade0d792fe950321dc9fb922b2bd128be9ac9348932311243ca936887af0f5c14e496baa720c5439e83d88ef725ac6408255081a0a8c3bd89a520fa1314699477b99021334684844909463204151877b04aa26445e381c710a610844a492ed24e227a4a4983730c8634ba4c8cc81054621542519371140a4a8c210877b038e2f124b5c77b190228bc0e3844710a60a8c4b584a3099a1084548955d150125ae640827904ee09ecbb9896b15011dee3bd888503a2095497a87a526be320420682a31322112489b499183a22034105869d115925ae55b896a8ef7074412a8e4900ba34cc640840d25ea4d7c6968d092cb21a2c98c454b85f6152c1824759804e1ce4348c2b923f1137e1d684ee875f215410cc4c527b90176698821909be013c1d7825706e63a0442988ab1a1a12ac02e927d1a66610cc378d231a3a17465038995293d017612b822110fa0dcc74086eb0dfe198433486cf1c8a15fc0818d333086348c2979478809f137c10c8d31115601741d7887d0dd61bfc68686910d3a4e24c19871b076a128c2f88b67073a013c74185d12c22610c69246919a1a01741d78b6706e61a3c2228853044221f437586ff0d22464412486690cde1c6c3678bc51a6617746ca85228d230dcc251839d03e22f121d7c8ab1a121224686405d84b2343412983af16ce0aec6998853088a2f141ce8693038e12bc34884e523da47ac4ae874d25da48a47428e192fca61bc3bd805d0a6d07c60e381f08a4712bc0e392d91d0a23ba26fd08119f9086669888ab1856148c84084df0262098c10c8eef1a19137e26f852321021d645ad825d17711d665b38c2b1a1a148c26f825d256a3d2a26fd08109be30ac0e181e31a62420468686eb0eb234a48ca869520111a46272933925b107c603e8691088606240f845239a62148c61588ab0775148e698908113222d9c10c8c2b1156343486c81cd0dfa1bac34e871b115634341b985470d1e11144298d33075e08448ca9029283659048d0890f2b9e46a44f483b90d52197c69188692c321524304852321692646698908111560dcc6868c2b1a662d9c5e284df0386506c2218990a1b312b425a8cfea10342046994ecb88b23b2a869c57b0aee145c92a50af83321b7cc32508f857e45622a8c8370aa142066989081211e2f14455983f075d423e8478bc4a12f467cc4e508f91563434847938b26fd423e5b388ab1a1a1bac615839d091212cc34e82112e06042cc4e88df11f6243ca5b8a0b30de4fdc3fa984310da342468e8609308142066989081211e116442884b318563b5c76589e911de425c694508fa11e34c284bc69326a25e044335081a102423e4558d0ca1034dfc1419029892633c2027c04f04ae08f41da91770bbe4582027c103009e0ed474081611016434a804d37b12113fee4cb86429f3f0dc4bf24f8590ae0f4421b4f83835e19227bec3ed20d9106e20d91709ef720c442984412a9d3d2e22298589e530f1492384371d3b2164be64d35a8c25e8a612c68b039a309268fc1c32ea1309608593de932323bc96c479186ee229235bc1cd29ca))) (q (ReplayFast.packedGroup 6 0x24248c48b248e1f02d411b86d71056097c57e873f0e72201467d90dc8deb08445758aa925362bba36bc4f91c62004c01281b50dae28e48db8ae50336486481f826114351b5e27c8e3123d21a9458f801309f238c401281b52d5e291c0e1819b275641642a9905c8d4b13e47188b088c5717eca2b461b90a2160e938919f09e108de11b873f0e72201405a822f15fa008400d812f19f62bd211bc6a50b0608dc37980b5045e2bf439f80210e72006c4028b1316462bc410787190c562ba46b68a4704ba049c30d8a27021a40aa352c23715b518ae717910f04c5160eb71823791562c4c05a8afd0b06291c12d8237145233ec3524237a3b208da2c1c1c3022a603210cc8fb261902d67088acb016a2c4c530802100360864904862b2629086653082210042006c10c870f0dea2b6a10cc6f515fa298410c85830dae38bc4048cfb15b61334b5784df23de435a387c1292b3d1bd6530822115e25c5236bc1bf04422bc436b86db892e2c7a36bc25904422bc427c8a3715ba2a9c429844b1ca22b44407958d1c6118ae12b81288b0729841108af104321c0cb59867f0d361a542c1862b255e464451b8add154e2b4456f84a316b518ae12b8259143228dc56e8aa715a22b3403e89148b07298438196b30e2e160a30dc5fb144d160e53087032d661a5434d867f04422bc410c8afd2322128c24b86f914922c2c55c956f15d62c9431281c7100614bc142c977140a61ba10cca610e06074437982190d3a4e2cb59421994c21bcc72481d1016a1c0c57e84fd0c562b4c58b8851043248246808aaf2d66128c222867f0d321a7c278880316022b9c5038583132a2c54a4f92b2843302d458b8a610de639245698afd09fa18ac1278a1f111e02d453086f31c92125c56940b594c2384410c80b51c922b2a05ace11016a2b2a126c853038e268a05ac24d0d162bf4010801b050a095405a861b0e1e26e494e8129262a2b8437a8b228c3717f488140b5850a0954010801b22c20a1427685a5050a09542668221049a1c0c57e84f90042006c094940f0cd2283436b80b524ea191441289ed147254fca118a4a816b004c00d80ab0e0a1bb497e8ae30c360ee405a801b0e720ae400980ab1b0a152c50946d78da21aec97e8e3707fe1922368d275080619122ecc3fd07fe192a2e9d7e919010a1612684cd2b4e040c9978afd09fa18ac72386d919f61762126c6f3049a133412a95a7255e19a414287390e62137c3cf428589f213ec2b9815b0af1093612686f3099a08843a180250042006c14285d3153621f494945d38b4a1a5c5064285850a093441286f30d162bf427c92210ba6169434b928b0c9249d40c986d10dae1c244db89b91306261c94e86db203a2ae4555858101c256aa36dc68b03da285236bc5fd0bea28722e9cafd23b21bcc9108285049a004c0128643036a26e494e85d3171e51ac50a45d38c8626e494e89870db2488438285d30dae2ab458591d711d6189c53a879300e62d8c24f8a868daf20aca358ab88ba7488427e862b1c8e4894009802101f2038430f8f9703363fbc2258aac850b0934379868b0e0a2bf400984fd0c5600940108a110bfa0a1451e882b151229244db8e47130628ec07c81b52dce03843199252850b17f441285a52516292451d86d70b024efc07089b7111254d2126c6f30d162bf427c84fb13ba169434b8a0d049a1b641428a11244217f451a870f10a626e44e09541130e239c2248865145a1e4c2bc80730e72006c15c810f0a6a052c518839125050a162d286970db2283426682210042095426f9209141e28b451a86db0892214cada95410bea28ea126c697099a088427c873f00420934ad385d3141e1b6c14286448db7100436d9538941f13e439f802124ea0a16adf86db062909362d28697099a0884345870315fa13e412a9221050a27b432286d10e1626e44c3918f049927b60c98401080611f424096b3037e1a2c01086431c4e27b44dc8abb08b6261c94e885114da07ac432954500e64a82142c6970c62151c34584f900260084945864924ea03e435d86d11c6e1c2c4db89b91306261c8c78ab9142a2aacb7380e11fee3f1422d8284941b13e4009802503665adc32449dd8de627745078255139648845064a33833248b2507d209139628367138aac93971a2c4e549dd8de6133427c84fb0e72283450792af2b4e19a44ee8a110c2a15d42b9814f014a18fc2e449dd8d162bf42fe870f1372261c4ee4a0f89fa18ac5068e4714921cc451e8013004a06d426e868b04aa462c24e89b91466261c9108a35272e28b45a58289093e02ea506c68b15fa008400d8a3b277e26e44c389dd04aa4584afe49dd899a1a2c010801b2412569c51a9397246228b24e5c19b27b1086653082190de7384456542198e0a086445885a58dde436210cc21921b24e1a10cc705043222c2278c8030966229a10cc68b15fa13f43158e4709e22b3c5688adf277e21444db91c9266e2a5c1418219154d13c627e862b1c8e1bcc368868b1c222bf427885a510a227745068af3138a26d44db89b925da48a48e48987266e2a641418aab2d9a4844257882710ea272c45349dd90a24fcc57e45a589fa18ac72388850d1613c45078b0d15f616042fa93bf136a26dc4dc898f130647244c3929d266e2a941418abb10a61114b66946b10d2209c525869f14fe) (q (ReplayFast.packedGroup 6 0x6e4636426f889a09bc8f5868f1bcd0be66ac838d1879001e11e84e702ba1ebc000826304d21c6438a82f9000e22ba027c295080d001e26b84d9077a1a740438ef70e020e442518103110a21f402783b70e2646ac06680cb019e1f8c3f38353102e1b3c2f088c503761fd40018d59000e0e361088235120e242c48788fd11ca282ca5b986f16e50be611e84e709b2135c0ae826904c61a7400082f9110a21f444b804f076e1c4c06180cd01960e3c8fe848485f308f40ae87af0002139c13182690e320ef4251838d104a040c37182f91b7e1c741df8dc68e3b2664900823518bd0be624b82f8871b08f40ae8ef70f5e0004273826304d21c641de84d90e2a1a741da83b70e26030c06794991b82125c1c64713810e3bdcb4f97332dfe0c0414481ba877b0ef493f464d8cfa1b3c035961c8bc3179c3b8827e8bbb1cac39688068b3b18146e9447b8036008409243bf8d064bba1c7c4e702ba0ed411e83612f920e3a1dec69f014e47721c7c4e702ba0edc1da800106c21d74180438d9be60be663c8b931bca08442ce427f8e0219ac2f086ce84df4df4c3741b99b7e18045c241019ab2354c3008b70810f005c00e812480a719dc21c402fb06e43f200fc80708e611ea003c62918722ce461a86011e09000eb5c83ef07da0fc4822400189ce05741db82f505f20ed43d7823d04c609a434e8001041219bc033961d024a030c06680cf06c21d7c54d801e80032a9c273815d047a0edc17a83b51dee1ebc00080c3019a032c06783610ebe2a6c00f86c5102e6002000c4e702ba08f413181f5154e09a434e92870f5e2ab40d780010cda4b0426c4001847a0574092806b154e139c13182690d3a078c1db82f9076a3bdc3d787010cfa555c00086b90e261ba48ef85e71d6a11cc5004001909e0f7c092806b00a6006c00c845f076e0bd417c82bb076a0c6c94387931dee0e4425181030bba22bc0dc84d9110a5a04b0c91ab0aa21034554879d0e8e20943e185e70a8e3ad43d4820f0fea164c1c7838d020209bc00183bd000e249c1848001010e234c46a891d12261f5413f90e2800f248446b87d5010e00bc87140038006001c0438b4f061109be49f88bd11b224a4b0780868203193438e8f4f1eba04041378721123e48fc1df471d9532247c1378f3f0eae0402326cf6f1ea63d143ab87d704de24844ec438f8e3a1c8c1c7838d0c9a3dbc7a287d7242a0a02326c101077e3d3c4a088cb0fad0e3e1c6892b0e3a0c244d7838f125a261c3bf864d10c924ae391871d124e24ac909893b119645fc1df8adc935f0004003808711a62354c018913135e45fc56ec7d722090e36a3f838d125a24bc4c38a07114e31c43428864955b0494035801b0032005c1db82f9076a3bdc38081bb300247943739557155a22bc8d5968109b12ab68cc87c52dc92aa600d80190d9216343a387611139177638085dd0c12183454b80f914012a9e2739284803f09a43808aa70fbe1824374888f0bce5fc429f801f257e135a553c2690e021c54367924110fa135a54dc7bb23712a6691f89af077e1c843eb47c38e025fc43c087c3100d2a5e23b8ca0950f062c0da4a7f9d823f8a53ac10b1719020e4159708805700ac04141ed8d2607b23aec0cd18951d4e12d87528a3f1a1c28f43eb8d2a595201dc75d00750cbe1f5832e94db053cb52451b8d0e146a447c4fd111d202643f88089497341405a4a499c1e02d251ec3571b89034e06996ee947738d405a4a39a44e1cd492c43c38cb60f0a518c6f11a8528b60e3938c943f0e9c96d4a1db0e248da50dcea72e99284e37596d894231a4cb9544d58d0a1352507c00b2cfd28364288e8493db1a3cbc949dd839a5902447d7b30169202642b977a8a231b9cb6e403b80761442383d2dd0e0d1c3e30198048deb00f4a5746f383362f5a16ac87f29150b2619a833b1f350b1e3769794858b0b1416390e705be0b747ad42c7858a3d5489382e1226d0b1616282d5058e0b247ba42d5858a3d941679158858b0b1416682cb1ed10af616a82bd2fde0b1416690fe85ab1bcc16a82d105b244b2379d0e521c20b7c87542bd857a0b0c84742478e061b3c33782468db709e40068021019a56ba36bc299052e1cb400683168d4b04fc84f462b8b96188428b85cc8abb0774b4e436586ca420c1b5907686cb0dc41b290928ab7133408f95a6846f06ec01381d313f1037636f80dd033e08b205ac237016a1b6c56d41e183aa1a6464d40b5846e02d445641278e7e1d0c01087390e62132c9239261078a385c23e8843169a0f144d8831482430a248fa40b5816a084411b86f30e861cc409388430d2a1b9c7c1812104c25c8c58f8a4716462ba494d855b0aba29ec26584de82431d0c11b8731024e211427c8843101e064c3798f830d2a02d41088afd09f607843f984eb144e2c7c591862b253615cc2ba81211c820bc492341e1816a1c1457e81e10c26289c315ca4715d21a3c31541e18be202d457e861d237e3bac57b4127846e2c7c37a8afd016a1b5c352882b003608bc0108e2f024e1a6c37f87430e72216c0f0825f203e043451346f5816a1bcc36b86a51c5e13e471890811056289c90c8a468daf13e471880b5042208dc37986d721021bd45858aad25362c3237ac4f91c621bcc57e80b5046e1b5c84086f90c4a1a1437a852f0e1e2ae442981cd12ee) (ReplayFast.packedGroup 6 0x21444558ce110de222c34d86b50e36124498f8cab0896498405e488b8162441c79a8915111524863f988ab09d2338c670885110de1ad405891071e663cd4225888b899261dc05e87aba412306235ac5f1137a18346638e33199d0fc61d583a716a50e0634e948103a2592438d84e92fae0dfc1c0985486ff60ac34e801b002602d4a40837f0e350f561f283f107aa608c007964687e30f94c1a8cf50e5e5a4c4a5430787ca0fc44a5830707ed0fc65a783e58d6a0f841f283ed07e24194bfe90b08d6b42a468d83e707d240ccbfe90be803f13a400f43e5a1520fbc81843d5b0464e941fb4381807e017c1bfc60d01590de639b8b5e803f0e9c00f8c8a834751844e240cb88fa560c241401f87aa0e9c00f95a12412032c1a2847d2c8e068a065c3d5003e4824bb983a7134a088468095a107562bdc4a583f72c8e517497e848106920d1c57586c906f21f142e680cb124210fc1f290a881972d240708c92803f0e9c1ea801f0d6a1eac57b83ab01960d1c1bc837f0702038459a4381899203845ab437f95ee30442648cca86f33e941f68f9a8197007c1d383d50d6a1eac57b838120c2032c1bc905e81970f5400f86b50f560e9c57b838120c2032c1bf900e81970f5400f86b50f560e9c0d183ab2e66032c445848287030fb4844838106f242f483d966506fe40521fbcafb20ce0fdc8194afb87da0fbc81647ab874e068c40e83ab068a5ff446b876f2b7e482c77b88ab10fa212424195d700a21b2c33286230bd247ec85b83ef206d068ec11894b03160d1491d804b2b7e068a35ac3d5074e1ad44a5835106a60d1491d87ab2b7e5134241494b92960fe41f89066929742fc1f6907490971bc4bce46b5874e007c40e86b522c6212c57b46b5803e0f5435a8479041e0e9c45588970f562bdc1b0857901ae1b64a87822d07de0fdc83347ab8d961af41a896968d6b0f5435a83452f82482a35ac3d51116120c1a3834915ee164c00f83ab074e0c6c60483cf093a1ad445588990f560fb47458fa521764c2cb2987571016246c85e88cb24f11eae2c9831b1cf63e6c838930b0452202c81690730f8a1eac571906b0a8e1432445caf7074e2244425c49d0d6b306c2648ce48af3305c2648cde803f0f541d392fd08fa2c041a48345068e252ca99801f181259c41f184810d9222442e6876d0d6a144c42543e38d96088c3e285cc803f0f541d383ab08fa0d141858afb09021b2ca99894b03fa0d1c5808c092ce210cc9889733003e17bc1f188ab108e52f442286950fe6304c30e87610af1007e3c5801e87c72d8488c861f07c62d4c4458cdf1006333257dd533129607f45808c0908664c44b998afa87c741b485b83e321592bee44886c9296622b442394bd0ec2177434a87f3182617bc2bc861c87ab0e9c6458afb07aa2c2c5a7cb4f3046487400788d6969f012cb428b258e5e0a72585d879160342cc1f090aa87ab0e9c6458afb068a568457a83d515fb32ac231d1092b66118c8434afb874e2bdc5788af530f12bde85983ed20d12bd6ad081dd0496157468a922695e71a5c9d14af195e212fc25b8c9e95e332442628cae95df441c5d84aeb975613145da4ae986c60d643b387c120512b9e12d809504052b960e991ce95c71f9c37897a685a70b4c16b82dd21fd0b4e8ac82d322212b862488caa95bf1d6c67e46e18dc238ea56ec6c709c246140658174955b066c8e192c49553002c1d6828f0a952a9e1d6854a873f037c1cf4a998b0e4de2500d60104051a264dc8987136e4724344966d0aa621924ecc6330d5e08b24d7c8df11ca48044dd8bdd046125be1309744864f09a48809145064e3f9a49dc39d09563ba2496d29d145a064c0f6450d8eaa14344b787d6925707447228e470b1604a402f9480925306dc5438406924f0c54a768313044a1b3a490d05f20d2105c832491fa30a249248ec6ef2d89244e71892072495235e1ff93a48a1b1d5401b850c827b0334094413b827600cc80c8139213d04ee09d813d02863c9209dcf2f0276404a2cac72b0b2923566f185011c01234e37885ca918b1bac7514191a4ce3de40c848bd86d60ddc84597fb202d20b684e8bd28fab000cb42802e8f871a54ae047afab9e349a3d6c00b287d1dfe155843a8ee30034a044763a2c659ea21ec97108791d7e345882d2e2e45aa3aec2072d42080a391c7630ec249d2390c4532b951c4e73f87128e3b096ca8247138db2271a326c6950f59136691d9274877f18242c3943127390ef67a48e391a150d76316862906b90e3e205889716a10e36316862910850d7644b884286770bf415e8c8082af08f40ab8262866b0ba460943238c5218bc3378661245d0c860b9816706b90216b0f82b480ab015409c8084863b1984a0e42f985f20d0c1968fcc85f33f9c195914484d309a4199833b064243da134c2691f860c747ec426986460cd47db400782ba139c003831b0769001e134800684df4934bfe927484d318a411e84e709b2135c0ae87af0002098c1348719077a1c5434e83b5076e09bc2c388af10fa1f9c98591ab0b8a587435a97a484df08f427384d902ba098c1db80010f5e09a438c83bd1dee59cc0fd91bb035e0ed40ea8ee50c52135c38a869d08f61c041c884a3020622bc43e8809232646ac412883b0e8e16342f0864d0d9e1fd4427820f05f209bc6e08b8518be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37cc3f986111bfa1604b918de50a5e382c9049255017a040c40184c528f120a60cc845303864d4447788cf2abe263c4d189f510524b3474d849911a221a261cc2610fe618442f8896f11565c8c7058de51be637f442888772575303e39996bd12252f8e34a95112ec2244a102c69d04a60744102427f8dd24c2a136c06b0cd61b3c13f984c807709b401d4bddaada0d646404bcb9366270c64049698d1a25a25c6c0b50e0253e25b0c2a308312d7e31495b12cb52bf66448c850bfe321a57dc81910b52bc612d948e95d73324406817494fb002c00a80fe94f73e4c78c81e71fbd29c643e8484939b13ec27e85e70169270e4e189cd063e0ce487b49cda2020cb487749c386620cfc767495992b23f7c19c8ff292b30d0c19b915a92a30f2c928493989161264683493190fa5f8a18bc0c7062d246ea9b829a92333f841988fbc922f1a4cbbf48a99152348468c85ff1a2524463b8801d001a1bbcae083290d2e534a46cd29527e11f4e10881c319ee0e823bec7d30efa12fc63b48cb8df25b22461d147066e0c7c7ed42f985f20c7c19c83371fb1223600e800f01fd221e31494aa804733bc6798ce926de307a008c011004606ea427c1ff300238523ebc017001606ea3e9c77d18a91ede0d0819917c51ec6c38983d0f5702d408b47a18d321d423aed69d0876062c75c46f5a6de30f2199c02d21210b2637a82c920e20ccc7d746f5a0c652947d04327807a1bd4c0d426984d20c9a3abc3111cbe034412247518dde4cf473b8e5c86531bbc3254327864e0ca41a0984886533ee41948fcc8d6b066c5e544a192e2555c15e442b803a003c07b4411801a57da1f8d3a7062d0e063b794e086f719bc336843686ab010414b4309a1aa43342a790d085031caca0141f78ee25f84abb4133803e13ba043c7871826021a06cc0d91b1241ea06cc0d921720afc83740d985860b3483340c188b62ad205fc07b088e35ca05cc207039e299200fc3a7003e016e67181f70057131405e401f80560fc4274801f07be0eac1d3831b09ba016c22f80b906920d141a390c520d23e9cb29891712b2036425040b988be42cc0f183df211611f41e280bf1f4e030479a880d20fa02e4a7e8308817300fc05c40c18266050480b90c11992177cc2e40bf9d263a3c0f1831b01ae0d441aa9069218a1d5c1408911122e4914208895912723cd425082150182079c44688872a3e08b202dc4e92166007c01581e307e200141ef83ab074e0c6c1c090c500b63e9c1a8834720d2422c3ab87b10502246c46584111e6a01f40f39035008a02fc80b80c301f2164c06c87d6817f1d5c1408911248a422c081838306f602fc52590c720fa24e413b85a10f16118c08595af056a2a1c215842d2cd6303a208c03d1c3a53f483e830986f6405a02dc4e90702007c01581e307e20eac1d384dd00b5036644281e30611016e5708229206a038406c80d7218a0c6c02d834520d21d5cb29891b11961f5c3d483192ff602a480b81331e69016e86283df06360d8484583fd08c6128402d8938870313a41f883a706aa3e9c0708cab169e1f9c66343098d6a22b205cc4111f4d00ae274801f07be0e9c18d84dd00560d4c1aa8349070242cc8348fa72cc6244448b924512a2256422e840d01720c24208c22920690c2618484632c4a100491c8af68613064c1ef8caf175a12844cd89cc8173422c05c845f08fa08a418490350f6e1004863926b15ed0e0601584e9003e0e9c57584110702105690d84148703075400f938509d20d4c1d583a730f256849198ceb07021d44456838f0aa21f743f181ab143900ae1d3802b03ee2baa3a8ca7d097e29c220ac1d51e5110465da84bf09922eb49048b9883ef338cc3b84c90f5500ae01584e9003e00141d583a71d2202f45a98bb119c64e1466a86df03ee330420885f1082a486c34e8cab22ae336a20ad85129523cdc42c8c130f4a10cc2008af6882343043008605198e336c374972083ef075453d98710d3e5f2c9d197cd1832491c21d810b1956213c4e4408783aa47343d2402b89d20e9c2068aeb218a1d440158087176a2e6464a8bac810f00ac27483a7081a2bac85983ab010e431c2d0837920fa104485583dd2c4a005c007818d0eb9021e859801f081a00141d583a706361054461907d0fa607dc3d08a65010e0e2480b47a1868a2bea0fbce9107be0ff4200962503ee07fc83490c90e5e207c33e8757050222243d0891b2186232c49847d384063cd41fe840120d2432444487d29187203415982030e6e589220ac40d2156104483e89c315f900ae27483a7081a2bac859801f07be0c6c20a8bb1118611f48558345068e10448348fa720fa1d5c140880d1992246479a901711b200aa461c01f09d20eac1d384dd07723a442068005118641f4b3a8cc9194a1a7c80b90c30f4e38840858b569187117c1ef831b06fa0e248459017068a0c2c834969f0eae0a0410189170802256446190c8882b13a41d3840d15d642cc86385a120fa105467194f118311d461d3840d15d60eac5d884e92b4242cc2068e491cce074435e86cd04960e04664907d082242ac1ee881d0ea12bae5758c091c922bc25adcae119c12d3e2488ce0961706bc1014b0192e2304a57dc37d21152bde85990c310c24322490c221090524562ee91831117202c2ee94fa8d6b338c4908cd509d2) (q (ReplayFast.packedGroup 6 0x32ccac740f181e236cc9f28c5281e3190c4da920109965dcc43e86f1064231c458693e324be040c0858df9171e161c30585e92f3e0474335853f06f24c2c8cb926701e2172a190d3e518dd092642893c4826f092409b42d181d64c6a124c24901790b26054934284df17bc33c940e84932fe41248e0484d316ec1b142498c8626e4262892c8483095426f415b84aa156a09bc24902b609046c881371a7109260ad8bcf17f61d7c5ed415b82b62fe405e8e051ff6371a120c64313724a745588d5e82b736c4120815b1c0a21f46f786f121b22fe412480bd0c8626e494e8255171e1c145fb885513ee190c4dc898719aa389c22588eb104a1e4c20f4249899a08842419853255e092412386db279a15fc2c380bd0206190c4dc929d130e26d44c78df70c4e23acb2580730f26377428b95a482b7056c5fe8d932a1231c20adc15b04d24f946244269855e31ba120c70517ee2fe405e864313724a7473a8d5e82b72f6ca978ba081672704473839e80c7112c059405384c25c8c34a86e712de056c029805b864209ba029c2612e46056c3d287f30c2225bc455805302e605b41d587ef00c6059c1208ce1198e338c6678cc100b621bc891416782ce0cfc1a18fc084831e94120833f20ce0b8c79542419eee0b8c16c8f4e83ef1f44b964167a0160cf488e40638f4a32049af8f3921720b5c837405384c25c8c373815b12de22ac34a8053238e56c40ba806302ce05561b1815506b1059e3d287ef147209a4640935f05a63da47ba82d11e99018e373869500a6471c13095b12e46056c3d2896f115626cc5ee806306c60556bb095f880c71fbc2e9405384c25c8c0ad87a50d4225bc455805300321ccc13b82790e8202bc3f4835b0ad5014e130972312de59cc164815b0f4a1a8445587f300a605540b39629015e018c03291e515f657441b197e90675055602982612e4625bcb3982c90dce056c41488ab0d2a18a437f81f7108210bc277967502aa1fbc9208ae9018a1384120856282ab1bfc31482612e461a540ad896f00a659d43d281550ad70cec5e5939f2fd10556130896f05921fcc0ad80530d2a18a437f8ae902aa59d42b1c2610fe618444059010885f0984b91896f0dce1fcc30886a102b60b24029842f2ce6064c41287a511561a5431486ff09de59d425184cd13660adc1ad87cf0ac6331c3708ce08ac72ed464f8c1d29e64eda217c7a511561b9c34a86290dfe1fbc277967517960ade0698a9683ef1e9434a86290dfe52f4b3b82b70ac5014e130972312de59cc16486a10dce29243f98611115618a437f880f0ad6014ca9881f680a70984524880f0ad61d8cb91896f2ce60b240ad87a50fe6184445586950c521bfc0d4840109de132c217883915d205540748ec91ef2014c03848398fde0cec5e5880599ae5fa23b1c2612e4625bcb3982c902b61e9435088ab0fe61a5431486ff02ce02bc00a80632382215c422840108660af45748bdd09960c422b5c2610fe61844395872d100a0b24420972312de59cc0ad86a10ee206cc00b9573056a4042164c6e704c229243f9861112de22ac34a97230c521bfc9259275122601343968733059215ac3b198632d0e203c56e86cf0b224614bc7480f899e045a3b1c695059209843f9861112de5c8c489872b0e5e056c3d288ab0c521bfc42d82b7136602f46638ce319c2333c7888cc08ad70b2434a86e712de0984b9189130e5649d4925804d02b61e9435088290366005c15a85639366322a164c2610fe61844373896f2e46244c395872d0d2a1ccc3979275249601340ad86a1149222ac37f9629015e158c8f28015002e216c2c889ef2b8218a4c3196872c25056e373826114921fcc308896f0d2a5c8c1d696a705920c84407856b2496244c026872b0e5a1c8c402830502ce056c41c98632ec2311c4f787f30be222ac3f7831304d21d8c1de9177117a426a41cc3ad287915ae19088410ad6595a407c2612e461a54373896f05920c841d687f30c2222ac31486ff101e38c441c965709de059c0ad8ae90fde5fa469883730ec6264c7329255017a21c46998d1d1e0e348a4c9cc0f2e8e0bf23b1c6950c521bfc4059011085f10bc218846a8643493436842c984c25c8c37383ad0d421fcc308896f11561a5431486ff187231b4b3982c9132507dea5981f685930984b91896f0d2a1b9c41483ad115630e4636967317c61a843f986110c521bfc0b387630ee25f8416489a30642034c6e5831885931b9c4558be3059233c2607c46b12e2216a3b1c2610fe65c8c4b786950dce0eb44558c3918da59cc35086110c521bfc3b14993860a1d8e92689930ec51a8613097230d2a25bc81c87f3149222ac6078e3d105218442f88d691aba359c61e8d530a5e21bc3504c6dabae516257ad20915e920a624e882898731b9c34a94bf0e46244a350c4c9022a1a8258ec0d30d9d268e1d68261115625bc4d186e72e462f8c3f986110c521bfc1ad80d3152e13ba4d1c7f30c221b9c34a97230c521bfc92695d70ec6203c4c9ce310e7a206c0fb426fabae09bc9d28d829053098437397230d2a22ac4b787f30be2184461c8dbb07be2f8c7058de51be637f458c8b1d0df62144347852f134631e44148c011006264a625c1ad046d264e2c0852f0d1e214437d949f28b6264c354898712ee27b40df8c9b19c1268e4b782611156) (ReplayFast.packedGroup 6 0x389c55888eb03da4fdc20e8a0d10261d340ca8875078509ae4d6894081e30264000c0f11b8e0bfc34e800104a638142598395171e0e742b184890dd636c438d938b306617c405e826b02061114b9284e51bde258c070970c872b371c70288512c9e3a046f78df70e0e13c45038995293e23346ee40018d3a2c245828dc718de08442588e0510a222045c7839d2e0662740858eef0ac612244ae88df11f6243c24a8493017a36c41d18a0b1a52357c1e28cd5114e3b0cb0c94b705121c1c6f784050356000217fc099116909ae34e86ff03a25acc04c93c704a6202c3839855214a3a8445783b7040e1bac56f871b10f260ac49584d280030a242a886eb0fce18242c3939d0e36171407685291dba3b7cbf891b50f8e496c000835a80e3046c038423dadea0c12078c26b07f62fe422c94ad084603c43758e05091221446d8887d04420bfc05e81c7095e0e545c7839d1c3224ec8f681f11bee0ee43c98ddd1d4614e45098481047a47821cace050df6601c12b8e811bba37dc40587070a5e13c474f94c285ff122420f8db084d70fec5fc842301e231bc0e1821108b222142448db104d602f4429918d095a124cba48909072a251c6af8391130e4a74951805d19aa3b445b6842105120bfa135ce05283e3b8c25a88251abe4b0c50840f187f6108c5fc8e010c8603c405e89971c0903c670080f117f202642448db12e7e31bc25d826b241112ee14193150206047c3838643136a263cac984931ab5108e2b183fb8132371a133d2a7021626ba124c857086d026604c84231c9231bc13386af0492026421188291bde2e3c30180e1117a1b54c0889b9130e38141fd8d5e84931abc04c824909ba12eca978e048493026412d86af04ce108c41488bd1bde1b8c265871d09de17fc1d683ab0e1a092424c8d5e849333b41248d2a87f71a2c1fd48bd9c9231bc6f788bd09ba25bc5c786d5136a12eca0d8e0492df37bc45e82110dc613742cb896f1bde17d42ff8df70d3e028cb7e496f8e1a26d490092d1097517fe2ff8ddc917b07542658415196a409c90d9247078a096c3638b8f12e2038430198110326082419a840490e30e3c1ad4829a65e1abe35788ab1c011abe3578e030132108c724882918dd21be14496351073576c1ad475583a6082a387d71d02f51abe04c842303aa132c3578415115a1bfc34e8e4f295200fc0dd9801079e10cc4b897cc8d5f026412f8e008b2f06ac5734423884638144558e01165236c22adc72f0f39143e1448a1a8213002c2cb40998ab604241338def0d5e133412c925511b646440ed8099171e03845fc8e05017a143c2628fa72bba577c79a96e500fa3772287c707101656b47d8409997f20424133855b0d5e29247408259099a464433c88db115637bc7018b051c0a02f4437811708961314349850f26d202643c9957e8d5f042445586ae8e0f38144018df68d5f2fe47028e032a4631ba2ddc4c92fb1156e08488ab0845143e05e8df71e0e3772227c4bf27ad108e3838e02837b113c0de410982122fe2190c0e10e1d04262dd88ad0642133443e822109020ee41338def1c02190c4da92ed2452143c2ad8b8f01c2180c7028109038e215426288a708460dc41c4870e8ab7143c12a855b017a38141d78df68a1f190c4e088e7136e260c34686e324124c54141825502062e3c0708603028e01e403e807516062c1c2878d5e8c3f446430f43219c020c84702450f83321614a1786af042608542d580090eaa25cc287480f8d921b2c24047fb93e653fc6bf45bb9b622fe42dd8e008f5f09541d586e08e0f12446d846a1aaba35fa2e9d87d1006043c383439f8afe234a133c5d3073e099c1cf86a10ff626f42e986e90f5e31bc9578669037e49f438d8b8f0c123814aa18bef1bba1bec5fc8df7017a14bc225957b28a623ba3d7c39f0d42174c46d8c6e873f1a8445586a10ff626f42e986e9073e593c34e871b0c122e3c41c887104221ebc4078e028f5f1a3caa18d931bf207343d748398d3a393c26594a9007e105442381bb002e0f3c056843305e238142648af6873f0e7c41c839f0d421fec10888bd171e380c3b18e04917b550c0e189bd10e24e447028e03042221bc4bf91a1192e128c26f439f97f21a843fd89bd0ba61ba445e927d0e3618246ee839f171e01f4265822f24b60f14277812b248e24f4202961f281a042c79248bda4360e7a41ccbfb10722f6a438cde11bbe25fc6be47fb8d4222ac3fd483992fe2ff2414ce05101f25fc05e47fb8d42380c12c8c6f04c22e3c3e88e048ba7174c6d847d184221d8ec4e919f2d8d105626584148ebf130c335939a8ba71a8445585d28dc3133c27746a18b2603c4700466b925a24222edc8250ff503c60788b291c09174e2488e028b77190c4da922929ba3812078c0f11b6115ae07a92e88ac7125c7014517904a32ca217c65b0d5a176a078c0f12dc50fee1f783fb29bd03c66f780f104ce10bc70242499372261c9af868b049110be4e284c9136a229476997030fea200c0818b8f2f4237da133ce4918dd04de07a977881e336c4078938701e204dc1338dc7083f0a0c2498d5e84cf03c45fc870504ce190c4da9201083e1a3462e81c327be0eec0858b8e883f5c4c637439f9c0612746af40f1a65e2fe409b8def01e236c426e92090506357c32189b9253a261c0cc9437104a))) (q (ReplayFast.packedGroup 6 0x5c541f58b21131a46b42af8b6d0f8631ea5b6c5512f0606c441f86950dce18a437f91ab18de465c112926710b2150cb3749d5ad6a1c324c6d71507d65e0c4c68ba3036220fc601848917ce2754373869524ea46aca698a43235a18a437f870d0d6e02f42a883c513e527564ea9715131a300c4288ba30422290c8d6887d1872160c5fa49d5931a2e8c26e971507d6300c428883f0d2a098c59797250e1a2fd4659946517cd26363738c0310a22634740980722622fd45f885d117e52636b8a83eb131a111405e82832ee9263659789d517e60384371971507d6300c3738695107e49d427f86290dfe12245f3822110fa0a0c8d586cf017a1f3c2bf84af0b5a2634b97932c93ab5c541f597750abf088463743eb87d6124c5e98c3d1ad211641064511aa56120a1f5c493160a124c37383eb300e2dc4bbb845f18e2124c37397150c521bfc43e82210d9e0fac54f8e55235a1a540ee84d110124e8c3a387cb09051136b40889c87d7124cbbb845913aa124c2268d6910a2354c6ac977707d63a042e88d5c87d7354c6ac851107d62dc408080e124b911fe29784f11006157a226c44d08fe5ddc24989d59ad2083461e447f88fe44c4256c49316e111feb8a91ad0d2a1b9c31486ff09ba04c423f89bd0c263954ada928b0a26098c9ab87711d0e20d444b85c52b6216249e687470a76555c2b9447f88fe1136226845917a511fe34a84dd026211fc13197252eee124c2568c35041a3552256cc3d1d4a357223fc9d508fe12b2582c4891a9111fe0ee81312e2a46b434a86e70c521bfc110887d262a13444048e4730a611fc0ec49d593aa12b624484ac93ab2f24bbb86932e2a04c42498d412e4e1c34659882507f647aa1f5cd1107d5144634a86e72b6203e43b885108ec317dc775474b939a2752127c24f16090d763b3835c871b1d841c643ff87fe4fd228fc6df0a3d196634c8b6c809301243a543c38cb20f0a048d773012133de5b2966099db1a7cc394cd58df65f6a666c67530891c063809610870b0c6c1c24ccb849e38f2126c6930499269613b89a4833b0674c324ca18bf6365264bc26119f111ae37f89bd2e4a11aa3e1c7c3017904d67c4984b027204d2649c6e70d2a0d8c1ad80c72e6132460e88ab6990f111405e46b7888a1ada328c4b12d860e74328970692eb4614b98454d8dce1a5429bc7f712c2281402cd2110d52214425788a708b213940e386fb0d26442c27887ff06e25f944a492ed10c625d44f4862700b23b44bfa854d0e9a14da3e1c6e70d2a1fdc48491948d6f12d435b452390fe3aaa106c6930422507c25a882530b655820ecc6e70d2a1bfc31495c30f860b54b8f822303b2083221ec6930a4508361068859087932162448c5698e307c405e4c6f90fa18a437f883f261e16fc7184c5d90825c7a2e8c8030ba213c235bc6b730b20dc44fb4c538e461e72163c1b1058d313e37386290dfe144cbc6861326ae4614c09417785a205da624c1a72f3515060c9978284ff09fc2a092669873185c37386290b0e09fcb67822305a2551c93349f390fa23344f94c0f8e022164bcc4bfd8bfa200c94f447f84da162441d847e97f70b1c9334ba18b022e825fcc83f2d152fde41d91aa97c7464c9874bdb96e2122c5be4bcf8752585a106d1d3041a1d1a5e5c9b1109609ec43d4ba18be64fba5b6c1ad058d158e4018562969b474c9f54b359ac6122c6da4b0d8c525d849204b09804e069c75e4b078bd202d257bcd370546320a3efc7df2c6129b627f8af68843108438d497383a204f44b9481799661f9c2c38609160e0efc4698e6d236a29b477846d583aa0f1476182890daa295c40b925b24ce023c15494a905f610e400386771d6d04f60e8813c960f32cc3f395e7107a0efa43cc6011b1d177e34e887d0dd61bfc1298d0130661c6c2ef90a51d420edcb08892b10f12ba676193d50442046c714825d03a23e0474080b515d12c160509480827b1b541448879290209ac3f3808f2b5a04f41b04b0384ae40ca57bc57f0b892ba69788027035608124a3c947080d2b761e2925b086655d41bd830d12e22d3252bc30d06161d1c013885914ad013e41e804e952f06ac14984049473012c1b14a1b992a36d2508c2a3141b3b6cb3a9126895712c42558c4e93ef2154a7849f3a746464a4f7c0f3292126ce04b854a935f00fc2a549ad834255e24d1ce791a6d265e0e980890415264e378928892e7023cc1d802692df204c2e485cb0a2a50a21dfc6e9077d258e14489b1128f4d2c20249418c12213245ec97f1669110e33e89713059062645e8443031124ee4658a02919b077c7bc92672e6904b642a86fb2312073409648bd8d0e49b2459c1c7088647da287c69d04ba143a414c6832ea5204e3f288b28f5718cc2d6470d892a125e24b805c8e0f0d8c1ad80d708de3dcc11646d58356627a357c6e90d4f18249ce45ff823e1eaa2fcc6df258a3d8428f4563821e5fca25dc35b2d760d7a256c4931a91108e363824488431af4122441f82e617221fdc4ab01790e8e310909e865f17e45f842a5893a30f2135d4cf0246009a0f8c39d0d26116425581c710a607c4272893b23d625744b092ed130e4a742108ed12a9a27cc152874d04d60cba1cac6f90d2655ec2fd852f11de263c353824c85ff190c4dc929d130e26d491492ed10a21a4c26281c70896) (q (ReplayFast.packedGroup 6 0x53409e806b2e2a036c07886850dd6094c34e871b092612245828ac7159652a479b84b3038200fc0d2870d03d325cc655414d827a5c5406d86eb04a61a7438d85f109ba02f42698445095e3bb209ed71501b61bac4288493027a601c740964f0a4a354c6ae85d11ab104f606d825330664e2c24984dd017a05345b88a23027a0edc5a98cc907324cc209ecec32e2a094cc1986eb21b21a7438d813d0e1907063ca839923d9053606d938b2e2a02f4222938904a660cc11086eb21b221f403580f10d0a1a7438d81d1092613743868e290382053475189bd0eb607a409e83b719920e749c482530dd6436437f84dd0bbe3a0c83c82b706fa42120f4cadf1d650536110887d1c52128c86c84dd1aa60534761813d073a0fea0e0c22110fa38a49c580bd088a4e24251825330661bac86c86850d3a1c6c2a3814d2e4a1c04102862f1d2e14046ac813d073a5cb48f6414d90a218742ed8cb281b7036c03580f12e2a1bac0a681c1300e095cbc3920900b107060a6848901b601ac07881c116fa369c34d848908b21a14428839d096638648f684e51b5a1e4c4af85390c1a15cc8e484ff0a3d070603580f1029a062441282212e2a21f403580f103361bac2498059050613440db972709661c3482591ab0692120a0a6d7752e2a1bac06d8bf1300e2cbc2498bd300d603c43428885050602f4257870d06365cbc2a685170b51036e0f480db091211640a682571d0207046d641e980d603c406d814d1002016206dd775029a095c7408801101602f45fa844501b50536244814d16fa14dc03580f107d65c541418058829b01ac078853703122094244845903360fac428971500fa07a4a1588f111ea233c8e488e513ea1c3428f8ed109fe153c2a4843d017a0a0c6d5949101ae0e740a64537aeea2cbc1f59715050601ac07885370e1a221418d972f0a9b291452080bd17e611143d5453787d65c54141806b01e21a143868cb32e5e12cc41285a901790fae2498b0500d603c4bbb870d03122094b8a849319665c9c5b888791ab1033e06783eb18f6593cb8a8df500d614dc078452590fa2ba2102d3ed0a4a081229bc25d14921bac34e871b0c2217c49ad8b211bce37fc12797690a5e338c102879511ed0fae63d8489019e01ac07883eb1b7a5c5414180cf0dd6601c03580f10a6e37d460180bd1166379a29bd71500d603c460184ab8312209429b43eb892601ac0db86f32f5e2c0a067c0cf16d907c6494968a83131b7c2a640cf819e04061ce8b94819f0404067938b18f5033e3869715020207c436f887d0dd613740c484a3019e0a0c92d8ba704c62d140cd845907d62094b5a91ab10960edc1a7933f1be90626b8a810103e2124c0358189050631ea0c4c1b718821bccbd784d120a1040638681890202128c9c484aa820304045ca45a990a611148f54101831207c408080bc87f70edc741870082035c5436f868510fa1bac429844523d61394412895f2356212c47e89830f9e37d407081010b5627642d441018d3a17c4080871a83130fec0f88c03031202f23a5d7031332258a014c4b513fe5c1427281c90396209c417895d114a3b4c3fa87ff0ff2040c08893b100521d2a3d5c0e1095e1b7c342885123d647b4272882712ba257c91488fd13064844c3786b10d5a23443d5930c8cb31b7c342895f2392258c3864059817a51ac477929d2452258402c45918922315a2afc58b293115360cd845907d73d9c32e946283e303c4035c49300d65c540f891a9160909fe70c8dac8203094c63d406bae2a07c48d486e702024d6c256806b03e25c5408083eb017a1a54373935b04fe46a406784931ab2140e108972702165c0c23fc8df11f652da1f5d71502021b9c0f8935b2352111423f806a82030404b8a81f12352137403588810959040613f971503e246a4098806b0422124c6ac81010a0501ae035971503e246a41f5447f89265c9cc2c427f84fe5c540f8964f235212b213fc47f10a207c432c971500d621f48d4862907d6084424984b515422a7ca608583121e3574505827f0c124ef4c37447f83e25c548d480ce87d7124c61e40cf892635a2035c1f104a61b9c31486ff2e2a21f411086cf3066033c9c487f30e021a542d281d127163bec03583eb0b2101ae31487350e821cf442d867d00d6611cbb143eb83e25c543738629271221f412987f330661c0434a964f1255083643d8be283e3263422c83eb2e2a5e0c0d886e70d2a20fc93a91ad0c521bfc0f88489041a11fc62b8a5d2356157ca69854d017a15441e289f30e1915364c6854d03e1157e4c6845903e2083423f848918ae5c541f5883f0a6f32cc386447f83e2122442886e70abe14dc6d587c3300e095c74097870fe636b42f8847e8f87157c4c681f1091214dc6d586e3158e116437386952e2a0fac41f927509fe5e0c0c991ad0c521bfc5be80e10f865e1c72a8bc9017a07742a893a310f62f8c3864bc98fee23fc50292e504591f0e03e860128e607a229bc1f1131a0facb8a86e70d2a0a0c29b80bc8abf26340f8848908b25c541f59783032620fc945855f22625e1c5be807d03d223bc914870d109621b487441f1931a1a4c22c971507d65e0c0c981f118f612c445c41f18f8626341f5971516da5e0c0d886e70d2a20fc93a845f23560a0ca6980bd300e07c45ca47c38f862db62448dbc8f87) (ReplayFast.packedGroup 6 0x1ec25444c1807a53f225ac4b5021604545c144b5967e043c62d44a980fa32fa1fac7c123b60fd418c44a7895212d42538dce8953317c63d84a918ad12d625a84c11b411fe67c78fa90c663eca3f1ce310b721fca3e4c72f0e7a1faa3e1c7c911051ace312851f14da1aca3d5c69d03a24e3a3bfc1b32fc258523adc89712951d2e01e92c88e1b0d5414b804b04050a1e26782868c373184221431b8636186a383c89711b11b5612a92088d6f1a64be646a78d324cf473b81808d07182c2c3976d26150da6264836924e116ee05e8df31bca37f40e688550d0616ea32cc18b2bdd19466df85011b81186ebf4956d2ec2490a0e9c0eb13f2073c0e982d08c0f5d0412545f78d2a1b9c68f45df83321a4c2298900887f10fcac545db8736336a2e8d69d1a2a0ad22d4c80b0c0e15d22c1c25b0756145a2c0c4c72f6d157e31489748a9f313c0d395b48a9b075412f869d099610dc74e84328a6f2bc43d14517899613ba28ac1ad24cd1446b8188fa8a0700a46a7444f9b4236fc6e08dc310ee113a278c8031b8513960148b8489c3128c21e44b3a3a61442258c00b051626ca257c7e9188d12b64018d5c89571334285449590ae0f444f14493a6e21fdc502448989de0e9c57a447f900617dc0878ea888b324ec9b84457897e315a22ac02917d911162209426887b21643bf43fb9caa1a5c9d1820c87d73de49b343cd85563b321d4c0f316ed07c614481f082ef161c305811d02ed0df61e2896286ef0a341b140cf906e033a1b6c4e10d9d09fe05a811f149508160d283c7276907a63ca8de2838303f437695f48313534c1b141018e461e7a06dc00d0abd01ae947924c80b3123c5f3402986da01ac26e805901b622040788101096a3674bba870d00d6137402c97150dd6036c44080f1020212d46ce86b72fbe2144342821109262f4c5218a451482291c05e85510b062fd4308818923565ad438b9193176214fc22b8399126a07040148bf1001e18bcb6b4189a6c62fcc2a88a471486214443e86df0d0a20940f48bf103125c2428091931332532429f88a50f261e545d887f5289507a64288a130f262194b6989e8831320945f988510dbe08445f894bb2e1214044cc89a12992229476989030f2a2ec41bb828907521c1c8af410180d6137402c80db110203c47658c0281b7036c080820481b7062402c80db00d604045c786b7096a367442882112e2a160c386887d045e13745c58a27144a28845118b2f017a1a747618551078a013c36a8b53076e115c1cc90990e3200a20c4c1010959053641793b08203016406d84b510a20844b8a806b09121c3408080f11b3a1adc5f380bd0d3a186c6d6814d1b5608440859703073a11fa0a6c4b5045e1bac3f386090b0e1a9c07694c12fe2243c3fa9588827b425c9fb410182021c3402c80db04225c5403580f10dbe1adc05e813d00b201ac07886b7017a0f1425a8d9d0dbe1a14108810b2e065bc41ce88df11f6266422b89631762331c34e94b6827b0f14342887d045e212c412883d0ca204f43a58816827b0f14342885108ae5c0c2c1899912c6333a080c48909263524386805901b601ac07886b7017a124c0808d59096a36745e9869d0a050406249971500b201ac43e82110dd6212c3f3861b1aba18242c386a70b8a03d4a5085152bce0de442440db96da036c22c84572e2a21f402c822f110a124c26e81011ad2300c5908b2319c60f142a8869d2c321b5424a805c8203321c06dcb9500b2084408084b11c4a5302067c3cd1361016606780db190a016434e80cf01b62144b8a86eb027a4d6cb27825d18c6319c38d86110ba231aa09ed715019e036c03580f10d0a21f45a0814d027a318c0c48851073a12cc70c91ed18d61e4c5094189819e036c02c813d18c605342498c3d1d865c5403580f10dbe2974530887d0dd6184c386868510961f9c41294df13d6472431a84ff0b8a17242c580f5302504f6386831b019e036c5a0814d027a319c03580f10d0a297c52d8493187a5c54442839d0f5612cc0e080bd09ca30641e28658829b033c06d80592e2a124c61e8a5d14c221f434e84dd08ae111460c80bd078a1544b0c86d50e1904f603580cf01b6124c61e97150e1a151c43e885110961f9c41e83bf03d1016606780db190a01ac07880cf01b6124c61e8ba300b2062441289d5027a5c5406780db029a1bac03580f11746062441291ab18c6306422c8685019e036c428971500d612cc993839912ba47b438692290f261f8c27894fb18d504f603580f1019e036c09e8ba283d33864635414d819e036c642806b01e2033c06d8ba30926033c06d8c3d0312209402c813d18ce11544ea8c18827b12acb8a40db81b60534b27971514923a043759807027a01ac07882530d3a1c6c13f81e91b4e375c6e9821710ee24ec729427f88ae520466580a114f107a606d814d2c9e5c5474086eb300e04f403580f10dbe1a14312869d10a21bec12781e9042e21dc72984a926d2280cb9687951302160466741e99b5a17446d5414d827a036c12981d10d3a124c1be814d160a09fc22b8207290206ac0f4427f827a5c5406d825310a21bac24497871d4609fa1bec13d040b12245be414d827a036c129869d03a2124c0a68457040e520401f8b0503d30694249971501b604f458286eb04a61a7438d84890e1a2b1c56581e8829b)))) (q (q (ReplayFast.packedGroup 6 0x1af41f1437584a60dfa05ccf3701710c1e2f085ea859300fc4274087810e3292136c4c50ac50856338826c8427133c3d841f18b4614320f2c3df060d056e373864c8293209441f8b2081c70a4c205804506b101d6456807501c501e62478d3280eb190c4dc929d130e056c03a8149017a071c03c8b9511d6189c739879300e62d8c6714079838e190c4da92ed00f1052603a815b0e060a0c2a884cf03ba61c40a48b23172a36f410b81e503e2338a0f2cb230c8626e494e86d911e61ff40f28de6829361c42a886431382239c4db88fd136a48a4428931315962df41098cab087a0a241d3919310da311c1ad9635114622843e587c701ae0dd4401838b029236b438985f1294e369a109cacb0c8626e494e86d911e61ff40f28da683e310f414483a703e208368c9943b041907960cd83fb013101d60ad864313724a7438180751a66123c6de8283099a088443e8483171202f203ac643136a4bb403a80bd038e01e642a84c5075e1334110887d258d01d632189c111ce26dc47e89b5245226e434686d90dee0a0c26781dd30e253745658b7d1a122b14564839701be0b2421e83a909da01d429a81450c0a180c2fe81031b4e36ac8da8dac80eb21444c3807300fa01e403a83cb03ca079c11686ab0d62084c10a89771142002440187ff11d10f2e42894df10d23f7c412879301fa0c14a238a308753037c0ee84cf1382239c4db88fd247a092c1c2820f020608b40f3814485932df41d98cab00f6116c7b282c91fbd056e32189b9253a261c36c83a90f5e02f40ad88eb0c4e07b4a35879300e6064c04c8b6313b6338c4798de682b71ebc05e8643136a48a4976815a875309541d48d33079602f42258384879709542678385048251d21d4c643136a48a497683a9017a056e42a84c51afe229c40183af02b613341208cce875f190c4dc88550dee071c34689b52452131445186a912ee13d41c38ac505fd0ea612a8283099e0904a6e8d09171632aa071ca431806291c45686d90d1621441d48b2f0e1626d44db89b925da48a447e898726262f9c14184cd044221f405e8481090613141dc83cb114e4fdc3fa88030d622fd4071830b04de2ec41d381db16ee064c200930d19662fca137c44916c1038e59786d9178a53b459f80df04de040c07196eb17e61814af38bf0875309544df87af017a0ea45f3815b099a09044d285cc8753300c4df87af017a1b6437b845f042e21dc8ab9371140628144c392a30bea2ec4224949313be2fc432a89810afe4a445fa83af17e61bc43f383a88beb1ebc1d5922305122fcc5c185f517e926fe12a8bc5174202f42478be702b61334110887d2b4e090424189bf0b992e86141805883e3190c4db88fd0132272c1d0882501ae07c4b1a801323250fee314855107f52e3e01480990176272c91e882526ed21b643686b117c6464c04c922b2c692e2e22d8384971351ac5c2d4ed110e02625c1caa9023e075c53281b5107e589c397873706f250f4b5f879c96ef0a245fc968b071e2094a968865007a541a5b7c49117cd076e2668289074e152c1f981da96db332415881db83b6503a59fc397165d2c864e580988b9b202c6018bb117ea200c89d45298de2483c3ec83130622335c06885cd0e5a00344438528813b1a7c04e460ba8d602f208ec5870c165cf408e82d08c0f074430392ac95a700a45694a7784ee29da554c09715510f1e0ea81a5078e5ffa583c31d040d199e0e88327285a080a094c0b5025201a4c38866708752c167c0827f25e12c0e26785970f612ba6648809893e309d406c4923a09a4594319916885cb2bac895407f8892524c3ca807f13e2248c1724adf9b02362c5d08d86958f09446394a77857a29da28dc51b013111164298444953f14046f245fb9aa230dc5b78bcd0bf6355a04ec1d5035602741044a6d81be0e5c7d049d5acae2752522c6930332114c45c49fd83f660924d6c0291b99217e3048dc28df326b478090568bf714bc2fd86f90d26070c0868ea5194227f442f8efc8ba721442e94a4181560196030806523c9289e5e080bc944b1a1c0cd81ea94435a6451049f393e62fb2138c271214d27fe4ff8bec94471a74a544a2197aa11045ef49ff889602f2290cd75189a0a9c6cf40f581ea14824f9c4531a9d278e34e948091db020447649d9898e02f21f5d16f07d52756718830505f615a43c391fe9367214c982498d9bea319c10d8daa80af3ccc02b90b886833cec79583411e2525d641594c892c31f041a488d90fda1fac4afc6f112011eee3dd921692bb3144443491b8f820d343b5891a8be737ac6f18df10be637ea27ec4fb09fa2c1a480c7c112021f6249dc0152a4124ae3e0891a920321f449348f79ea2465c07e48f585d611a240cc81922c52366395872d188a0ad23bcc00b0ef12346063834b2a2922ce02093a491070a6414b872d2a6d21e60148cb890b700a46e4481b8c424db4311439d89ce26aa1ccc2b305621cac005829a84030ac415980151c3507e610081f90cf9090e121839907362e12121cb53073a32e2097c0cd048604ba3e1c2fd0f1650f23a5c74b060911de40d84770f8520de41580988eeb397c92c97330442372a018c55300610d1e1a3950280ab15a4926403180621d3c02a95990ee9205e40b859d8c061672413c76b06a6267a40bcf27171120063b4945e8953) (q (ReplayFast.packedGroup 6 0x3e0455b80990d02080c0c981a50aba0eb45b28071004e5a3c08d82ad0ea605ec2f88709136e4724aaa882526ee5b2c2de8b6301fd15761288203034a46c42cb827f03a23e043d2855d04ea100c08b8071004e13a4575968f147a4dda2aec251040606942cb827f1c920584274855d184e01c22aec68119920acc0bd87370be20f7438491cb128d05868d885970d0209440e88ab71cce092c27781170d7a1b2c08f816102a609eca4c89471bd64f3a211c7031992108cb3a455baffa48ec02595f289eb1c146478c8315fa455a226c49b02e90f6e1228eb723a101c6687866503a23e04101807125550e1e13d873304ea1d14421840684271cdc1409626837b05640a782bd17b9010e03a804307be1b6c091c25103a2133c72495a10aba345435b404380ea010c2678e4904a256842ae81d11a2a092c2779227074e048a021c70500ea07441288e49115a06f4267824b020648f41078ceb2b4261c436c91a90dc20d2404c83910086084c8c58193025226dc4e089d704d623f447388250e721cfc1169377100e037c4e685f1029601cc8e686230fce2a0c8ab8a92869309440e884cf19d6092c91e86e10356010a109c1bd04a248f436581d1099e33ac12595a130e23924094826b0e7213ec39f8a29100e179c2f89157142d010e36582071d72080c332869f087627ec02f893305da04a405683b32c8a010c57141bd84a2133cad098711c9207448d884f5160a084c57a8d150416080c02583ad2aea0c142ad83da80eb1c1403a88b4824735242478cf080eb048c32189b9253a1a3403a8e75037901d6091864313724a744c38387099a0884997887d090601d422681bd28d623ac8c781ed01321e4c41281930dde1fdc659832923561a5c3b483492ca21e8a226c123070e1334110932f10fa120c38181bd0f622e120dec1bd01790e1e0de932f02461a341c386d90c8626dc4dc8987253a16ac0cc848b1cea35dc5ba894308a650dc04c8969104a4cec94586971ade397427f8603285d10be6738ce9259633ca0dec44d099e4cbc110887d09020f442419773024610bc0ee8643136e472443d830d037a10f445041bd889a133c110932f10fa120c21781230c8626dc8e481990f9626e494e81bd10f60c3424083d1262a5dcc0ee83870e061b642cf80990dde169410a88591176114c577896890f7133c110887d0906048c381887a8f97048c32189b723924cbc22684cf044221f424083d109065dcc21781dd0e061f2c21e887b061a22862d2895490f721f4a76888712a91f2e997844d085e1f2c267822110fa120c186812309020f4498a977303ba0e1c38186d90b3e026437785a5042a216445d8b5311e62e1a3e5d32f089a133c110887d09064c54066842f00ea1c0ca7683151106221c7a181b7000511362678387024610bc99786d900ea0664245864313722df445098710f960e9c0ee843d253a261c4b586ef08a650dca9d8969104a1e4c039807d060a0a3414589b31b0606cc012818b10f6113421b49b390964a2c55f887a92d7190c4db91c912ab255404c48a18c8626e494e8199037a20062458caa8f9712642458d08885f16ac267932f044221f424083d109064c5406681032ee6482421781230c8626dc8e481dd070e01d438187cb087a200418685a50132066c4e5851f104a13fc6598aa11ab2464c3a3949d051a1dcc3cd8d528b4b1694377919317ee1d1a400c123070e01d438194ed0e4e0c544438b8f1e8602640db80df113a066c27686f101fa3e4c19c8f988f97190c4dc89870d1a35a43e5882d19160e6ca6f8321104a32cc6ac47cb90fa0ecc678888329da1c9c18a88872fd23d0cc4380fc8b57048c03a8d690c8626d49148972885f0e1c03a8b7081970c2c0654147893a2f4a091cc03024654fc40084cd1142088443e84810772120c03a8703138a26d44db92ed245247245e993370132221ca7680bd1e0213141378419114e2ec41b883a722a9048e601896b085e20042668221114221f42419315019a040c24083d1079e5dcc1c387030db227144db89c1130647244739337013218a42d286ef110e15fc3e594ed17fa2fd4091930b004e57ac5f980e10642051c2d58391073601cc3e78bb1113a0a2c67b496b870e2cba450cc01093a10ba400cbe71652300a36dc8c901310cbe1978bf4885f01d45e94387adc601d421786db10021a3432189b9253a02f473a8386909f25cc6b44801885e01d442786db84aa0884266959d01961b6c2858800885f095403a92092c7e60f4081896b085e35a42458dbc885f190c4da9229131e25cc2458dad10a25474401842f114125cea6e8d4892d709549048075109d23a642a84c52dd10e1e6b483871a9121b6602849d17ad213e5e9848b17cd20064b580ca8f63190c4dc929d28d51ebe0148ada831349340c4407580ea5b8a3d0c83f0652487c20547138fb24c3a124c3c904911aae15184c5225119c622d844b1939176690f85d88cab0a3c205464d89da45522fac49116f91786a06854a8b9b338c4e98caa8ac74dc403c40758e0a01d2286c69913f913d612a8b0285c3112c4d9403185c200c2097c067025d13060ef8ed88427095410943fb84a6278a1f1c14f09810f568d487a087971704400424f849e25ca1e1c27914ad0ebe27a83c2846f08dc0d942ff870e0bfa05fc40d017d0ea61ef83d486ff) (ReplayFast.packedGroup 6 0x4d8c4c68e7d0a02155c85a40b781662ca463d4037813206f48c5936f136a480401b8bc3166500de0de8099265e081c8c589b9253a26dc8e488fd136a48049b782170d02189436c86f703364d4c0e193e30742147c0a4846508c20614247858f006e02dc27984ff12b6166407388dd11822be44f78a8e840f4dbc60141ff8a1220bcb3641d79126617a0dec0b318f62a2c04c41458166122c62041438356195207ac7e5286603d20a0c7390e7e201c4e6410f8bfa043c4018a89136a263c91485d70d5a23a209fc1972ef904eebac8dbe826b09ec9ac411f90720d8a059c0112dc501d6a37820280e309440e8824b0b2e17fa02bc6d90c0a02cc4e3404387361124b2690988023047c274807500ae01c404d808f03a20944c3480431c921c0c36c96a700220ab4345870b136a48a4427844501321a64b598207034e122c0138dbd1b4e533c42894231b59004602b807500e201cc08f81d104a261a400880431c921c0c36c8705156e02644568681231626d44db89c1245247244738135055a04fc144894705fa04ec0ff96250e5e18b4b56413f82620c9c2b18a6d1a1104ee03a82511d76074455b98690086392438182fd14ca0e3c205821d03ae224444c919902061b3c39a878123b6311c1b28144826b0ba47ea89470e6e2a14b13889713860d6c69994dd1a1101c603a805704a2074410586990132080c0c9867f30d200440218e49026a1f5c208854b0d22012c39a81bb06320874122813b06061e04038413b91ea525c09d8f2f1e5a0dac79e413b8db21c2c4da922913ae209409d8143027e02f44f081bd042e36f209dc271213104d600886d900ea015c12881d1041619fc38589b711fa080c0c98b6530d204c40218e490e0a5d2c0d288ad02c20a241fe8757026a52bc09d8a6d060647e468496af0f02085c233826b06ca08b40a083a2826b04c40e88135048a087c333413b80ea392412881d100ae010cc348705115a0584144875704060ff40d2974b00221b64105867f0e1626dc47e819316ca04c4a57806914da1a446848739042e119c135822d02821884352411f80ea074402b825130d200441258103023e0e441d3813b00e6051447289bb138905160a2814b01be181468b413b80ea015c12881d104161a6404c8203032619fc724811f074e1d5c73386cd041e1af412598690022010c36c87050e16275c4db882511fa22b4116889d01be04ec684846324de61d418096270e6e5b2a09dc2e700d20ae44a587372c4e10ba08fc07504a213ba02bc05709d2047c008804300ea392412881d10db20a7c406813b055b010c05e429f8416080c8e686990f4a1f5c158829e823f015c274805700861b6403a801104a2074455b8099023e203472480bd02774d942e6411f89d2074412891cd0f4a080c0c986811c921c148c589d7136e20948e4811f02760a7e16285cd017904ee09885a10562332440d813a823f080c0d281ab03a2082c33289472c4e09ec39b873d0e860de415982ad2ff601c61b2928080af010c03a825103a21c0c73395a1049633ac3638057053e017c08f84ef134a01c406c8041227101c6008813100ea0944038411f823e1e9214fc05700ea09440e895a1002204c4021820b0406473434c87a50376012c27789a501b201c600f83b280af01d412881d10496040c73386c719d6568400881310086392438186d9156e13bc04c83912316270447389a500ae01cc02f814b05be32c42f8803f023e443c05e85cd13e2009a02bc07504a2010c0e884ef134a004455b8099231626dc47e8705115a399c1078e490db2080c8e681930f4a275c116882501be4ddc05e85cd01b2015c1a99658802301d4724807100222f6a08fd2392bda33b2008c071265e010c03a8e4904a2074436c8f8104fe02f40089869193602841d6948f09c61a2c34c819307ae02642a586912492012c3958737046e0a7c424821d13de091408f8deb0e1226d491481bd088a35a20decf7b12e5004602180bd00ea01c4724825103a20f6c008880d037a1d5c3bd82a308924482008c011075601d4724807105ca0f6a008c0751c9201c402183db04fe09440e88f812362082c10187a50d320b1400883d705610f6e4008c8a87af002c00b8236837b01d420987a5265e0eac0e882511f0201c40218e490db20f6c0448095101a0f5c15e81bd03ae2c14535848b14dd06f60a791f103790f5e1d5923b11660f5c89c89ef03ae4ed4aee849a87b7142c20987a50756392412881d10416080c226869901e657bc00b82b1058a0ea427a42e580e201d4128820325ee010c0e8820b0d3246c43d283db0376005c17243db80160b9615880d880e301c436c8075008609440e88ab701322e547248b7d017a1a0496542df840e1a7c056800f00822992156c1d107b505862a583f3060a595c17d82ad048a5b2c9bb407180ea46c42cb827f03a209447c08ab701321a0499780430db201c405087a502c209d49248d0f25e25da408b81ff03ae4ed425184e90206047c0a783b911ae1574a488deb219e1c244da92ed05be333c671865719810b7e05e82a308320b7c172455d8f4a01d4724825103a21d5c14d876b0b920be46f5935f219d05868d880a10f4a0224158827f04a2074455b8e4902c213a415e855d03fe29e4687455d871e29940eb814f037a0d8c72f4071a362165c13f81d104a2))) (q (ReplayFast.packedGroup 6 0x199e5f587d1173d041e24881068ccb35c42488d968caf124470344b79b6e12dc6cb43578d961af42e383570b8917aea6f8e088bd317a42f5853f08e51956233869709ea262c325464990fa212c377818125c246ac1e58189809a0622316cc891752301c9f28c8e8c1f54bc05e45ffa6a246949f145fd83361b7c428905b28c5175642e80988b9b084424e8763191d17265938bb517321f445d945b9842216e211dc23b11dd16e608585ab8d26469a2cfc49d16e5166624e8b708a6b2cac24e8b30840f066c3438ab504224d444779201040e462429a4523968a2cec2918b4284d316e4134458f82120ae22c2c0bd165e2e4c2918b9481970894065456b9e961b1c24045638dfe3a8c58e40cb803a032a2aecb55093a2d1a2abc39b172102a6054969e8a73005c1ec453589922cea299cc8f093a3392291cd7f098a4a8c50293ca8a13132448b4507893a3102282ccdf182e32644bf8cdc8a032814b6344f5807e1dfa226c02109e910de34c844d086d13d600a800d003a0d4a279c199098a071c0f692992605138e81f82291f6511ee05986d914662e8a233d5c324a25702232c2bd1915118eb988154889b48ecbfe93a50c8a003cb2392fc886f1a6491d81810c924bf40d68b25230110be23d8a4a8833615c5864403aee60a3414583ff103252cc466843687a30f44b3843f387fe207467b43ebaee60d7c1b1830b061a0a2c3a383db9ef210f21d2c345241501ae76181af0d324c944f3840b08121aec27c829300d62b941a943a3889202f21bec4c301790d4ebb993b2866b53b490285ee85bf1a2c29842b986b20d8c18687e880d70ff40358648843f0c3c241415f9496057c0a041a9878a10cc0d4801b2d5506a692d830d06160f1429181ff080a101c0d881a9108228720ffd25b061632d4bb98293052a3de456e419f8b8a388c2e34197a65633420a6c48b1acd051630785391cd20faa087c0b32ac9041e24e8d48816f2fac4bf8bd880ef0ae45f5403781321a0436c80370e1626dc8e489b500ee02cc99b8335187901de05b80370262026434080b30db21c1438589b5136e48048e4821f144e1c1436c80b301321a0401b8131016e4cbc38589b72392087c47e89b5245221f403b89d7104a31ec05e81070d624a92083c0b30db216141168c6701be212c615407780ee1c1436c80b301321a0401b8131016e1c2c4db91c9043e26e44c38983136a48a452d8a5f18f6319c05e9257098a180c07081ff27ee229c2ea887510e61ffc8c389a70c6614044e78865272e1e5a03bc09903361c1436c80b30d0200dc09880b7265e1c2c4db91c9043e26e44c38ba31d86051403b8cb30fce209453080bd24ae4e5c4328c190f260e9cb1a8b630ad603b4aff4077832e067c34086d90e16270447389b5245202cc52d8a5f185631ec05e925701be043c1cb84c518d64fdc453887510e61fd43ff95e718c6181429a8f3100ee1a24083814c816f0b7c05b821101321a0436c80370e1626d4900835285bf0b7c05bc0b3016e315a1bcca81185d0dae4d48bc686cb30cc61892cb18810d4ec4e8dbc866b5c0c6b4432787361124326804285d31b64bd442df81321a0436c97a9006d0ae636c936f2a022f6201bc099119200da0a4c6f115d900de0a48b71013223240a4803701320ae48c589b5240208449688d3c806f0264464803709960ae40a482df04b61c7427783ad0f4a35a43d184c921850b9611487f885bf0ae40a48bd326a613246b4419181de03a40c88ec88573052436d80b3187908f69688be08293052401b80990d0202cc36c87051682462c10e89b72392087e0bb8265078a132c90d9247196a498492d81d5055a0dec4a38971115a061648d83352356100cb7f4177878a132c923925b30c2251a0a1c28f013608f40a14149806e05dc0a48099043e462c4da9201042206120a4c705099609144568c0302924d52156c3c5128e132c92d837d052200841d2421f816631ea0bbc03702ee087c04c8681037909c6020803f081505de01b821f01321a0405986d904e2165c12d8ec3017a215452e8a61098a0ab460c80a115e20eb40c9817718c660a4013916f0e1e31ac2f888032ab105de5308a5d293a14cc633817718d50ab6262885504b60aec22482a3055a0ae4c1482b109d258ca15cc7a70f4a13a48b842ad8576096c15684130d3e4bd4615867507262832156c7a70f4a4dcc89b85f1101a2aca0bbc11902ed0a7e0598ba284e3026434086d9006e087c38589b9253a02cc3058ba2843f026438284cb048a087c108918b136a22b49aa81492402132c923925b0a560f14407931110a20da4bb5917b17e9091612d8414843f1c1445684cb01664d540a48ba2843b02f4a808b94840f4b445bc41bd9cf202f20c2d2d10179051613d8275128d04febfe88b30405044e97c8bba8223124463c40e78922300203cc44b2b2900de01b8dbd013200dc03c86811cf22df405e80e71b4e1c749f28be681cf1a045628ac9231626dc8e489b52402084436c84c92ed63d6445294cd022604443d988730ffe0724073882f0a0a59b2073d3b1027e141a03cc0370166315a01bc03700f24dbc2458d6880f31b640e28144806f00dc05b936f172a02648c589b5240251ec05e825b0132462c4dc897d136e47244da920126de02cc38e84911c16379ca7484bd022a53346ff865b00f2) (q (ReplayFast.packedGroup 6 0x1ac14483a72c4e4a2c9f4886e8173102c0c58406810b002c4d7407b835e02e2035c07b19c201ec035808506ea096412f842f0b922d4c5708c1909960f440ff85cc86eb01ec9978cda854b4fdc4968a04810b01ec67080bd00d601ec152825906ea02146048423183a12742994423838e533433585cc86eb13645a442a5810a078c035826500f6004466d408580f601ac042825f04b22eac5cc897f1769021603d806b054a01ec0428c18854b09440088bae810b1b9403d822f042214146048aff19c501fe5638bfe80f701ac456825900f601fc63c407b80d622b403d807f04b2164203fc44700fe01ec223806b115a096412f8085174a2fa4786890f14164aa4602408580f6111c03588ad04b2097c248866680f70214456806b04b231e403588ad04b2111c291808500f6084426486f680f701ec2118c7c810b112445683750996111c035825904be0f4421787d1010a0a92224c4470a4622b41ba806b04b2132c03f84490a0d07fe1e281a903fe026473884068a4722b4035825f180222b41ba84cb07a201ac12f82590e32223c0428146896f0f1492d924726225f2429585ec888f01ac456844704b22d02223c06b115a111c12f84b70386148c5bf9323172d148e12f84b72a462e5225bcb3109222cb2223cb93115a0dd4265806b04b2097c1e8842f0b3202160ff83c50352491c203808529ed10de6028be9192a2e921cdc3fd25190dd603588ad09da097c12c8375086e0e6c05e86ff088e1c5c5084437817a148c223952486eb30041ba80bc87c711448aa43a5a40213243c8976a829702f405fc4451ac502a62768f6480d702fc054801f0a2e01ac27784a3099e1724088957d121e282c5708ce527f232b2054c0bf00d622b405488db099e0774125814b086e01ec1f1414b8bea2e4a054c8ad00d602a41d284b71802052c63c44b796de16440a5c1c300f60e6c08593e31212242c94e88e5144a12dc0a5450189222faa1d2cb9300d62e545979523168102a605f806b0996156c28083a50a6a15340548c788a9b2e945ea8451099242ca29ac49d028e30f4054c07b01510e96436807f0749140603580bf0996156c2a685350a02132422d90b28ab7132c1e881a930c6491c5398085850202122a6c0bf099601ac5998b970b3e112622d81a90ba902a6264810b1e6a02a480b40bf817e2d6c03580bf003e13bc22484a3099a0ea405e8ce319c214ce9e4897f140a24b460344d996aa22f45ab444989462ecc5d58bb527922824486918917321334103c491175902fe05e820700d602fc2c24207840e01ac21bc0e717cd081e10380bc87c7116c79994fd07c600fc7d282292065108e108810b08b616aa103c06b084602fc03588ad0846081c2668b6d088e57ea103c4470dfe148c1038e8b01321a54bad4423817a30041ba84cd16da11221bacc0312fe2e8a151c4c51b3231da05fc2a3017d01fe22d807b0b7101ae03f806b16b501fe03f842300d60dd42678437013215341ba84a31c9e064c6dd899b1b7910de03f842314461a7437f81d50c5210dc58084e909b10dd61ba85330a9b124463c8e0b255228244868f0d172514ce6dd837518ae08446de876316f90dd6c38923306e9108e211932f0cad108e035932f1b6901fe03f8b4f00d601fc65541119816124460d407f80fe1a7408881d10846112405e44b7aab60262224c4492bf5044603585330222315a03fc06b00fe4cbc654849119b901fe035932f00fe1992246d6a914ed01fe224806b265e14cc03f865709464cbc6db8c551b7212342d88ae880ff1124997807f0ab6124425b82a30a99156e997849118e901fe5bd8ac315823154303839b05461a7c03f8da48a9b2694899453380d608bc299801f269914ce03580bd089208bc26d9563216501ae2a686290d3201ac0ea938518924c0428b94a9003e22b437f86e7086e156c58080d88a032d0c24e8b38874b141c63e406b8a9a39241d2806b003e306c4568501093a301a035c54d0d3218a445686ff086e59d426c84e900d6036226cc6e70d32140415e813f09b10e962a683a5003e13bc45685010aba084429983a90ec63232280c699035e5cdc16395b5296110de37387f30d3210da1d2c54d074a1a6431488ad0dfe1fcc373967509d201ac06c8437a4721e942b885690e462c2c4229274874b13bc2518797017a4cac9518b950a022e4a035c3a500d610da2a6c745082a22b4511854d1c9e0f3cc17476990a21b7c415934109a91d163b48e49183202643a28c7a8ed302643b4801f0f62132405e84492c991ec6705837d017a20ac10886850ead1dee1d185b08ed3026427784a30ed208446718b530ec633823b4c7690ef61e5e02180bc8ef702f422485b117251da610886851c1620ac05e8757a72e52e49d64745817a112426285b118f11c2e428882b25f64f2a384d63d080d1bde0e18e73234a08ca03bcbe5173e1a2c03b40818c4a071c04088ed1bd2319443b8e811bb235fc46589448103375463480811d0207bc6f692e711dd1166130805323ce26f435c8619017a124422c8df28c33186448a94a688b3124410b8e0b1bfa21dc22c46db97ce02f40cd95291b751ad63db86b48d4b1b6c352848b2d051b6e2458d648d6f122c6b146a5891630ea0a6c14d1b750b1e149800d0d2a1b9c16340b7816e2e7a163c2c708c51a26248849d16d5) (ReplayFast.packedGroup 6 0x2994ada818d2d5a287a03dc69504be01ea042c06b02120a2400588ad074e084c15c825901ea50f44de8121010a061a15cc8ad001602640da82b92a1602f215cc491016d07ae03583a7269906d603583a704be4d320c3c06b05120e9c43793e90e52589a0aac02f24de000a065c6e70d2a032c00684628257124435a899b1a990426005810681eb50f43ce96cb2875002e45683770016027e0358289074e027c07a86950dce0b1c50f8c530f061e1c52082fa81eb01ac14483a701ea2d8c507874b281a2d44b1a40f585120484b0f85e0813f01ac14483a70d36027c37382c7019626f4309928b2b6a144c2758cf5033d032e37386ff192610640aa409f80d6019614483a700ca2d8c04f943d01271cac14089291695019614483a7003b0484b0f854b0f321a6c37f8567013e24a40da838d15f6061c33e400b803a13ac00588ad00d60e9c00e8259085e0194b5383770e2a1c64049828d0516032cae2812b101e11f4a5e95bd06960d343bf85cb2ce5032e1bb82eb0131024ea1e8305141e4b243a5872b0e6e512408482b880170194456837700d61e4ca5f80cb0946002c146879d0f061e142248099093a024a005c0cb00ca52fc3c988ad003a09641bb800b0dd203d434a81ea81eb128c04c81b70006024e223809281970194a5f8793115a007412c837700d61bfc06587170e2a1c640f58099036e03d414692490f3a1e04172880f08fa067cbf8834d23f60bdc4448ee685cb1e7439b97bd07b20634b56419f901e067c23e40f580d60e9c07a800a83d71bfc31495c724961c8cb5680172ad503d60db80f4801701ac1d395e5090a54b400585b30a9503d637f80f50e6e1e0c3c2878705f615bc08480ab002e01841ec856b2aad0426007803d07b2203c2e340f5ad961e748ff872f01ea17141728539101d024e36e86f31ac2350426a4065803a13ac03583a707a222b434d80650dce31b41bb95c50c52384c00e8259085e1bfc065880f0e32024c9338125090246bc43f815b032655acadd830300e612746b4849d028e561434981eb021223ba1e8c01d09d601ac211828b051a02641d380651c2622b400e8259085e1a6c1bb8719093a024c1e9853b0af601cc1e89585028d024e04993d088470ddc04c806b074e019470988ad003a0bf4a1e8305141e01cc04f84eb04b210bc34d86ff0196009c3178971037e0f469d5814680cb0074275806b115a0ddc00e80650f361e6412c842f0d361b9caea91d32b8a1e4c233880f08fa1c644128473294e0bde24e8d69028e3504349886513d2042691484ad28250196035806505ee0a2c13a80990f361e643c988ad003a127408483d087a7032c01c410984b210bc34d84a301961c641e98039a3a6499c01c802680cb22b403583a706ee007404c81b7108e000c3cd879300ca024c29e858f0d36184c0844065874e096421784eb00c90f4e29e81098aea13fc36e8d4112e901963cd87992ee6474c2a5809f06a6499c01cc48107a612ca00ec377115a01ac1d3803902120a2c00e80650846026226cc82b09c5108e03282eb836e211c41586f880cb18a434a812b297a59dc17287ad00ca59cc181806d08d50b96055869082571a5431486ff2b8e492c00b81871a2256ec181401d80d622b41bb803902120a2c14683a71c2613bc266842f137a04ac00e822308ea615cae3951106bd04ae4de8099108e222ca7d849d1ad220ac25690dc803b26f434d86ff0c521fcc37395c5161a183415b91d506be52f407c801d2b8d042603583a709de133417e943d0f860c14507872b297a1e343c78449013206dc001810925921d2ca248ef7057247843fc8d69045212b481e4109937a027cae8811e807301ac1d388ad09de133425183770072002c00b87ad08460a3417584d9297e1e74ae387810f0a0264c10849d202204ac4a0810905ca0b2226cc06b0f5a1e4c1d388ad09de128c24e981d07a1108e1bb80390f5a005c3c9806b074e22b427784a3084652fcae380030132111c6b44485abca047a211c9bd0f36163a01cc06b074e22b427784cd085e128c1bb849d007209d4146828b05ee0bac933848504ea1e4c21789bd0f32474c1e886290dce571421143d181321a143858d68807310bc2a5803907a224ec055969f007a0d8c54d9010890b1a443c08785202204acb448125019a2504af2835e8893571c925818723c9111e5f7870a8847158c24243d1807226f404f919b0f32047c15c986d0f824fa407c80c50e8243cc8ea4377915a01ac1d3825f0d3a392427784a3085e0fac1ff849d1ad24f2c504890d017a462461e4055a97a015442342c9933635a204dc3a71c26097c34e83eb0dfe152c17e943d01361e343c782c92c92073c013830b06b60d642b695d0809301ac1d3825f1c9210bc34e83eb07fe0ddc13a828d05160bdc93382030416073c01381bb06160124a5e964723a90dde03586ff074e097c34e83771c9210bc1f583ff0a960f4405381cf1cca5a9c500830b06b60d642b695e487ff0a24761974b0a96029cb53802706160d6c1ac856d2bca5744a1e405587fe01521f5c08f0ea9015693391d506162c22024c7f31c62012402a87e306bd0f4612f869d0dfe0e9cb249869041600fc04782c90f0a1514b659725023d0dde33d866d2bda61a439796ac84e301ac144840b080e09c4a0681ff150d0dd61bb83ea83ff))))) (q (q (q (ReplayFast.packedGroup 6 0x568491e8129069209aa021c0ab010a002c084842f0d16214401b86d9138a1bbc0e289b918ae261c43e8043017a132c28b8133074e06a461e845113da0f944338c63079e209434b812708cd010e4e289b9130e26d491492ed006e21443458a5f14b60bfc26280431746229c00f91a9187a11048b580392131049e04894a88213021463d40ab821202140088b40810b002c0558127010a04dc428810b139222ac6da413791563822042c1270156002c04284cb026622ac704821109921bdc8598bff08a210546b141278156042600588ab172102ae042868b015634d400581090d160ba46de41098346145c1d38391099604cc34580372f46042c0d489b9301a0c846b489871bea1144ba18cb28157002c05580cb01db4dbc5be40cb970200dc25e9353166646a405bc48b16e502ae5ca80850a2e0e9c2658037099206a4859917916e1021600588ab0109027e50d8e08810b021400580bd042207341179257184a0a8c70480432e0650444fb94e5192a04cc00f8cdb11f626643518db5015611042258d63013e2ffa055cf9f2131027e14491a901321a144b1846f10e24d1c1ac4085801622ac5c8807b8db21a2c10e40558b3a0152035cd83000501566f186011be101265a281c51679002e042800b00d60e9c03d8055016e012404f84eb0e2a02ac21780ec8157027c275807b00aa01ac0248289074e032c16380aa81db61c41448005074e04da04fc07b001601ac1d38055016e01241448005085e027c314869501960b1c3f989bd18ba4b244ea96a72d5a24ec7bc409f80aa012403583a709de0214005807b05120b92042c06b074e01ec02a80b70092132c28b83c52d6a496c9309871248e1c6421797ab06160aac154819f0211002e03583a700f6015405b8049051200140058e4f03aa097c34e809f035e06ac0d2986907d60e1c042842f05fa009ca02848501da101cb9296352ae20f24409955718f229d472b405580f601ac0248289000a0e9c0938055029a096400e86290d2a032c16387f3137a5c944ea96a701ea4b2405a893b279a555a0a6c055024e01ec03580490512001400583a7036a1c5c0ec81df0c52063406582c71082061c0a681fe83bf002c0ec8521013201ac0248289089651ac9b088cf104a27d420588eb2c3e1e4c1388b6283b310dc5ef41b580aa07aa0a6cc7f0a410076144821301ea0074a1e4055824e015403d412780f601ac0248289074e097c0938e4919220744109986901e9049e03d81b500f601ac1d3804904be1a741f5842f07fd027e76184cb078a496c0939871248e2a5c4e8409b90ee0a9202ac09f00930124005814c8093002c6b3805500d60e9c024807b0a2e002c04d410783321a4c22985fe8137097c0ad8c790bbe300202ac06b074e012403d851704be056c0058b9710da31f40cc81c304761c82024c06b074e01ec0ad800b0092015404d8bd51a7e30fcb4c84c7156a041a04dc00b00f601ac1d3815b0092015463c8a210a12300202acd9f1ad6301421f8c7c809301ac1d3807b02b6002c12f869d00920fac709842f01360a3414580551726359c705885118f20844c11970306d2064c47d8dfd261a5c946f9415b84b26022083c5f7013101ee005932f1c0d018699b9703133100e61f49790801701ac01c8289074e22b400580b700c21a5431486ff058e032c62e80ab099613ac03d842f0fe626f40ad96a725923de4b5640ab98ba0a2437386950c521bfc1d384ef04be1c6408381d92592314cb5682ab03be02ac76641d9a516144c2008433262215d41788572833f61c48b684b70169041e314840b2b6a595c96480ab03be5ab201cc06b074e22b400580b7085e00e4083415b915a018437386290dfe01ac1d380cb01da09a41ac952d1c6211dc1fa4039915a0184005806b074e132c28b977304be1c640ad87710f5a067c065828d05160f6c01c419faee61b9c0ec95310c825c640cf84f507e5056ebb9869502b6492c397885708063efc91a8bfb0195018603583a7115a002c03080b784b21b82030c061115a0e1c0358289016e002c37f83a7085e0b2417b871509d604de071828129c655a46238b510e520d74409962107ea092409b8f7881c70a241d3840b01725884494975f01c65724b1a42f780d6018414480b7001622b41d384ef05cb0b94a718c4716a21ca4b0f89bd281a595a172c40b080e24a42148427084a00fc76a42c9915a01ac05b809900160e9c12f8e4f09de064c25182b99336051e2488dbc810b097c27781d50d3a10c4212840729c6311c394835d08d50186456806104be09640424061915a02dc04c800b00d60e9c27784a3099e0ae424e814700c21a2215cc0991c9e064c24e82c8816f002c456806b074e132c28b88db2ee61c5438c80b7078a491cb5a925b085e5eac15582a90616042608496350e521d9c0cf804d00710426bb9804522fa00e43b6819e816f01ac1d3800b115a145c12f88db010b026424e81470b32018641592191879002e456800b021201ac144808500f61a5431486ff074e0b1c0658c5d030e02dc12c87f3137a275450f96ad00c2503205bc8ad00160424042818d104a01ac37f8695051201ec1d382c7019631740c38193016d07fe14483a7143e5ab47329656816f124405b920d0179063603583a7058e0a2403d8e312c4e07fc39b91ff143d061e3148289080a) (q (ReplayFast.packedGroup 6 0x4ce0e38855256a228a095c12100160eac032850b115a593c12a84cd00a6133c079861702f2046c0be89bd0dd2036c0768041015e00740548bd48253048400583ab00ca142c456964f04aa133402984cf01e6185c0bc811b02fa26f437480db01da0104057801d015235aa090c00b0756019428588ad2c9e09542668053099e03cc30b8179023605f44de86e901b603b402080af003a0264251849d0255047e39982750e8212ba088d1c911fa0e84744851e82130844a38957c81db1f7c1b14093a3ce1ae430c40658156002c1d588ad04c2014c277809909460194265811101da024c08f81091802030463c40ed80160eac0764093812612444cd819b17cd024e0498491195d024e0498c028223002c1d588ad04c213bc03284cb00a6026436f86850946104cb278e4f0326044463c8e0b1b764aa450191c90c6e2a7c6f9411183260ae2084ccad02220a9c5d940e781ce2fa2049c49101823162032c109001622b402980990756098427784a3015601940498c7919c20304600411f98fa30140608ce48127026408f877b1336066c5d8406580160eac029828915520194049943d280a24a4090411f8132049c08f8c7a824f53cc64f8bb508964c7a08fc0990182300a084c00b115a014c04c83ab04c213bc05584db0016098434e899700a60e1c524850f0b2e593c20986850c4a0eac27784a31d86499c0138ec906160d641af82950e5257443f491d50f7e0ff406a9649020604640df84d92ade31e437e82110472242448592a312ee265456f8197265614bc66140ed8512038ca718c4716a21ca4b1080f32c6102de3af80bc815702ac6b380b1915a002c13083ab09de02ac24880b109963522058c00b115a014c04c83ab04c213bc25180ab05d61a1400584131ad2266c38581930a6d02ae45680a98016014c04c83ab04c213bc2458445093a02f42658dba80eb61c403a819106e901d63bf80ef1471015602a88171721012682783ed07de0f84820401f832608a403a400b801622ac00f403997ca122c5e8401f816e00e402484cf30e2002c0ee801f04a204240548b131c1236d425f887727ee280c8e480ab074e10f435b8551008603b2055c09119b6116c32640a9821200e402480b71722133cc38800b03ba007c128887d04420a0c24a8483061a38246b1885108a642bc04c85a5015610f425480b1012202a2055c1dd0e0602aa084c049016e007c1288bfe81db0a2410680e2816f004402440ab8c522bcc2d2409b851a0a2c2d740918aae336a042c6992476575c9d281808093021400f8265009202445c8801f04ca078c03f8851021627246da4091810a007c1328e0900931b6404880490346071462b40498db203b4024409198f6002c01b91a9138a26d490080911e1a36f2048c0b71701021600f84ed003e00e4132800b099610bc0558091010a07547c29773024e04a421e919306ea035c04d809918e6358c1088108813707547c29773087a464c1ba887d089a1bbc34c8c49013656c4b98883b06a6047c50e412998e6358c66d84c90bb60f8a093c01f04ca10bc5c880ab8d1613b401b8c490d32002c37784cb010a07547c2887d089a5dcc055809b0be2225c41d809f06a6287439a830d09660d6c1af84bb30ae0d5c32097a4812300e400f82650122382208fc5892f4a0aa40479235061a1f3432091f90cee16a2084c6df266e06848e24091801610bc00f8b9518f6042cc06865d09da27144dc8987006e312434c868b10fa132c2269773013602ac41285f10c0a180c4328de71bea1e4c04890d2815700dc62486990dde132c04281d51f0a21f422697730136225c41d809f06a6287439a830d09660d7c25d80d72f4a064c10789e0813f575cad883628137312437781d51f0a21f4226864923563954bc687dd143902160ea8f85078a496c761804f152e0f0a01cc039017901ee2458d3a8087209441f851a8073002c4558039008601ec0428693003e09940058e09098a1fec66d809b08961a4c42981c710fa56a41dc841d1292218c3138e7500e6076c6b14085803e00e4008826480f7007c01c826500222e42021c01f007209940088bfe807300e400f800b008622ac5634043817a007c1288039001622ac15184ed09d6010c8d48853042207341198909254638246b189f708824a5c8aa4043801622ac01c809f003e08441288039001622ac15181cd0466241c47e80991722037436f84eb09da24244c38853088a1a140218d631be20c9c8048cdb03260a240a1838f023d010e31281cd0466243c34286fd10a6197c4848987120e47242c98cb3104a18d43ab88650a921ddc3a7896c8073007c27584ed0016094402180bd18f61a2c92b89c5006e13144da91a9187a3be49769229088245ac453803922a9010e03d8c250179007e00580850086007c0559209099e04cc4558e0917fe36d422d84bf216502ae00f800b010a010c45580bd1c122ffc262844b2166133404dcdb501362cd200fc00b010a010c05588ab16262c4400f84cf0212122200fc8ab1c1221447248db52626281c4978a052546261c25f81d1017a122c6b191a901321a14094801f024e336a094cb1116260744a49826f04da4e5c6f183b91bf62094c148409152e21aa093c28930d203d439a8737188e225cb1340858086021400588ab18e5010e0088042821307742678ceb0496) (ReplayFast.packedGroup 6 0x2ffa020c031008200740058413019e22ac02d8c731bc602f4bb38cda8083002c1d580a8807322ac02d8e0880630194005801d0756010414388ab00b61a94018803918aa351c3be8a4480630074455805b1ac6007400583ab00820a1c455805b18e60104032807700f6114c0cc8693003a132c00583ab0a2e016c455810726a2233c4fa84530d261bbcbb9887d02be01d42f5882507f232cc23391ab00d61a5c2e786550efe18ec02587a50f76445487c910d222200c47a3407b803a22ac02d8bfe80ef007403288ab00b602646b1801d1156016c0d09337106226848e488cf13d650dc5ff40658016007402088ab00b6160c59a404180820074455805b1669010602d801d1156033c639805b003a22ac0208d6300b6007445580cf017a1104151891717fd01060328077003a002c12d88ab00b60eac34c80ab03a209fc7c08c9b008227e203bc05b003a22ac0328077017e026203bc07b1ae1019603b800b003a104c12d88ab00b60eac37786990c92265c44b8065013e046c0d38cf50242020405096a70eb10206589808080ef0074455805b0296026202dc6d900160eac03b82870162026c06d805b1502315a02dc0db013602c402d936f2e362f9a06dc09b10a2002c1d580b100ee0a1c4e289b524523c3c264809b80160eac03b828718f6026c02d80da8137002c1d58077050e31ec25e80b11b79016e00e80370dde002c1d58077050e02c404d825b082646a434c80ed2fa2016c3d280e7187a4dbcbf38c8281cf5f9c64740778162039c094812b021e1b6405987052bd22a044dc8077125a4d4c621412b816631ec4e289b524023c22094c0e7003a049e8d4803681cf1a2c058809b01661b641b28d6926de268a058c037003a049c26580e7013627144da80cf016235a461e92291e062f4a093c12b006e007441f8cb30dde3fa40c98129019e02c43078ba30c8626e494e81268257026c09480cf01621a2c0de8b9d1862294452682fe8253007406780b1006e1bbc04d8d69107e32cc7f4819318f627144dc929d136a4804108823d024f07b405e40e7878a20fc4d881a8819f12ac00540b1803a026c00583ab04b639242c184ef082600dc37791a90d3219244cb8897106a019404f94b5034e60d40908d690c1e293c529802681530a2405080a90036152a054c00b003a104c1d5825b09de033c14480a12d4e595c18282fb0e121e1c8c9409b813602a4059848b18ad02a6058809b01524dbcbe78be680eb202443e80e7112e0dd403a815102c6130433b923481cf202443e86ef2356464c23386690879026e01b801d015202c437786d90166002c1d588510d1627144dc898701ce132c28b88092ee6057c04d812702520a7c0cc951d245a06fc412843d232646aa094c7a710d2114c99941279012002c1d585170996214443e83df0d2e02bc412889729be219422984510f26049c5cc409baf9e084400e887d01ce132c226800b0756145c4e289b9130e26d491492010d1602c442880a9006e057c094812b17621324bb583a5114e0e0c8aa913f07c20fb41869153013643ea095c9ed17e104a600583ab0a2e057c00e88090996214443e83df0d2e02bc412889729be219422887931762049e03a82a9194d039e4e289b9253a02c405480b30c1e2e8c55880bc815300dc00580b301520eac12d84ef0d32039c0f24121844a0c2c53840b1816202cc0748c7a823f11ec074d7cf1805036e9a98c028163007401b86ef01660f7c00583ab04b61a64277841301b603b4058811b0312060444b80e882371a640058ae7296902c634c80ef296a069c05840ed80160eac12d84ef0d321bbc07987e701d30d8c04280e7afa2136a06dc00b003a104c1d5825b09de00dc34c86ef07be21f43248897013e0194a5a81a70162599c1af830b08ea2e3411b40b1832602cc06b80e905be299c534823680cb002c1d5825b09de03cc9b1806506be1d4c0978c9a815f1bbc43e84eb08cd02ae00583ab04b64d32054c0a90016096c1d58517003a104c1ef8af101425a9c25880ab0c921a640d38cf5132e1a4439c9267179e08dc0668a708157002c57881930756096c28b84b101420f7c04c87d70376152c111818b14e20d2c0be85f11cdd02a6005825b0756145c1d484ee810321f437786490d32021444b84bb06c6027c13c830b199a27e2032c0f30fce32cc09f8362808309d4246401d801622b402980990162066c34383ab00ca142c2678255099a09fc020811f015202bc055801d1c1608bc428867101b6085c5a784590102366a06dc0b10016019428584cf075622b412a84cd04fe010408f80a900a602ac00e80af0ce21b6c04c40b180160eac032850b115a0954266827f0082047c05480e7015f002c1d5806504aa142c266827f115a010408f80a900a6026425184cf01620074057819b1336002c4568053013202c4032850b099a133c25183ab04aa010413f811f0152007405781270922116c36d40af8a021dec10340a98f560fec0e8869d1a1e332c0508421029e126a020c00b115a014c04c83ab00ca095428584a3099e1334b2780f30dd226f493e861701b619fc0bc817d01da046c0398041015e007409081290256066c09b813310ee02a46a541378242002c1d580650a1622b4b278255099a014c26780f30c2e05e408d817d137a1ba406d80ed008202bc00e80a91a7d))) (q (ReplayFast.packedGroup 6 0xc143c988090dde022cbb9887d104a595c67b830f00de1204933805103261a2ca1b886510a22f1a037d4ed10fa0f3c2168479004e05144438815126d01ae17d82ab060a2024377977310fa11f424183cf085a1b2c035889d2b821a5cb65406b912e595c67b814500d50196377977310fa025c052817102c613d493380030902120c44b80a929da234ca5a4055809200c49978037075a022c26584ef04b65dcc002806f02be53b403282fb060a0aac02a406590fa025c0b1926712b9015626584ef04b621f400286ef00de53b405f8c53015255d2024c4cb265e00c4002804900aa091490d925b248e498403a9355107a22fc14d40558092132c99780052c0e57c48d588832b7d01269978049078a10142038193104a20fc4eb8098809300dc02a932f10fa00c436a84cb000a01246408065011a02c42768081104a27144dc8987016d02060028c8100ca21f4040408d99e6307c9f28bb680934cbc377862900aa21f401886d509960014382808d09da01bca7680bf01ce012444b89010cc602ba024d4ed0dde21f4bf48647018e221c23c95752b62027c02440e78f4a18b43d18c61057a0b4c493894f1ed20cc47a640bf89da1bbc43e80050d2e02bc44b97e90c8e05acc358b5e811b4cbc26584ef0dde18a402a977310fa00c436a80050e0a12643168385017e480c34b8467112e26ac71694ed124e221c39a8479011a17942198b5f129e059c1718340817f1e943d1906f05ae0cf479c81651f59020605780030d2e13d43d2935f05a63dd2037c6ef08fa55b44e183cf112e498c9f84055806e4cbc265803104b613bc38e81d52ee621f400286290d321bbcb1d8997295205640b9816509fa499c24194ed0d9e1e9402a935f1d3101561b788970f4a252c01dc7a31d3100c626580050e0a00c4a0b83c524b6491c997803b04ca618c2778825107e24f404c804f9946101201dc4cb078a0dec9308cb5248e496c90d91a903aa02644b886810da6462c4db91c9055a06144a34031816600dc2658081000a1c14027826500de34c44e289b5017e13bc217805500621d4417385ce806334c413280311296225c01d405596b233ccb818c1e807734c443e86ef08ce20ec15d88092ee6099431883f70f5a1dc4320877f09ea011409280e700aa419c85d90b51f4a168c01d405587ee190431480550a8e03b418094db0f520fb4835907103e23e6a076c2ef055646741bf8b4c81cf170c72c4055af4e188c02a8f7c817f00140598705006e1bbc43e826519021ef403280b119e102de34594df023d02c683383f7129613d479982db058242e4c0f907a80df00dc99788090dde21f4265977301661c1402782650c520014277806f085e02c433186690d2e55d42e7843d05ce02a44d588f7232e24043118055196d02c6059842f0dde21f4bb9870504ca18a43a88467112e26ac71694ed124e0704443830f0f8e11e424c843326220bb415482ef0eea0cd4933862b0c3e15ec02a85fb26d62dc2037c0b30e0a0994058404f806e18a4059870503aa1a64624932f10fa1bbc05f801700de013c21784ed03aa132c21e9871000a0facbe680b6809f013c037c1d50dde005c00283d510fa132c7c2987118921a64277806f087a10bc07381fb011e24749338027043e1d1a073c4cb09de61c4bae82fb18a6536c1549267043e009a037c1d50dde0f5443e86990c52320463081c10942040419d82b50c36489c580801500de10b4104880f08fa12044808473066a46ac320837f233a187c454935f05a63dfa00bc699002d02fe01b932f099607547c280b3017e039c27680db83aa10f400283d530e21a640678209035a10bc06d809a81cf00dc00284cb03aa3e141d980e38dde00141ea98710d32075431480cf041206b404d8897030213e406d859510b2170421d8c510885036e37788f7232e0c6a067c6ef07aa1a640fd91c725c2225c04d40bf806e4cbc377800510fa132cc388c490d32075431480b309de52a477d80b107d60bb421780b7a4ce10ec01384830ce60c3c49340b189960102055c0750bb255d2054c47929da0c7204fcf6d0efd026ebf4883313850206442932e80f709f40b48cd7135501de40289c280eb487c368406dac56335cb16402d805a2412035c80b0f990196228927280b71c141328434809f00141d94041800a10d2018c94b0c7a0fda00ed84f0871005e0d69700801707543ae8432800b005c005801d0756001414380411156016c0188db517fe0a9c6394039975e32a41538c16806300e400e4017801600741d58005050e010401888ab00b6096c20984ef002e0a240508ecd2cae10944d84017a352376c3d28e091b6a336c6398de30f2a60e441280171cfa37c446a90ca802f03cc3f3949124920d8a002c04f00820074455805b000a38246da8bff017a1a8466d40058062001400e800b07560a2400b86290dde20fc4d896270e6e207c07a943d0d2e029493a82fb0a9601b42b0401780620a2400e800b0756038c00b88970a96311c052873501e9005e00b961f14c9013e00e88ab006246a400584131bb60eac12d84ef0946010402d84db009e38246da80bd19b6378c43b8990809f074414480a102c10106018801d00160eac43e80410aa2132c28b83c5089a254492d815f009e0c3450e80ef05260d8c44b84068083010400e80cf006222ac02d8c73016e) (q (ReplayFast.packedGroup 6 0x21648f285430dfe555c1558439087a1cdc8d486ef06020204042968500d9021642c81d5055610e421e873b0e723124237856d06c1020630e850d0fe501ee02a83b500b1015602c8055075a60fc45a405583aa016434c8629181e216439b91a90dde021402a8005024622ac12d800b29524c040ac816500f610e4c1a843a80f7202c4b8805b1c7e12946d18dfb022a31ca02dcc810972368a02ac6ef0d32005c02a8d7b296901560d3805b1af6005c395806f23521bbc04288590e761ce40ea86990c52149c0c088910aaa015433e83610a863b22037c6ef112e1f9c293818080b70ec402cc8590e6e1cd400b81d50d3246a4314805907aa016c21d843900de4e8caab867d0676150c03d846f07e101ee39d87390d321bbc314956d13860f2c0c08645112a069c95e406f90b20754314869900b610e421d8c0f0dfe05fc0378c8106760bec3c0879901421c7c3108f0b1dc20dc475f406f98a2191c408846f0bc5016e42c89710556186c4118c8080b3216439b81d50d3246a4377862900b2016c8d592e1113a5a1436089710871016e0028555002e18a434c81d510b219f42a180590e761ce439a805b06c60d6c0638027189258e202dc6290d32075442c867d0a8625c4aab873b0e721cdc8d486ef010a10e418180a100b601bc0d396850ada21f42af406f83aa18a434c88590cfa150c9d1873b0e72005c3778645296a16d42b6818f2bc501b63d584d680b71a640ea862912e2216421c843d00b21cdc39a91a906be11bc2be831880b31f9c002801703aa1a64377862900b20d3c44b818100ae5b8202cc8970fce00140ea86990dde18a497081810312015e2aa93a280ab1a6431481d5181e034c42c873b0e724e8c33e86cf296a150c0689308802f1bbc0ea801680a300a4686404f8d32221c721833d1d590126024833f067a3eba024cf9b068641c2020c31f1f2218cc7e94031866e0cac8248633228100467db8fcf05b23f5a005c023001601040088031006e0784024804f0992115a027cc7b097a36f2024c48f00a1002e00880310092002c02784a30db22a04028cbe726a6315a027c031265e008c02080370e0a0044005826500921bbc314800509de013c41f874900a2015417384330b9e0e6a02ac40b135625ec44996032c090146bf18712809f1264027400b806e1a6499791a90dde075400b803100460044020804900a252a402a84ef05da002a02ac037000a0f548d484e9009e1d6c04d405189d64cbc01b800507aa1bbc0ea801700460044020843d09da033c04d830501b6225cb65928b24c9013e37a804e80934cbc00880410062012402880cb04221b6406f848f1b521814133404980220104018804900a3123c62c404980624cbc02089c5136e23f401b80cb01be123c24c859b25623532020c011000a00c41de8023006e01046178d0b26a627145e389b503c248047868b688083008c00880370db2001401883bd1502308caf49353136a2eecb8181e116b9008e00880410062001401184a309d601241c2805926a6123c03640498db2015c684935306f1008e9978041006e1bbc36c8031000a1c140248c81138a015c68489b713721a3424591c9253a008c22d80430156102c0c99351185501269978049008200dc3778031000a0154276805b00f620fc05580b900d601bc02897e880f712642478d4880a31bbc31488930bc60142035c6ef0c5255b44e1881101d6225c44985b706da4fc202dc6ef138a26dc47e805b0f7a01ac446806f0e0e270a037d20f018e178c11391170c8e221a035d7e92ada225c488966880b71bbc31480ab2ee2060c0c9805b01ae5fa40eb956c80b71b642cd822d042e315a02ad32f0092010401b86ef00620014277838500aa20fc055840b032601ac4e2805b136e039447e848f0b362e7c036c45b181501ae37780ab107e102c0d8819301721d242a8987125161e94035807b12f6224c3ed87e112ce28c450e80eb00da1e9c7d6406d8a62604434685f1065e14fc49a406bafc614a202dc68b00b614c41a1833d12f61f64838405b9746116c608405583ca20b2024c0410e0a4cbc01b86d9006200140248055094613a402d8d09150234ca02dc83f04ca1bbc02d8d8d0bb2238451787e100cb428c18f833280b720fc37786290306102c0d8809b11260fd4b01956c80af0dac5cd40558082001402d40498e0a09940f28005004620b41c24041a65e00dc3778031000a46a4353804104b61c7402484e90f4a1c140f280230f4601b2027cc331a9a068c5b54041806e4cbc37781d5002e1a648d480050d4e18a40188705008213ac27481e50046387c04d889307ea0704ab64041a65e00dc37781d5002e46a400286a700621c1402084ed009e008c071809b0e7a20d4247851916d6320c02b8d44809f00c4245804e80a33144c2f404f800a1264684404983aa4c0434c81a7132e1742018c03109960014997887d00920eb42778051078a496c65a926106f624040af930f23560a4404c8825009d01460188049265e132c1d684ef04b621f436a800500a24cf401b86ef00aa4eec3258825011a1b645198bc480ab4cf443e86ef0ea24eecaba864b0152225c1c082f880a300c4024932f09960eb4277825b10fa1b5400284dd0116015405d86ef02be0234032806b00de01444dc89c480df00bc054846680a34a744c382fb0a56) (ReplayFast.packedGroup 6 0x1acb2d4059806e01e201dc07900160014028825b04f253b4037888300b224c404080a3011202540b2803b06221f64068836f110e00da01dc013000a24c4a76827924ce00dc44387a500750206009807904f2096c04080371d8e312c101408184b60014028807900160204498827900de220ca7680c701a20dbc44384110405020600294ed0e4e1f64068887d0406104434c8daf110d016612d800500a201e4005827900de080444184ef00b2028c3d2846480b3080c02c80810e4e388cc0a4081802653b413c97e90c8e335c063804508ea0c5449298010e6a50e202cc72d062a104406386ef0d325d8402c831a80df096c00283ad15e2028400a806300de152a03ccd631156140a037d2772f850056009801507ad018e18197c505f500960028051093e123c6a388ab1a95006e532829b0e5e20f40374013812e004c37787af09f2006c345800b00c61a648d481810c8a20940c980792f4600944dc8abb2ede2a9203cc01b01662982031c01b01661ebc0058013012e13e403181930652209403c8a551c4e28aa03cc0790026025c27c806303260ca441f87af0036002c3458e79146a5f3c54a40798026025c27c806303260ca441f801b016629a40748d6880c7018c0128b2280c7006c05987af0016295403c8a2a804b1ebc00d800b0d1600140288013016a13e42988e7901ae037c0728a1513262aaa00dc09700261ebc45584f9162e006c52c8025158602048d4883f234628fc194867f2436064c0318aae8103004c3d788ab000a014424c8a9c804b1ebc010c005091e014200dc09700261bbc3d788ab000a014486c848f1585004e3d7801300360014028873f0e621fc4b0d8021093e2c52010c09709f240940404013800a025c05a84f900261cfc01087310dda020c05280f680371a2c00980250042006c005809b157202cc9698a628107025c39f8731010502963f58a9881071bb4041409b800a127c02840978052025c58f809b106e44d404dc0a901360294567409b813602d439f84fb0e72201c4a040a98b262b6c052c731012e1cfc3f4809b0e86210c0098021000a0144546831522a20cac8068a4901f5026e04b809b116d025e0148adb012e026e01b8b12812f2924217809701662c4a04bc8ab01662b4c05580b51d02025c37590d900522b4455e80a50152026a055c0b50c1a0502054c19b042e00a45668829159e28ec3f396da814b00a405a8e81012e13e400980210d3a094cb9288c501f22b3ca638acc813f1334490409b805228da04bc0291431020e3f597be81031cfc010807d862a017203dc2f906be0142037c3dd081101761b0827d00a300a46868051010601ec02e8d31093a12446778cf319d201bc318897f108e339c2658cef00de00a4318808110561324864405d8106221402e8d2c80f7020c03d808300a200a46868d31093a01f42488cef183e236c674407d9a6200a4686849d092233bc6748c1f1c9201f203dc88500ba01ea041c0b3185600a4686800b25aa02f2028c0831a5a014405992d51855014604b80b3138a26d49148051177230847818cfe812f020c0148d0d1a5a0236093932e81070144046807d017a34cc014805d1a1a25fc6158e491a1101f605e806f00ba20ac03e918f178901f603e8853005201bc318808106e61a14312805d1a1a27a44f5922923924ae4a09808302264be45cd87f5177a4abc74681bf25ce2efa03ec06f00ba01f44f591c925f22f1a03ec05d00de20ac8c78bc680a3014403e8d09011b124402e407b80f630a203ec0291a1a002c6964051805234340058d2d0052014402e88850052343404584cb248e0f1492d941709de618c49e8405178a30ac03e94e32c420c52028c0510101022e12f8414810b28b417088eb03260a843c9967d03dd0206bfb8d0c80f702cc696406f80de014603d805300a101ee03d8b6680fb01ec029805d0422070c9c98b6880f701f403d8c2a80fb01f412981d100ba125c6868e49156e124424e8ce880fb014403e837300f60964615407d80f630ac5e2805100fa017424e8cf1185a09643f985f10d2a1b9ca0b925502b602f408183910fee07ca03dc07b0052343402e80811c9e06bc78f4081842201ec0148d0d00ba02045498a91178e070c24e8cf3021608c4484929d092239cc685916d19010206108876300b901ee02e80bd12fe34ca037c09900a1016e0b783b680b31bbc41d87230a3a1dca02bc6ef2d8101560148ad6809f09e4a95401d800e18a434c81d52746155400e86290d32075400393a30d861b0437f87030a76016442c87350e56005c8d48005166e002c265843d090610ec1a3965f0f16016c71f804f0af20e2c6d1404f8d861b0435f804e803b001c02c88590e6e07548d4801d000a1c7402a968508720aac1d940558e3a0014b7d83b2803b18a434c81d500ae001e00e800700aa0edc02c406d878629c200ec00700aa016442c8737002e075434c91a900de139c03694a9003a52c2037c00700aa016434c885909da6142036c4e7306a52c2003c05910b21cdc0ea91a9055610f421c800709ce60d49804007916a016403d885903aa0aac21c843d00aa1a643148c0f0e761ce439b8017235247943c4854300da0d141a882f314460feca448007034e5a14013847101aa1c642c591fb204600a425a406d802e1cac34c862903aa303c02a807b00de)))) (q (q (ReplayFast.packedGroup 6 0x1f615d9695000a014403e833d06860cac7a780711e8101f678a82bf1e2d01de15d800500a202c403e80771e35020e009816d05a23ad203ec2bb000a014405880771f760b047e44077ad2a0014028833d0656444c87880719d8a257c93d4045800e096c002805100ee0114038807d05b6419a03ecf47064a0cf419f8f5f1e36388c7bb4071808a01dc003825b05c60b64795404580ee000c274825b000e004410194850576001413a921f07fa01140388cbb08661e9c03e82e3059a3d4c7ab840f017901f6219807d059e3dc47b58417017901f61be913280ef00442cb800700060aec002805100ee58bc14d872d0ed601f404182cb22ea0d0c1968ff1068e452a041cf8706860cb479083471ec501f689e8343065a3f2c1a3912480ef000c274825b000e0044101948505760014028804500ee080466485a101060c9403e914a810743d48108383223d01f619280a480ef001c00880050576000c12d9485040613a4022841b04ee01c45118245016d01161fe98310731004603b8011000e096c002805100fa02a412d800704061c7465d8d2525ea18540fe804500c501f615d800500a2487c97b896519a602a203bc07705761e9438e8c972d2a48e40018005256e001c12d805109d2080c97a918100fa09f41898315044a120449888ac80fb000c00292b724f6225c022801480ef0aec3d2871d0d3e5a5491c8003000a4adc003825b00a205b403b83470156080c97a91810cf2073c23e85750f8a1f5424f80151acd0046003800304b6004400382bb04b60014028870d00fa0c9419f808305ae3ddc711914a81073e1c7118f6280fb096c00282bb0e1a41ba008c2bb000a0144386864f02ce0044195833d21ea3d34757911112c20b2c875400780060aec12d800500fa209c04180070b2a02d2003c25b000605940b980a3012a01f40418007104e0aecb2781e901b2002c4064007904e001c044408381460aec3d24007904e0aec002805100220364002880d18265d5c378800729321afc041401185763f047f88e4b1c9a0c9415f801112c23f2a044c2bb000a1fbc2ca889b0c7e304c70680831f823fc415f8fca81070014028832b067a43d4757890080fb000c0ac80a302ca0aec12d800500a21e9403e8167133e1cac2ee8c1321ae406c1c4907e80fb020cb2780a300a64fb415d87a504b6000c0b988ab02ca0014028807d06123ebc24f80e51ba901f6009808300a6096c34e88ab000605cc051807d070e0aec27481591d2a1e9c38d86bd0d72059400280510112453406a84c325e20f1c05e408981060aec12d800309d205cc0ac8e9501461e9c34e88ab00fa1c6c35c964f00a602640b2800500a217a404482451b1a0122044c1f70b76382a041c00500a2000c0b2808304b60122041c0130576000c002899f0ede487c73089e702ca02bc12d84e9012a09d408b8159014602240b980b91b1a499c45682bb000a3634a768099243e014449885e91c6e17cc0418ee681730014028914d115a02dcadf91aa816f02343be40b598260362057c165083d01f615d800500fa0142054c2bb00fb12643d140778c7e3b143d2853b0b8216f46064069a2b601a48b3406ba2ce0d0c7f2404d98e638246f18dfb0422073440193748007001402880030576096c386859705361dac032804d00060aec002825b0e1a165c14d876b0e5a014418a80c707462562034c2cd225d0136002825b09de0144265800b003222ac017c49f091e36ea00cc48f1b69000e12d84ef05760014028800300d65fa406383150e5a1cd43cf82bd0566132c0264003800a000c3f7964f1159000e12d889b112e224c2778005000600542cb8407026a5f54009825b09de0aec00280512ada333497a87a5057a109440680188007004c12d889709de001402883df005e000c03493a9306a55b493281d30cb10136002807700a1011600183df016a19a4026802f2302011403e8e5d015101f600287c8808b000c1ef8155005e02d4022805d08f219d405b882100fa1b9c054407d87be05540178003016a011402e84790cea02dc410800d23021cf4057807d000a22c437781b6816f0f7c35c8003016a01343349275015302a40db40b587be000c017818b015e06ca058c33f06863eea057c0a9000502ae0358005073a0142033c0130cea19bc033926723e6009a054c1f51295029616b8f62812f569c123823f2321020e1a18faa80f300ec0ba40398072337a035c35b13860142034c4e9000a014413c8275138609d413d8897005d018e0148d4f000a014402c8d631156018a02cc0b3187a35a402c936f1a91016602c850280c7127c6b340599ad2002c05e82af17a600a46a78e491ad254bc61e403b802609e4a89401985622bac1cc806914fa270c2de817a802b0014028803b0032096c041805910fa01e4005801500d6018a041c0a301420d543d187a52c5901ae13b806f0561018e101800500a2018c38689c3102255b444d8897008a0c8c48f85c1030200da00cc01300b221f401d807904b613a4bb98483044a088c97880150406145401b40158032022400a820280b300ec03c800b04b6001402c86990ea201ac1d68083132e0ac2041c00b000a0144041848f15ed020e002805120be0c9483b406b80b21a6401d806b00f102060508b6500dd01ae377800500a21d44ab695b11022270c31480b31126) (q (ReplayFast.packedGroup 6 0x396c44b801b005a00140288337068608a4826402d8036003444b80050ede32f4b03883f23fa01440168feb06723f72016c00d112e00143b78cbd0036581c1ef89571cb60014028895909ba008c275802d14f63c647c98fe108c2103c13988f9129a117417182cb00d611a47e3402d800a014426e83391e463e647ff82dd03ce11842078273249e1172011cfa106723eba00dc00d112e00143b78cbd12ae581c41f91fd1cb6014427684e911c6080c49e843300363e9c7d18fa51e263e3c7ce81e7081e0b2c5d5401b868608a481d400f8d861b1c3d2869b2f15003600d8005243e003c3b5829b00960ca40068a3d00a2026439380308037001490f800f0ed60a6c0258329147a014404c801b09da02c200dc005001e1dac495400f84ea00149bb8041197a3314395872d0e5e003c27684e9003621f40528e630905006e0028051062e00b2007c00500a2010465e872b0e5e01ec455800f004601a400d848f1951006e0028051197a1cb418b8065008e002c00d80390166023413240398d7600140288065198a035c90f825502d615dc01b80750f4219fc0c985310f4e00e2034c00500a2010465e872d0e561cbc03d831700ca3314023800f00d2002c00d83990589006e0b18779085639ac00d406980461b2436086c50d7600140288041197a1cb4395872f00f60c5c03284eb198a011c455800f243e02bc0b180fd0ef210ac73585c5265202b4204801b04a215940fc842d01221df4034832d227d02be0028051058a00e40f4857702d61de415a4039816a02bc8b34023800a01440208cbd0e5a1cac397807b062e019466280471156003c90f8275261e029404c888d01fe03f4697800304aa058c2bb96210036008c01c81e9016a02bc49140b5863e0ce48a7407b84ea0014028887d23560294731806509d656fa020d377001e001490f8051016e02d4275807b10fa4c3c71b8041013101ee00280b71b1a01ea05ac0b700f6001490f80b500960a6c39688d9062a03342ee9010816f4ddc0078005243e13b427480b507fa561c00280511b1a238a05ac00500a20ca404c87f90686436c4f2903a801f001402895f12aa2003c36b88e309da01ea007c005052e003c00682990e5e1cb4af8937710fa02d41ec84cb1545010602083370672401480686331f3102d643e80051c5502c63fc832b211a40bc3199094806300c4461404192460d0c53f40318062010453f409f90fa027a057c32d228502ae265925b30c2491a027c2a70422070c34988510df6112c263858128364b8ca7288b90d5221d443989e9032a25dc43388690e9a0eba009c013009d02a6009896e80db004c03640a580260522051c0132bc1025600983528127004c303408980260472043c013096502160098b4c8107004c2a7408180262f2a03ec013049d01e600993cc80ef004c66640538026499a026c013022d01160098d0e804f004c8cb40258026464a00ac0130e8d00460098026800f0014028849f0022001c4558dfc800f001c40188ab1c15001e00a80070022202c1d6800500a2127c13088ab0f4a338402290d6802b001c00883ad00a60984001800500a2479c4de88ab09320014405809900a2018c00a80770336127c6708df31bfa116c07288031fea121c82a4015802a382c93081468023001c1d6805304c200444de8092802322ac00280510022127c7054011800a001c13088ab00a601341d68e810132000c02887a5002200946318bf109920302012c0250f2a035c07287691be500960128077893e3002012c19b08b6552c012404d9d1a177493483be808b1e546f240258fa631e2003c053013200140288007093e009413084ef094622ac001800500a23384600845b018231e40ad848f0db5009613084ef115600140228050800f098427788ab00a602643828003000e00140288499013600945ea8d6b099628842fe400784c213bc455800500a2001c022c4cb005d001e0298099000e000c4558015980602f4a858e0a800f014c04c826109de128c4558003000a014405e849f1802066c343844b000e22e45028c7927f2056c6dd4007838e4a8c94e898708960212001c25b00060eb400384ef002a0114026406f893e381a026c0a109b60fec4564045802a01f40014015808a00548d48037000a014400388ab0031001e0098e49008a096c00180a1000e0eb45b2800500de22ac00a887d0b2e46a426f8245094601dcc1489970cfe013453e86f10d0600dc05e8de31bf63824639953d0a5e04540e68cd4809b004c001825b3052011400a91a9075a137c2518af1034a02845b28597115605f40ba85f1023200dc02680bc80ef004c0018af1008a00540d282450b2e02841d68b6504b62a9c933802707fa29c4063807880df004c12d80030142001c1d68b65000a014445686ff0d3a593cc1f84ef07d6326c3f7806f1552073c013870f0c221c4415b8064808b000c022807700fb60fc456404587be01f4022800280fb000c12d83ad09de22ac2658005001624e203bc00307be01161d680808007000c02288ab19b600dc02291a9002a01c6002849900a10116001800500a2004624f8ce0800f1984337820a8007001c00182bb04b6001400887490b2e2c2c10181a5008a1e94b5480870d3e4bd4c14866f0cf2020c6e8807705765a54002805100fa0b5c1658fb506860cac876807121bd) (ReplayFast.packedGroup 6 0x8442648ed7234223ec35183a1045a00862a080f0803f000c375800723ce0eec00f802918be373c6df80211d021bec428868f1b8614bc01180f10c4a13c40158da1089e123c079805080470eec62f8e811b86035c56b86eb23ce1a5489887f3107e56c46e085f11c62013437184ff0796128c8de91ab130a1ed46d0402187761bac8f38c5f1b9e36fc74086fb10a21a3c6e1852f004203c431286df09e2008c015d2090a4a02f422a81c7098a0a12011c6fb1b42113c10b88772626123c30b8a0300a226043f3839e80433a0437591e7226220fcbc18e310362534c8d5844e803f001c00183bb0dd6479c031802918be373c6df8e8110a2370c2458da1241213c405e84c5114e111450380f1132a44c4a4f8dc08033001c457400d8052373a003c00500a2000c24c80630136006401080df000e22ac12f8e490116382c63c80bd04221604a0d86a311be23ec11683970216007a003c0190042018c00380051156382c6008b19004603f40158c79009e02f41e2800d11a2031ca1684048047008470588511632018c0038023005631e4108804f017a132c1e29247001a4c44be491e106d237f2015c00504b2505c92a92af137a02f408186691bca5c941ca8dfc8047008458d800500a2037c03180071be61fbc0158c7904b24954957804911c6033403c8023051e0eca015c6e31632382c002805101be018c1178211009e02f426583c5248e003440793112f9214ac2f78dfd021a194c7c5889f1f19008600388ab1725006601088ab1b750036265925a8007216c002805100de216c006800500a2000c05e84cb0031000e42d800500a200ac639802d1be21b8c07282111c12462448388fd045a242c472800d005e2ffc0018b91072e042c275801e805f216c0028051005631cc7048499161e013a015c00d10b6001402884cd00310036704802d10b60014028802f001a03f453e82550482336c1c9802b0dc202f415886aa805700bc42d802d000a003407e82550082054cad3400d805e00e442d800500a200b46f880e50056123c6da887d1c92027cad48bff007600347de833f1ffe1f0411596911ffa40044308fec801b00341fe82f31fda3e540f38f1c80773f8448c83392c6e3ffa015c02b1c1212fc6da402b90b600bc01c80051c12505c015402f9c1231cc264885b005e0014028802d1be203947d3803b0326216c0028051005a37c4072802f091e36d4639821100721b8c704822d021223ec5ff9201000607ec8c4823517223c7405e8139007e3f8201dc03910b60014028802d1be203940178c731c123e54bb88e0103362ffc0018b9100760034a438ff911aa5eb417a8042807724647de840b067e0c9441e8fff0fda3f42017cc73007200b46f886e310b6001402880e501fa000c5ff8eff0212064c0cd97711c0100b642d800500a2006442d8e090076078c01e807f042200e48d48e010dbe001402880031722037c0168511045900b643e885b1c1200f4275803b03c601fc01c91a9000600bc00280511622064c022802d008e0e3c202911b078a2762022c03b10b6382401e84eb03c601fc002805100062e4406f802f00870e5c2648fe0807b00e401d91a91c021b7c42d800500a2000c5c880df005e1bc458880110d0a38241088043045a064c01e8a6c8087216c47d88ff2836086c4ce80bd02ee36d201ec04304064d0c01e80c7019201944498077160d010e36386c30d9a0314b019343040500ee5ff803910b62c3c01d8db51c12011405e804b18e61334021404b87be013a021c85b1c1202f426286f1089600bc021800500a2455477a8ef306ce0ce48a4890122e5010e42d8e09017a13143788039089621f400282a105c225144a491c9121a010cabe91ab18e61f6c7798d78808b216c01d8db51c121bc401c885110fa00bc0028b110996505c813925b12a231cc277820f044a09943938369011237ea017c02f008336d401dc02110b500be42d8e0900721d2401d80031c9246a45c88c73007e02f404c86df0422001402880df000621f4378802f283623ec1168193000a13a42768fa71d224d14101403f89da105201dc85b1c121bc401c887d0e920f7c0028051161e2ffc01d8c7309d213b40278385017a116c81383c530c602ac66d86c7112e10141d69603009100ee42d809f099a21f4378800529da13b404b403990b60014028849900c500c61e2855100d900be26380371c1100b63bc80f700a6031c2414011805200440168c5f18e600dc0178059235222b2017c029002200b40388c5e805b02cc42d800500a2392400c4011805200b4018825303a21a7437f802f1b9e22bc6d088510dd608849c593891c8a21f438d80bd0946040c2f8801100c611146e38629110e1c042bf8dc309e2519c2eb4011a712128c12986eb03a239149c5822115ae149476184e507f61eac02f803f007600440518a710186370c67a83fd08fe46acc338dc10fce0ed2017c00500a222ac724802e806300a462f800500a222ac24f8c78805b00a4016802118bd00b6016848b00c500b60168dcf11561244705402d84a6117c34e848f00a2001456b88af005a46a407886df091e0144002868504a61a74375871b10a22b5c10294a91e6e01140c9803f00fa4c4c1db82430ae2280c8e486392142218409d88c5137a222c278915c805b134c049401b8dd62272006c005001a))) (q (q (ReplayFast.packedGroup 5 0x600388af000e0004001800f0dd2007c00686fb00321154010802f1b7e008c6d080090c12009e2e98dc28047214436f819d00c621f41418c5f2432008c41280df10960142004c00d10a21b7c0ce80630aa210340cd85930df601546d08009042e21dc62f802d03ba1ff443c80271206123c1d0805101ae1f9c14488d323b60172017c00d0df6115401088510dbe0674031855103361ba402a8131137a184c131828303ba368410b8877005a1ff443c80271206123c1d0805101ae1f9c35780a90a761e64405944a804f21dc10b86df0df6282c4d086b327f21384013402d842e1b7c47888cf23921acc24787e700a1008622a80bd038e189430589ff11de233c2fc824d13ea13fc29688eb0f2615246df869b0c2615ca00cc007001e0004001801f001a008400c80bd0c4a004434289f7025a1fd4296894109e100860038001003e003403180610021006620686e90b26003409883df002221441178211001221f4264989d06d2243c6e18a0b0c12161c45384b70fea0c1a004c211045e214436f8ad915aa189437d8da1094e21dc99194650436336495481cb039223ec0828a0301ba254c4c088c7001224fc27b87250f720f04236400f800e0004001801f001a1bec0988019135a00a46e086df01c200844288685005a1a740088211001e368443b932328ca325410d8cd92552196c6e180bd12f223ec0818a03045a3ac40c9857f2dfe46bc0398dbf037219442ac400f8002370401680110422003c264813c801f00046e0802d00721a1442886ad03aa0f14761887d002208446e080e10dbe04c4b81836911f626144cc8dc3045a00bc4a38a1303260274b7c8765001e00c414d40399b8200b4761887d0022084411780e10dbe1bac02a8131017a506ca7289f7039a131c2c089850fea40243568193005e13c499591b310f23bdc03396f8805f37040dc86510b4d00b642880e108aa00b46d0802318be0a0c05e860b13fe071c4778aad24521ac4a05402d90a21bec10b88770222526a010c01f000e000c0148dc100020034031848b1b42018c0d086df10a24cdc0ce954913422fb4b8589032716317c108930c8033221400c401f800e139400c80070006007c014825d08aa095c3758c5f1b9e0a9c4288da110fa00ac01688790992116c34980c1004222e2016c6eb04ba095c62f885108aa0a9c6d0887d00562b541ef804f017a0f142a881c304221bf456b86930046586426483692afa46846e1890f0d521844505865f114e14b43fa884d0bce17b46e0880f0b1a055c0ae80e5002a0f34028402b88aa070c349806313e650640cc977f260603c425188250d2a119a011c8510386) (ReplayFast.packedGroup 4 0x401a013c69d2f4a003e1db800e803721f400d401590fa005400dc2d52dc600a400c8d4f00aa000c000801b003a12640044015802a00a400c8d4f1076371c4648000802b00a400c802d104a134462f82110946003402a8027005e1bbc404801d0c82005442888b5006237043ed858906d2217c2e2403184220034382801f02163b4c10c402f805200ba013c029003200b44128027005f371c4eb8000804f00b40ea80550c521a643778809002e007432293010412009c65c9711053a1794609904720860b0c829402d83aa353c02a81930342371c31486990dde202400b801d107619149808209004e32e414e85e51826016c15e40278142029cbd28c152782014c0424019adc600a401a800d0006007c00086290d2a1b9c0168c5f115e004441f8e5d17da13fc00c822110fa0a0c8d588870b7e02f43e7857f1b821fdc07086e3131216b200cd783107e1a540c986e710a2368410b8493017a0774989848f1406281447e929d261a1ff46e08cb918ba4a2c00c8dbf1dca009a016c0030052000400f800d042200b43b18dcc805b08bc373869502625e0c8d4883f03262fb413182a71b4246ac3f197611b82244c3b088c51b85009602b80508027004c0284023812a0142002c00500a10086043805080330204028400f89760142004c02500a1)) (q (ReplayFast.packedGroup 3 0x353c000849d1b990006014800d001202f400080b32a5e317a000c009017a21f401480191a9e003402a8003003e0004220800f17da004410892e3283627744c388fb07ce0fa48b5930d0d1e37040418dbe801f110442a84f2801321f401480191a9e003402a800917da21440078003003e0004375813110121264015802518be08840ee84d1262a008410a885923c9003e05997cf18bd002600d801510fa00a400c8d4f00aa5b8c001801f00021bac34e8011110220246248017003a20ec24c80230042002400986cb004e1904007923507d6023c33b8719098215d42e28d031b7e1e746e0805d0c02038401990030aa6) (ReplayFast.packedGroup 2 0x2001c00580bd000a00dc0598499093e018c0018a5b14be31ec63c91a905fe2e8a001c001000a1264031849f000e00dc00580bd001246a400140098002001c00580bd2a5e54246014003aa5e382a000c0290032353cb7b80290032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42512 : (runProg 6 (evenMask 217) (s42512,get4 s42512 0) p42512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h60 h64 h78 h87 h92 h94 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u23 Z2806 23),Z7014,(R u1 Z4 1)⟩,⟨Z609,Z3881,Z609,Z609⟩,⟨Z1343,(R (R Z5052 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2062,(R (R Z5853 u56 56) u120 120),Z2062,Z2062⟩⟩,⟨⟨Z161,(R u109 Z3151 109),(R Z7316 u16 16),Z161⟩,⟨Z905,Z4326,Z905,Z905⟩,⟨(R Z1515 u94 94),(R (R Z5323 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6244 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z299 u78 78),Z3455,Z7430,(R Z299 u78 78)⟩,⟨(R Z1039 u92 92),Z4676,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1742,Z5454,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6616,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3665,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1163 23),(R Z4858 u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 Z1892 45),Z5678,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2937 113),Z7077,(R u65 Z30 65)⟩,⟨(R u109 Z660 109),(R (R Z4033 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨(R Z2100 u120 120),Z6000,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z184,(R Z3232 u64 64),(R Z7338 u16 16),Z184⟩,⟨Z936,(R (R Z4456 u56 56) u120 120),Z936,Z936⟩,⟨(R u30 Z1541 30),Z5363,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2299 45),(R Z6282 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z341,Z3501,(R Z7491 u92 92),Z341⟩,⟨Z1098,(R (R (R Z4718 u56 56) u120 120) u127 127),Z1098,Z1098⟩,⟨Z1776,Z5489,Z1776,Z1776⟩,⟨(R u49 Z2492 49),Z6726,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3715,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1215,Z4931,Z1215,Z1215⟩,⟨Z1959,(R (R Z5713 u56 56) u120 120),Z1959,Z1959⟩,⟨(R Z2677 u120 120),(R Z6920 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2992,Z7191,(R u65 Z64 65)⟩,⟨Z764,(R (R Z4105 u56 56) u120 120),Z764,Z764⟩,⟨(R u60 Z1417 60),(R Z5246 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2201,(R Z6064 u92 92),Z2201,Z2201⟩⟩,⟨⟨(R u1 Z213 1),Z3321,(R Z7371 u16 16),(R u1 Z213 1)⟩,⟨Z992,Z4534,Z992,Z992⟩,⟨Z1588,(R (R Z5386 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z6384,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z366,Z3561,Z7571,Z366⟩,⟨Z1114,(R (R Z4780 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u107 Z1828 107),(R Z5597 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6780,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3764,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1278,Z4960,Z1278,Z1278⟩,⟨Z1988,(R (R Z5764 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u113 Z2714 113),Z6941,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z3067 60),(R Z7294 u16 16),(R u65 Z116 65)⟩,⟨Z823,(R (R Z4240 u56 56) u120 120),Z823,Z823⟩,⟨(R u30 Z1467 30),(R Z5276 u127 127),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2226 107),Z6124,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u14 Z262 14),Z3393,Z7399,(R u14 Z262 14)⟩,⟨Z1008,Z4592,Z1008,Z1008⟩,⟨(R u30 Z1627 30),(R (R Z5413 u56 56) u120 120),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2337 45),Z6472,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z389,Z3616,Z7661,Z389⟩,⟨(R Z1146 u94 94),Z4804,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1866,(R Z5642 u127 127),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z3830,Z559,Z559⟩,⟨(R u30 Z1308 30),(R Z5001 u127 127),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2035,(R Z5806 u127 127),Z2035,Z2035⟩,⟨Z2777,Z6974,Z2777,Z2777⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2836 u87 87) u120 120),Z7025,(R u1 Z18 1)⟩,⟨(R Z615 u92 92),Z3885,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5196,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2077,(R (R (R Z5865 u56 56) u120 120) u127 127),Z2077,Z2077⟩⟩,⟨⟨Z172,(R u30 Z3176 30),(R (R Z7322 u16 16) u92 92),Z172⟩,⟨Z920,(R (R Z4353 u56 56) u120 120),Z920,Z920⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5347,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u43 Z2247 43),(R (R Z6253 u16 16) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u23 Z306 23),Z3463,Z7442,(R u23 Z306 23)⟩,⟨Z1067,(R (R Z4680 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1748,(R (R Z5460 u56 56) u120 120),Z1748,Z1748⟩,⟨(R Z2457 u16 16),Z6656,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z437 65),Z3674,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u23 Z1167 23),(R (R Z4879 u56 56) u120 120),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z1924 109),(R (R Z5689 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z6885 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z2950 60),(R Z7131 u92 92),Z35⟩,⟨(R u30 (R u14 Z688 14) 30),(R Z4048 u127 127),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1399,Z5217,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z188,Z3237,(R (R Z7343 u16 16) u92 92),Z188⟩,⟨Z970,Z4480,Z970,Z970⟩,⟨Z1576,Z5368,Z1576,Z1576⟩,⟨(R u45 Z2307 45),Z6304,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3522,Z7504,(R Z349 u87 87)⟩,⟨Z1102,Z4736,Z1102,Z1102⟩,⟨Z1781,(R (R Z5495 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6758,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z495,Z3724,Z495,Z495⟩,⟨Z1239,Z4939,Z1239,Z1239⟩,⟨Z1966,(R Z5724 u127 127),Z1966,Z1966⟩,⟨Z2681,(R Z6925 u16 16),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2996 u124 124),Z7215,(R u65 Z68 65)⟩,⟨Z774,Z4116,Z774,Z774⟩,⟨(R u60 Z1422 60),Z5252,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2205,Z6080,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z227 65),Z3327,(R Z7375 u16 16),(R u65 Z227 65)⟩,⟨Z996,(R (R Z4539 u56 56) u120 120),Z996,Z996⟩,⟨(R u23 Z1592 23),Z5395,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2325 109),(R Z6412 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3578,(R Z7589 u92 92),(R Z377 u16 16)⟩,⟨Z1125,Z4787,Z1125,Z1125⟩,⟨Z1840,(R (R Z5604 u56 56) u120 120),Z1840,Z1840⟩,⟨Z2522,Z6785,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z525 43),Z3773,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1284,Z4979,Z1284,Z1284⟩,⟨Z1992,(R (R Z5779 u56 56) u120 120),Z1992,Z1992⟩,⟨(R u113 Z2725 113),(R Z6949 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u60 Z3077 60) u64 64),(R Z7299 u16 16),(R u65 Z126 65)⟩,⟨(R Z827 u78 78),(R Z4252 u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1472 30),Z5290,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2230 107),Z6148,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z276,Z3401,Z7405,Z276⟩,⟨Z1018,(R (R Z4608 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u128 Z1660 128),Z5432,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2357 109),Z6488,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z393,Z3620,Z7683,Z393⟩,⟨(R u23 Z1151 23),(R Z4812 u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1875,(R (R (R Z5649 u56 56) u120 120) u127 127),Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6824,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3858,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1314 30),Z5010,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2044,(R Z5816 u127 127),Z2044,Z2044⟩,⟨(R Z2781 u120 120),Z6980,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2893,(R Z7054 u16 16),(R u65 Z22 65)⟩,⟨(R u45 (R u14 Z622 14) 45),Z3976,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1362,Z5200,Z1362,Z1362⟩,⟨Z2084,Z5960,Z2084,Z2084⟩⟩,⟨⟨Z176,(R u128 Z3185 128),(R Z7328 u16 16),Z176⟩,⟨Z924,(R Z4366 u127 127),Z924,Z924⟩,⟨(R u30 (R u14 Z1529 14) 30),Z5352,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,⟨(R u43 Z2251 43),(R Z6262 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u23 Z314 23),Z3488,(R Z7448 u92 92),(R u23 Z314 23)⟩,⟨(R Z1089 u87 87),(R (R Z4694 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1756,Z5473,Z1756,Z1756⟩,⟨(R u128 Z2475 128),Z6696,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z455,Z3682,Z455,Z455⟩,⟨Z1201,(R (R Z4894 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1939,Z5696,Z1939,Z1939⟩,⟨Z2626,Z6904,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z2962 60),(R Z7177 u16 16),(R u1 Z39 1)⟩,⟨(R Z746 u16 16),Z4064,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1404,Z5235,Z1404,Z1404⟩,⟨Z2155,Z6032,Z2155,Z2155⟩⟩,⟨⟨Z192,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7351 u16 16),Z192⟩,⟨(R Z983 u87 87),(R (R Z4497 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u23 Z1580 23),Z5373,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2311 45),Z6332,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z353,Z3545,Z7514,Z353⟩,⟨(R u30 Z1106 30),Z4749,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u43 Z1792 43),(R (R Z5504 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),(R Z6768 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z505,Z3741,Z505,Z505⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4948 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1970,(R (R Z5739 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z6929 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨Z87,(R u60 (R u43 Z3005 43) 60),(R Z7249 u92 92),Z87⟩,⟨Z809,Z4203,Z809,Z809⟩,⟨(R u60 Z1428 60),Z5258,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2214 43),Z6092,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3341,(R Z7384 u16 16),(R u65 Z237 65)⟩,⟨Z1000,Z4568,Z1000,Z1000⟩,⟨Z1610,Z5401,Z1610,Z1610⟩,⟨Z2329,Z6432,Z2329,Z2329⟩⟩,⟨⟨Z381,Z3585,Z7628,Z381⟩,⟨Z1133,Z4794,Z1133,Z1133⟩,⟨Z1850,Z5617,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6794,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3799,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1293,Z4986,Z1293,Z1293⟩,⟨Z1996,(R Z5788 u127 127),Z1996,Z1996⟩,⟨Z2754,Z6963,Z2754,Z2754⟩⟩⟩,⟨⟨⟨Z139,(R u45 Z3115 45),(R Z7303 u16 16),Z139⟩,⟨(R u49 (R u1 Z849 1) 49),Z4272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1504,(R Z5302 u127 127),Z1504,Z1504⟩,⟨(R u107 Z2235 107),(R Z6170 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z286,Z3433,(R Z7413 u92 92),Z286⟩,⟨Z1025,Z4624,Z1025,Z1025⟩,⟨Z1678,(R (R Z5439 u56 56) u120 120),Z1678,Z1678⟩,⟨(R u109 Z2363 109),Z6524,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z397,Z3639,(R Z7743 u92 92),Z397⟩,⟨(R u23 Z1155 23),(R (R Z4834 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1882,Z5658,Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z6840 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3862,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1320 30),(R (R Z5025 u56 56) u120 120),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2049,(R (R Z5828 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2785,(R Z6996 u92 92),Z2785,Z2785⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u113 Z2921 113),(R Z7062 u16 16),(R u65 Z26 65)⟩,⟨(R u45 Z631 45),Z4012,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1381,(R (R Z5204 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2093,Z5976,Z2093,Z2093⟩⟩,⟨⟨Z180,(R u128 Z3196 128),(R (R Z7333 u16 16) u92 92),Z180⟩,⟨Z931,Z4440,Z931,Z931⟩,⟨(R u30 (R u14 Z1536 14) 30),Z5358,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u107 Z2272 107),(R Z6276 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z330,Z3495,Z7463,Z330⟩,⟨(R Z1094 u87 87),(R (R Z4713 u56 56) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1771,Z5481,Z1771,Z1771⟩,⟨(R u128 Z2481 128),Z6719,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u14 Z471 14),Z3707,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u23 Z1206 23),Z4921,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1950,(R Z5701 u127 127),Z1950,Z1950⟩,⟨Z2664,Z6913,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2982,(R Z7183 u16 16),(R u1 Z43 1)⟩,⟨Z750,Z4088,Z750,Z750⟩,⟨(R Z1410 u92 92),Z5241,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2178,Z6048,Z2178,Z2178⟩⟩,⟨⟨(R u1 Z200 1),Z3317,(R (R Z7357 u16 16) u92 92),(R u1 Z200 1)⟩,⟨(R Z988 u87 87),Z4508,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1584,(R (R Z5378 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z359,Z3555,(R Z7527 u92 92),Z359⟩,⟨(R u30 Z1110 30),Z4771,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u107 Z1815 107),Z5592,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R Z6774 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z509,Z3760,Z509,Z509⟩,⟨Z1254,Z4954,Z1254,Z1254⟩,⟨Z1981,(R Z5746 u127 127),Z1981,Z1981⟩,⟨(R u49 Z2700 49),Z6934,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u107 Z3045 107),Z7276,(R u1 Z92 1)⟩,⟨Z813,Z4236,Z813,Z813⟩,⟨(R u60 Z1432 60),(R Z5267 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2222 43),(R Z6108 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u14 Z249 14),Z3357,(R Z7392 u16 16),(R u14 Z249 14)⟩,⟨Z1004,(R (R Z4575 u56 56) u120 120),Z1004,Z1004⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5407 u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6452,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z385,Z3602,(R Z7647 u92 92),Z385⟩,⟨(R Z1142 u94 94),Z4800,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1859,(R (R Z5628 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6800,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3813,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨Z2021,Z5800,Z2021,Z2021⟩,⟨(R Z2760 u56 56),Z6967,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨Z152,(R u109 Z3137 109),(R Z7308 u16 16),Z152⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4298 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1509,(R (R Z5308 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6220,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3439,(R Z7424 u92 92),(R Z295 u78 78)⟩,⟨Z1034,(R Z4645 u127 127),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5446,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6552 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z403,Z3652,Z7819,Z403⟩,⟨(R u23 Z1159 23),(R Z4848 u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1887,(R (R Z5668 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6857,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,⟨(R u30 Z1325 30),(R (R Z5043 u56 56) u120 120),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,(R Z5842 u127 127),Z2054,Z2054⟩,⟨(R u23 Z2802 23),Z7009,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u23 Z2807 23),Z7016,(R u1 Z5 1)⟩,⟨(R Z612 u92 92),Z3882,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1353,(R (R (R Z5053 u56 56) u120 120) u127 127),Z1353,Z1353⟩,⟨Z2064,(R (R Z5858 u56 56) u120 120),Z2064,Z2064⟩⟩,⟨⟨Z162,(R Z3153 u127 127),(R Z7317 u16 16),Z162⟩,⟨Z906,Z4328,Z906,Z906⟩,⟨(R Z1516 u94 94),Z5341,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6246 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z300,Z3458,(R Z7434 u92 92),Z300⟩,⟨(R Z1040 u92 92),(R (R Z4677 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1743,Z5457,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6620,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3670,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u23 Z1164 23),Z4861,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z1905 45),(R Z5679 u127 127),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2603 113),Z6871,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2942,Z7089,(R u65 Z31 65)⟩,⟨(R u109 Z663 109),(R (R Z4034 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨(R Z2101 u120 120),Z6005,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z185,(R Z3234 u64 64),(R Z7339 u16 16),Z185⟩,⟨(R u23 Z941 23),Z4464,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1572,Z5365,Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z6284 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z344,Z3512,Z7493,Z344⟩,⟨Z1099,(R (R (R Z4720 u56 56) u120 120) u127 127),Z1099,Z1099⟩,⟨Z1778,(R (R Z5490 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2496 49),Z6727,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z483,Z3716,Z483,Z483⟩,⟨Z1218,(R (R Z4933 u56 56) u120 120),Z1218,Z1218⟩,⟨Z1962,(R Z5716 u127 127),Z1962,Z1962⟩,⟨(R Z2678 u124 124),(R Z6921 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2993 u124 124),(R Z7192 u92 92),(R u65 Z65 65)⟩,⟨Z767,(R (R Z4106 u56 56) u120 120),Z767,Z767⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨Z2202,Z6070,Z2202,Z2202⟩⟩,⟨⟨(R u65 Z221 65),Z3322,(R Z7372 u16 16),(R u65 Z221 65)⟩,⟨Z993,Z4536,Z993,Z993⟩,⟨(R u23 Z1589 23),Z5388,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z372,Z3572,Z7573,Z372⟩,⟨(R u30 Z1115 30),Z4782,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z1830 107),Z5598,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),Z6781,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3765,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1279,Z4961,Z1279,Z1279⟩,⟨Z1989,(R (R Z5770 u56 56) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2718 113),Z6942,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z3068 60),(R Z7295 u16 16),(R u65 Z117 65)⟩,⟨(R Z824 u78 78),Z4246,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1468 30),(R (R Z5281 u56 56) u120 120),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2227 107),(R Z6132 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z263,Z3394,Z7400,Z263⟩,⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R u30 Z1636 30),(R (R (R Z5414 u56 56) u120 120) u127 127),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6476,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z390,Z3617,Z7663,Z390⟩,⟨(R Z1147 u94 94),Z4806,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1867,(R (R Z5643 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z6813,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z565,Z3845,Z565,Z565⟩,⟨Z1309,Z5006,Z1309,Z1309⟩,⟨Z2038,(R (R Z5807 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2778,Z6975,Z2778,Z2778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2837 u87 87) u120 120) u127 127),Z7027,(R u65 Z19 65)⟩,⟨(R Z616 u92 92),Z3886,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5197,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2079,(R (R (R Z5871 u56 56) u120 120) u127 127),Z2079,Z2079⟩⟩,⟨⟨Z173,(R u30 Z3177 30),(R Z7324 u16 16),Z173⟩,⟨Z921,(R (R Z4355 u56 56) u120 120),Z921,Z921⟩,⟨(R u30 (R u14 Z1525 14) 30),(R (R Z5348 u56 56) u120 120),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6254 u16 16) u92 92),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u23 Z308 23),Z3464,(R Z7445 u92 92),(R u23 Z308 23)⟩,⟨Z1076,Z4688,Z1076,Z1076⟩,⟨Z1749,(R Z5463 u127 127),Z1749,Z1749⟩,⟨(R (R Z2458 u16 16) u64 64),Z6664,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u23 Z1168 23),(R (R Z4885 u56 56) u120 120),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 Z1925 109),Z5691,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z6893,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z2958 60),Z7160,(R u1 Z36 1)⟩,⟨(R u30 (R u14 Z691 14) 30),Z4056,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1400,(R (R Z5218 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6012,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z189,(R u128 Z3306 128),(R Z7345 u16 16),Z189⟩,⟨Z971,Z4484,Z971,Z971⟩,⟨(R u23 Z1577 23),(R (R Z5369 u56 56) u120 120),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2308 45),(R Z6312 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3525,Z7506,(R Z350 u87 87)⟩,⟨(R u30 Z1103 30),Z4738,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1782,(R Z5498 u127 127),Z1782,Z1782⟩,⟨(R u113 Z2506 113),(R Z6764 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z499,Z3733,Z499,Z499⟩,⟨Z1241,Z4940,Z1241,Z1241⟩,⟨Z1967,(R (R Z5728 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6926 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2997,Z7230,(R u65 Z69 65)⟩,⟨Z775,(R Z4120 u127 127),Z775,Z775⟩,⟨(R u60 Z1423 60),(R (R Z5254 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2206,Z6082,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z231 65),Z3328,(R Z7378 u16 16),(R u65 Z231 65)⟩,⟨Z997,(R (R Z4540 u56 56) u120 120),Z997,Z997⟩,⟨Z1599,(R Z5396 u127 127),Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z6420,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3579,(R Z7592 u92 92),(R Z378 u16 16)⟩,⟨Z1127,Z4788,Z1127,Z1127⟩,⟨Z1841,Z5606,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z6787,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3774,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1286,Z4980,Z1286,Z1286⟩,⟨Z1993,Z5781,Z1993,Z1993⟩,⟨(R u113 Z2726 113),Z6954,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u60 Z3078 60) u64 64),(R Z7300 u16 16),(R u65 Z127 65)⟩,⟨(R Z829 u78 78),Z4262,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1473 30),(R (R Z5294 u56 56) u120 120),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2232 107),Z6152,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z277,Z3403,Z7406,Z277⟩,⟨Z1019,Z4616,Z1019,Z1019⟩,⟨(R u128 Z1661 128),Z5433,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2358 109),(R Z6496 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z394,Z3632,(R Z7694 u92 92),Z394⟩,⟨(R u23 Z1152 23),Z4827,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1876,(R Z5652 u127 127),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R Z6829 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3859,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1317,(R Z5011 u127 127),Z1317,Z1317⟩,⟨Z2046,(R (R Z5819 u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2782 u120 120),Z6988,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u49 Z2902 49),(R Z7056 u16 16),(R u65 Z23 65)⟩,⟨(R u45 (R u14 Z625 14) 45),Z3988,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1365,Z5201,Z1365,Z1365⟩,⟨Z2086,(R Z5966 u16 16),Z2086,Z2086⟩⟩,⟨⟨Z177,(R u128 Z3186 128),(R Z7329 u16 16),Z177⟩,⟨Z926,(R Z4368 u127 127),Z926,Z926⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5355,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6263 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R u23 Z317 23),Z3489,(R Z7449 u92 92),(R u23 Z317 23)⟩,⟨(R Z1090 u87 87),(R (R Z4696 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1768,Z5474,Z1768,Z1768⟩,⟨Z2476,(R Z6715 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z459,Z3683,Z459,Z459⟩,⟨(R u23 Z1202 23),(R (R Z4899 u56 56) u120 120),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1943,(R Z5697 u127 127),Z1943,Z1943⟩,⟨Z2628,Z6905,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2971,(R (R Z7178 u16 16) u92 92),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4072,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1407 u92 92),Z5236,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2175,Z6036,Z2175,Z2175⟩⟩,⟨⟨Z193,(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z7354 u16 16) u92 92),Z193⟩,⟨(R Z984 u87 87),(R (R Z4498 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1581 23),Z5374,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2312 45),Z6336,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z354,Z3546,(R Z7523 u92 92),Z354⟩,⟨Z1107,(R Z4750 u127 127),Z1107,Z1107⟩,⟨(R u43 Z1801 43),(R (R (R Z5505 u56 56) u120 120) u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3756,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1250 u87 87) u120 120),Z4950,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1975,(R Z5742 u127 127),Z1975,Z1975⟩,⟨(R u49 Z2692 49),(R Z6930 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨Z88,(R u60 (R u43 Z3009 43) 60),(R Z7252 u92 92),Z88⟩,⟨Z810,Z4204,Z810,Z810⟩,⟨(R u60 Z1429 60),Z5262,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2216 43),Z6096,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3351,(R Z7385 u16 16),(R u65 Z239 65)⟩,⟨Z1001,Z4572,Z1001,Z1001⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5402 u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z382,Z3591,Z7635,Z382⟩,⟨Z1134,(R (R Z4795 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1853,(R (R Z5621 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6795,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3800,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1299,(R (R Z4987 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2017,(R (R Z5792 u56 56) u120 120),Z2017,Z2017⟩,⟨(R Z2756 u56 56),Z6964,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨Z141,(R u45 Z3117 45),(R Z7304 u16 16),Z141⟩,⟨(R u49 (R u1 Z850 1) 49),Z4280,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1505,(R (R Z5303 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u107 Z2236 107),Z6184,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z289,Z3434,Z7417,Z289⟩,⟨Z1027,Z4628,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5442 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2381 u78 78),(R Z6538 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z398,Z3641,(R Z7744 u92 92),Z398⟩,⟨(R u23 Z1156 23),(R Z4837 u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1884,(R (R Z5659 u56 56) u120 120),Z1884,Z1884⟩,⟨Z2574,(R Z6842 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R Z591 u16 16),Z3863,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1321,(R (R Z5032 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2050,(R (R Z5833 u56 56) u120 120),Z2050,Z2050⟩,⟨(R Z2786 u120 120),(R Z6997 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2924 113),(R Z7063 u16 16),(R u65 Z27 65)⟩,⟨(R u45 Z634 45),Z4016,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1382,Z5206,Z1382,Z1382⟩,⟨Z2097,Z5980,Z2097,Z2097⟩⟩,⟨⟨Z181,(R u128 Z3198 128),(R Z7335 u16 16),Z181⟩,⟨Z932,Z4448,Z932,Z932⟩,⟨(R u30 Z1537 30),(R (R Z5359 u56 56) u120 120),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u107 Z2273 107),(R Z6277 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z331,Z3496,Z7464,Z331⟩,⟨Z1095,(R (R Z4714 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1772,Z5483,Z1772,Z1772⟩,⟨Z2483,(R Z6721 u92 92),Z2483,Z2483⟩⟩,⟨⟨(R u14 Z472 14),Z3708,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u23 Z1207 23),Z4922,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1955,(R (R Z5703 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2670,(R Z6917 u16 16),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2989,(R Z7184 u16 16),(R u1 Z45 1)⟩,⟨Z752,Z4092,Z752,Z752⟩,⟨(R Z1411 u92 92),Z5242,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2196,Z6052,Z2196,Z2196⟩⟩,⟨⟨(R u1 Z201 1),Z3318,(R (R Z7358 u16 16) u92 92),(R u1 Z201 1)⟩,⟨Z989,(R Z4512 u127 127),Z989,Z989⟩,⟨Z1585,Z5380,Z1585,Z1585⟩,⟨(R u109 Z2316 109),(R Z6364 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z360,Z3557,Z7543,Z360⟩,⟨Z1111,Z4772,Z1111,Z1111⟩,⟨(R u107 Z1818 107),Z5593,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),(R Z6775 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3761,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1255,Z4955,Z1255,Z1255⟩,⟨Z1982,(R (R Z5748 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u113 Z2708 113),(R Z6936 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3047 u124 124) u127 127),Z7279,(R u1 Z100 1)⟩,⟨Z820,(R (R Z4237 u56 56) u120 120),Z820,Z820⟩,⟨(R u60 Z1433 60),Z5270,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2223 43),Z6112,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u14 Z255 14),Z3359,(R Z7393 u16 16),(R u14 Z255 14)⟩,⟨Z1005,(R (R Z4576 u56 56) u120 120),Z1005,Z1005⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5408 u56 56) u120 120),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6454 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z386,Z3613,(R Z7648 u92 92),Z386⟩,⟨(R Z1143 u94 94),Z4801,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1861,Z5632,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z6801,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3814,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1305,Z4996,Z1305,Z1305⟩,⟨Z2022,Z5802,Z2022,Z2022⟩,⟨Z2768,Z6969,Z2768,Z2768⟩⟩⟩,⟨⟨⟨Z158,(R u109 Z3139 109),(R (R Z7310 u16 16) u92 92),Z158⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4300 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1510,(R (R (R Z5309 u56 56) u120 120) u127 127),Z1510,Z1510⟩,⟨(R u107 Z2240 107),(R Z6234 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z296,Z3451,Z7426,Z296⟩,⟨(R Z1036 u92 92),(R Z4648 u127 127),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5449,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6556 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z404,Z3653,Z7838,Z404⟩,⟨(R u23 Z1160 23),Z4854,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1888,(R Z5671 u127 127),Z1888,Z1888⟩,⟨(R u49 Z2587 49),Z6858,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z602,Z3874,Z602,Z602⟩,⟨(R u30 Z1326 30),Z5045,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2056,(R (R Z5843 u56 56) u120 120),Z2056,Z2056⟩,⟨(R u23 Z2803 23),Z7010,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2834 u120 120) u127 127),Z7018,(R u1 Z9 1)⟩,⟨Z613,Z3883,Z613,Z613⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5056 u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2067,(R (R (R Z5859 u56 56) u120 120) u127 127),Z2067,Z2067⟩⟩,⟨⟨Z164,Z3158,(R Z7320 u16 16),Z164⟩,⟨Z907,Z4332,Z907,Z907⟩,⟨(R Z1517 u94 94),Z5343,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6248 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z302,Z3460,Z7440,Z302⟩,⟨(R Z1041 u92 92),(R (R Z4678 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1745,Z5458,Z1745,Z1745⟩,⟨Z2435,Z6630,Z2435,Z2435⟩⟩,⟨⟨Z429,Z3671,Z429,Z429⟩,⟨(R u23 Z1165 23),(R (R Z4864 u56 56) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1913,(R (R Z5683 u56 56) u120 120),Z1913,Z1913⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2946,Z7101,(R u65 Z32 65)⟩,⟨(R u109 Z664 109),(R (R Z4035 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1397,Z5214,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z186,(R Z3235 u64 64),(R Z7340 u16 16),Z186⟩,⟨(R u23 Z954 23),(R Z4468 u127 127),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u23 Z1574 23),Z5366,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2301 45),Z6296,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3517,Z7496,(R Z347 u87 87)⟩,⟨(R u30 Z1100 30),(R Z4732 u127 127),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1779,(R Z5493 u127 127),Z1779,Z1779⟩,⟨(R u49 Z2499 49),(R Z6732 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z488,Z3719,Z488,Z488⟩,⟨(R Z1227 u56 56),Z4935,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1964,Z5720,Z1964,Z1964⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6922 u16 16) u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2994 u124 124),Z7200,(R u65 Z66 65)⟩,⟨Z772,(R (R Z4107 u56 56) u120 120),Z772,Z772⟩,⟨(R u60 Z1420 60),Z5248,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2203,Z6072,Z2203,Z2203⟩⟩,⟨⟨(R u65 Z225 65),Z3324,(R Z7373 u16 16),(R u65 Z225 65)⟩,⟨Z994,(R (R Z4537 u56 56) u120 120),Z994,Z994⟩,⟨(R u23 Z1590 23),Z5392,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3574,Z7574,(R Z374 u16 16)⟩,⟨Z1122,(R Z4783 u127 127),Z1122,Z1122⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨(R u113 Z2519 113),Z6782,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3767,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1281,(R (R Z4962 u56 56) u120 120),Z1281,Z1281⟩,⟨Z1990,Z5772,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z6944,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u60 Z3073 60) u64 64),(R Z7296 u16 16),(R u65 Z118 65)⟩,⟨(R Z825 u78 78),Z4248,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 Z1470 30),Z5283,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2228 107),Z6140,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u14 Z267 14),Z3395,(R Z7401 u92 92),(R u14 Z267 14)⟩,⟨Z1014,Z4600,Z1014,Z1014⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5417 u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6480,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z391,Z3618,Z7669,Z391⟩,⟨(R u23 Z1149 23),Z4808,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1870,(R Z5646 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2552 113),(R Z6819 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z573,Z3847,Z573,Z573⟩,⟨(R u30 Z1312 30),Z5007,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2041,(R (R Z5812 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2779,Z6977,Z2779,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z2838 u87 87) u120 120) u127 127),Z7032,(R u65 Z20 65)⟩,⟨(R Z617 u92 92),Z3942,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2080,Z5882,Z2080,Z2080⟩⟩,⟨⟨Z174,(R u30 Z3178 30),(R Z7325 u16 16),Z174⟩,⟨Z922,(R (R Z4356 u56 56) u120 120),Z922,Z922⟩,⟨(R u30 Z1526 30),Z5350,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2249 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z309,Z3465,(R Z7446 u92 92),Z309⟩,⟨Z1077,(R Z4692 u127 127),Z1077,Z1077⟩,⟨Z1754,(R (R Z5469 u56 56) u120 120),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),Z6676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3679,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u23 Z1172 23),Z4887,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 Z1930 109),(R Z5692 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z6898,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z2959 60),(R Z7173 u16 16),(R u1 Z37 1)⟩,⟨(R (R u14 Z693 14) u16 16),Z4060,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6016,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z190,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R Z7347 u16 16),Z190⟩,⟨Z972,Z4492,Z972,Z972⟩,⟨Z1578,Z5371,Z1578,Z1578⟩,⟨(R u45 Z2309 45),Z6320,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3539,Z7507,(R Z351 u87 87)⟩,⟨(R u30 Z1104 30),Z4740,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1784,(R (R Z5499 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R Z6766 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z500,Z3735,Z500,Z500⟩,⟨Z1244,Z4941,Z1244,Z1244⟩,⟨Z1968,(R (R Z5734 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2686 49),(R Z6927 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2998 u124 124),Z7234,(R u65 Z70 65)⟩,⟨Z776,Z4201,Z776,Z776⟩,⟨(R u60 Z1426 60),Z5256,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2212 43),Z6084,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3331,(R Z7379 u16 16),(R u65 Z232 65)⟩,⟨Z998,Z4556,Z998,Z998⟩,⟨Z1601,Z5398,Z1601,Z1601⟩,⟨(R u109 Z2327 109),Z6424,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3581,Z7608,(R Z379 u16 16)⟩,⟨Z1128,Z4791,Z1128,Z1128⟩,⟨Z1847,(R Z5607 u127 127),Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6788,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3787,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1287,Z4983,Z1287,Z1287⟩,⟨Z1994,(R (R Z5784 u56 56) u120 120),Z1994,Z1994⟩,⟨Z2731,Z6959,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3105,(R Z7301 u16 16),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4268,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1492,(R Z5297 u127 127),Z1492,Z1492⟩,⟨(R u107 Z2233 107),Z6156,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z283,Z3412,Z7407,Z283⟩,⟨Z1021,(R Z4618 u127 127),Z1021,Z1021⟩,⟨(R u128 Z1671 128),Z5437,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2360 109),Z6504,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z395,Z3633,(R Z7695 u92 92),Z395⟩,⟨(R u23 Z1153 23),Z4828,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1877,Z5654,Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3860,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1318 30),(R (R Z5017 u56 56) u120 120),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2047,Z5821,Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R Z6993 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2908 49),(R (R Z7058 u16 16) u92 92),(R u65 Z24 65)⟩,⟨(R u45 (R u14 Z627 14) 45),Z4004,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1369,Z5202,Z1369,Z1369⟩,⟨Z2088,(R Z5968 u16 16),Z2088,Z2088⟩⟩,⟨⟨Z178,Z3189,(R Z7330 u16 16),Z178⟩,⟨Z927,Z4424,Z927,Z927⟩,⟨(R u30 (R u14 Z1533 14) 30),Z5356,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u107 Z2269 107),(R Z6264 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u23 Z320 23),Z3491,(R Z7450 u92 92),(R u23 Z320 23)⟩,⟨(R Z1091 u87 87),Z4704,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1769,Z5476,Z1769,Z1769⟩,⟨(R u128 Z2477 128),Z6716,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u14 Z460 14),Z3684,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u23 Z1203 23),(R (R (R Z4900 u56 56) u120 120) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1946,(R (R Z5698 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u60 Z2648 60),Z6909,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2978,(R Z7180 u16 16),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),Z4076,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1408 u92 92),Z5238,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2176,(R Z6040 u16 16),Z2176,Z2176⟩⟩,⟨⟨Z194,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R (R Z7355 u16 16) u92 92),Z194⟩,⟨(R Z985 u87 87),(R (R Z4499 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1582,Z5375,Z1582,Z1582⟩,⟨(R u109 Z2313 109),Z6340,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z356,Z3547,(R Z7525 u92 92),Z356⟩,⟨Z1108,Z4768,Z1108,Z1108⟩,⟨(R u43 Z1802 43),(R Z5508 u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2511 113),(R Z6771 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3758,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4951 u127 127),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1976,(R (R Z5743 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2693 49),Z6932,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u43 Z3018 43),(R Z7254 u92 92),(R u1 Z89 1)⟩,⟨Z811,Z4208,Z811,Z811⟩,⟨Z1430,Z5263,Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z6104,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z244,Z3352,(R Z7388 u16 16),Z244⟩,⟨Z1002,(R (R Z4573 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1621 u127 127),(R (R Z5404 u56 56) u120 120),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z383,Z3598,(R Z7644 u92 92),Z383⟩,⟨Z1137,Z4797,Z1137,Z1137⟩,⟨Z1856,(R Z5624 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6796 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3810,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1301,Z4989,Z1301,Z1301⟩,⟨Z2018,Z5794,Z2018,Z2018⟩,⟨(R Z2757 u56 56),Z6965,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨Z146,(R u45 Z3119 45),(R Z7305 u16 16),Z146⟩,⟨(R u113 (R u65 Z866 65) 113),Z4292,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1506,Z5305,Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6188,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z292,Z3436,Z7418,Z292⟩,⟨Z1028,Z4632,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5443,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2382,(R Z6540 u92 92),Z2382,Z2382⟩⟩,⟨⟨Z400,Z3649,(R Z7759 u92 92),Z400⟩,⟨(R u23 Z1157 23),Z4838,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1885,Z5661,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z6843 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z592,Z3864,Z592,Z592⟩,⟨Z1322,(R (R Z5038 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2051,(R (R (R Z5834 u56 56) u120 120) u127 127),Z2051,Z2051⟩,⟨Z2787,(R Z6998 u92 92),Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u113 Z2928 113),(R Z7065 u16 16),(R u65 Z28 65)⟩,⟨(R u109 Z657 109),Z4020,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1383,(R Z5207 u127 127),Z1383,Z1383⟩,⟨(R Z2098 u120 120),Z5984,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z182,(R Z3209 u94 94),(R Z7336 u16 16),Z182⟩,⟨Z933,Z4452,Z933,Z933⟩,⟨(R u30 (R u14 Z1538 14) 30),Z5361,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u107 Z2275 107),(R Z6280 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z333,Z3498,Z7479,Z333⟩,⟨Z1096,(R (R Z4715 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1774,(R (R Z5484 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6723,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z475,Z3710,Z475,Z475⟩,⟨(R u23 Z1209 23),Z4924,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1956,(R (R (R Z5704 u56 56) u120 120) u127 127),Z1956,Z1956⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6918 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2990,(R Z7185 u16 16),(R u65 Z62 65)⟩,⟨Z758,Z4100,Z758,Z758⟩,⟨Z1412,(R (R Z5243 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2197,Z6056,Z2197,Z2197⟩⟩,⟨⟨(R u1 Z205 1),Z3319,(R (R Z7359 u16 16) u92 92),(R u1 Z205 1)⟩,⟨Z990,Z4516,Z990,Z990⟩,⟨(R u23 Z1586 23),(R Z5381 u127 127),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2317 109),Z6372,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z363,Z3559,Z7557,Z363⟩,⟨(R u30 Z1112 30),Z4773,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1819 107),(R (R Z5594 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),(R Z6776 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3762,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1275,Z4958,Z1275,Z1275⟩,⟨Z1985,(R (R (R Z5749 u56 56) u120 120) u127 127),Z1985,Z1985⟩,⟨(R u113 Z2712 113),Z6938,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 Z3056 60),Z7285,(R u1 Z104 1)⟩,⟨Z821,(R (R Z4238 u56 56) u120 120),Z821,Z821⟩,⟨Z1434,Z5271,Z1434,Z1434⟩,⟨(R u43 Z2224 43),Z6116,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u14 Z258 14),Z3375,(R Z7395 u16 16),(R u14 Z258 14)⟩,⟨Z1006,Z4584,Z1006,Z1006⟩,⟨Z1625,Z5410,Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z6456 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z387,Z3614,(R Z7649 u92 92),Z387⟩,⟨Z1144,Z4802,Z1144,Z1144⟩,⟨Z1862,(R (R Z5634 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6802,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3817,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1306,(R (R Z4998 u56 56) u120 120),Z1306,Z1306⟩,⟨Z2026,(R (R Z5803 u56 56) u120 120),Z2026,Z2026⟩,⟨Z2769,Z6971,Z2769,Z2769⟩⟩⟩,⟨⟨⟨Z159,(R u109 Z3141 109),(R Z7312 u16 16),Z159⟩,⟨Z883,(R Z4312 u127 127),Z883,Z883⟩,⟨(R Z1513 u94 94),(R Z5312 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6236 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3452,Z7428,(R Z297 u78 78)⟩,⟨(R Z1037 u92 92),(R (R Z4660 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5450 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z405,Z3654,Z405,Z405⟩,⟨(R u23 Z1161 23),(R (R Z4855 u56 56) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1889,Z5674,Z1889,Z1889⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z604,Z3875,Z604,Z604⟩,⟨Z1341,(R Z5046 u127 127),Z1341,Z1341⟩,⟨Z2058,(R (R Z5848 u56 56) u120 120),Z2058,Z2058⟩,⟨Z2804,Z7011,Z2804,Z2804⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z2835 u87 87) u120 120) u127 127),Z7022,(R u1 Z12 1)⟩,⟨(R Z614 u92 92),Z3884,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5195,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2076,(R (R Z5864 u56 56) u120 120),Z2076,Z2076⟩⟩,⟨⟨Z165,(R u30 Z3167 30),(R Z7321 u16 16),Z165⟩,⟨Z908,Z4348,Z908,Z908⟩,⟨Z1518,Z5344,Z1518,Z1518⟩,⟨(R u43 Z2246 43),(R Z6249 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u23 Z303 23),Z3462,Z7441,(R u23 Z303 23)⟩,⟨Z1042,(R (R Z4679 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1746,Z5459,Z1746,Z1746⟩,⟨(R Z2456 u64 64),Z6640,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1166 23),(R (R Z4872 u56 56) u120 120),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z1918 109),Z5685,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z6874,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z2949 60),(R Z7108 u92 92),(R u65 Z34 65)⟩,⟨(R Z665 u78 78),(R (R Z4036 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1398,Z5215,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6007,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z187,(R Z3236 u64 64),(R Z7341 u16 16),Z187⟩,⟨Z960,Z4476,Z960,Z960⟩,⟨Z1575,Z5367,Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z6300,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z348,Z3521,(R Z7502 u92 92),Z348⟩,⟨Z1101,Z4735,Z1101,Z1101⟩,⟨Z1780,Z5494,Z1780,Z1780⟩,⟨(R u49 Z2502 49),Z6742,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z489,Z3722,Z489,Z489⟩,⟨Z1238,(R Z4936 u127 127),Z1238,Z1238⟩,⟨Z1965,(R (R Z5721 u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6924 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2995 u124 124),(R Z7205 u92 92),(R u65 Z67 65)⟩,⟨Z773,(R (R Z4108 u56 56) u120 120),Z773,Z773⟩,⟨Z1421,Z5251,Z1421,Z1421⟩,⟨Z2204,Z6076,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z226 65),Z3325,(R Z7374 u16 16),(R u65 Z226 65)⟩,⟨Z995,(R (R Z4538 u56 56) u120 120),Z995,Z995⟩,⟨Z1591,(R (R Z5393 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z6408,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3575,Z7576,(R Z375 u16 16)⟩,⟨Z1124,Z4786,Z1124,Z1124⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z6783 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3771,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1283,(R Z4965 u127 127),Z1283,Z1283⟩,⟨Z1991,(R (R Z5775 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u113 Z2720 113),Z6947,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u60 Z3075 60) u64 64),(R (R Z7297 u16 16) u92 92),(R u65 Z125 65)⟩,⟨(R Z826 u78 78),(R Z4250 u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 Z1471 30),(R (R Z5288 u56 56) u120 120),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),Z6144,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z270,Z3399,Z7403,Z270⟩,⟨Z1016,Z4604,Z1016,Z1016⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R u109 Z2356 109),Z6484,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z392,Z3619,Z7678,Z392⟩,⟨(R u23 Z1150 23),(R (R Z4809 u56 56) u120 120),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1873,(R (R Z5648 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z6823,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,⟨(R u30 Z1313 30),(R (R Z5008 u56 56) u120 120),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2043,(R (R (R Z5813 u56 56) u120 120) u127 127),Z2043,Z2043⟩,⟨Z2780,Z6978,Z2780,Z2780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2839 u87 87) u127 127),(R Z7053 u16 16),(R u65 Z21 65)⟩,⟨Z618,(R Z3970 u127 127),Z618,Z618⟩,⟨Z1361,Z5199,Z1361,Z1361⟩,⟨Z2082,Z5956,Z2082,Z2082⟩⟩,⟨⟨Z175,(R Z3179 u64 64),(R Z7327 u16 16),Z175⟩,⟨Z923,(R Z4365 u127 127),Z923,Z923⟩,⟨(R u30 (R u14 Z1527 14) 30),(R Z5351 u127 127),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6261 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u23 Z310 23),Z3467,(R Z7447 u92 92),(R u23 Z310 23)⟩,⟨Z1088,(R (R Z4693 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1755,(R Z5472 u127 127),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),Z6680,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z3680,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u23 Z1173 23),(R (R Z4890 u56 56) u120 120),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 Z1931 109),(R (R Z5694 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),(R Z6901 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z2960 60),(R Z7175 u16 16),(R u1 Z38 1)⟩,⟨Z724,Z4062,Z724,Z724⟩,⟨Z1403,(R Z5221 u127 127),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6020,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z191,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R Z7349 u16 16),Z191⟩,⟨Z982,Z4496,Z982,Z982⟩,⟨Z1579,(R Z5372 u127 127),Z1579,Z1579⟩,⟨(R u45 Z2310 45),Z6330,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3540,Z7508,(R Z352 u87 87)⟩,⟨Z1105,(R (R Z4747 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u43 Z1789 43),(R Z5502 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R Z6767 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z501,Z3739,Z501,Z501⟩,⟨(R Z1248 u87 87),Z4947,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1969,(R Z5737 u127 127),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R Z6928 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2999,(R Z7238 u92 92),(R u65 Z71 65)⟩,⟨Z808,Z4202,Z808,Z808⟩,⟨Z1427,(R Z5257 u127 127),Z1427,Z1427⟩,⟨(R u43 Z2213 43),Z6088,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3339,(R Z7383 u16 16),(R u65 Z233 65)⟩,⟨Z999,Z4560,Z999,Z999⟩,⟨Z1604,(R (R Z5399 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z380,Z3582,Z7623,Z380⟩,⟨Z1131,Z4792,Z1131,Z1131⟩,⟨Z1849,(R (R Z5613 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6789,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3794,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1292,Z4985,Z1292,Z1292⟩,⟨Z1995,(R (R (R Z5785 u56 56) u120 120) u127 127),Z1995,Z1995⟩,⟨Z2734,(R Z6961 u92 92),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u45 Z3108 45),(R Z7302 u16 16),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4270,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1503,(R (R Z5299 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z6160,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z285,Z3432,Z7411,Z285⟩,⟨Z1022,(R Z4620 u127 127),Z1022,Z1022⟩,⟨(R (R Z1672 u92 92) u94 94),Z5438,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2361 109),Z6516,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z396,Z3635,(R Z7742 u92 92),Z396⟩,⟨(R u23 Z1154 23),Z4830,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1879,Z5655,Z1879,Z1879⟩,⟨(R u113 Z2557 113),Z6835,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z589,Z3861,Z589,Z589⟩,⟨(R u30 Z1319 30),Z5023,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2048,(R (R Z5824 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2784 u120 120),(R Z6995 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u49 Z2911 49),(R Z7060 u16 16),(R u65 Z25 65)⟩,⟨(R u45 (R u14 Z628 14) 45),Z4008,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1371,Z5203,Z1371,Z1371⟩,⟨Z2090,Z5972,Z2090,Z2090⟩⟩,⟨⟨Z179,(R u128 Z3195 128),(R Z7332 u16 16),Z179⟩,⟨Z930,Z4432,Z930,Z930⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5357,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u107 Z2270 107),(R Z6266 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z328,Z3493,(R Z7451 u92 92),Z328⟩,⟨Z1093,(R Z4708 u127 127),Z1093,Z1093⟩,⟨Z1770,(R (R Z5477 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u128 Z2480 128),Z6717,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u14 Z466 14),Z3688,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u23 Z1204 23),(R Z4903 u127 127),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1949,Z5700,Z1949,Z1949⟩,⟨(R Z2651 u56 56),Z6911,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2979,(R Z7182 u16 16),(R u1 Z42 1)⟩,⟨(R Z749 u16 16),Z4084,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1409 u92 92),Z5239,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2177,Z6044,Z2177,Z2177⟩⟩,⟨⟨(R u1 Z195 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7356 u16 16) u92 92),(R u1 Z195 1)⟩,⟨Z986,(R (R Z4500 u56 56) u120 120),Z986,Z986⟩,⟨(R u23 Z1583 23),Z5377,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z357,Z3553,(R Z7526 u92 92),Z357⟩,⟨(R u30 Z1109 30),Z4769,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1807,Z5587,Z1807,Z1807⟩,⟨(R u113 Z2512 113),(R Z6773 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3759,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1252 u87 87) u120 120),Z4953,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1979,Z5745,Z1979,Z1979⟩,⟨(R u49 Z2694 49),Z6933,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u107 Z3041 107),(R Z7255 u92 92),(R u1 Z91 1)⟩,⟨Z812,Z4216,Z812,Z812⟩,⟨(R u60 Z1431 60),(R (R Z5264 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2221 43),(R Z6106 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z247,Z3353,(R Z7389 u16 16),Z247⟩,⟨Z1003,(R (R Z4574 u56 56) u120 120),Z1003,Z1003⟩,⟨(R (R Z1622 u87 87) u127 127),Z5406,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),Z6444,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z384,Z3601,(R Z7646 u92 92),Z384⟩,⟨Z1140,(R Z4798 u127 127),Z1140,Z1140⟩,⟨Z1858,Z5625,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6798,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3811,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1302,(R Z4990 u127 127),Z1302,Z1302⟩,⟨Z2020,(R (R Z5798 u56 56) u120 120),Z2020,Z2020⟩,⟨Z2759,Z6966,Z2759,Z2759⟩⟩⟩,⟨⟨⟨Z148,(R u45 Z3121 45),(R Z7307 u16 16),Z148⟩,⟨(R u113 (R u65 Z872 65) 113),Z4294,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1507,(R Z5306 u127 127),Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6204,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3437,Z7419,(R Z294 u78 78)⟩,⟨Z1031,(R (R Z4636 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5444,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6548 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z402,Z3651,Z7805,Z402⟩,⟨(R u23 Z1158 23),(R (R Z4845 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1886,(R Z5662 u127 127),Z1886,Z1886⟩,⟨(R u49 Z2578 49),(R Z6844 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,⟨(R u30 Z1324 30),Z5042,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2053,(R (R Z5839 u56 56) u120 120),Z2053,Z2053⟩,⟨Z2801,(R Z6999 u92 92),Z2801,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u113 Z2934 113),(R Z7066 u16 16),(R u65 Z29 65)⟩,⟨(R u109 Z659 109),Z4032,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1384,Z5209,Z1384,Z1384⟩,⟨(R Z2099 u120 120),(R Z5992 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z183,Z3226,(R Z7337 u16 16),Z183⟩,⟨Z934,(R (R Z4454 u56 56) u120 120),Z934,Z934⟩,⟨(R u30 (R u14 Z1539 14) 30),(R Z5362 u127 127),(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,⟨(R u107 Z2277 107),(R Z6281 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z335,Z3500,Z7480,Z335⟩,⟨(R u30 Z1097 30),(R (R Z4716 u56 56) u120 120),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1775,(R Z5487 u127 127),Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6725,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3712,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1213,Z4926,Z1213,Z1213⟩,⟨Z1957,(R Z5707 u127 127),Z1957,Z1957⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6919 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2991,(R Z7186 u16 16),(R u65 Z63 65)⟩,⟨Z761,Z4104,Z761,Z761⟩,⟨Z1416,Z5245,Z1416,Z1416⟩,⟨Z2200,Z6060,Z2200,Z2200⟩⟩,⟨⟨(R u1 Z206 1),Z3320,(R (R Z7360 u16 16) u92 92),(R u1 Z206 1)⟩,⟨Z991,Z4520,Z991,Z991⟩,⟨(R u23 Z1587 23),Z5385,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z365,Z3560,Z7570,Z365⟩,⟨(R u30 Z1113 30),Z4774,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z1827 107),Z5596,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z6779,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨Z1276,Z4959,Z1276,Z1276⟩,⟨Z1986,(R (R Z5757 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2713 113),Z6940,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u60 Z3061 60),(R Z7293 u16 16),(R u65 Z115 65)⟩,⟨Z822,(R (R Z4239 u56 56) u120 120),Z822,Z822⟩,⟨Z1466,(R (R Z5273 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z6120,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u14 Z261 14),Z3392,Z7398,(R u14 Z261 14)⟩,⟨Z1007,(R Z4588 u127 127),Z1007,Z1007⟩,⟨(R u30 Z1626 30),(R Z5411 u127 127),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6464,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z388,Z3615,Z7660,Z388⟩,⟨(R Z1145 u94 94),Z4803,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1863,(R (R Z5639 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R Z6808 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3823,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1307,Z5000,Z1307,Z1307⟩,⟨Z2032,Z5805,Z2032,Z2032⟩,⟨Z2770,(R Z6972 u92 92),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z160,(R u109 Z3150 109),(R Z7315 u16 16),Z160⟩,⟨Z904,Z4324,Z904,Z904⟩,⟨(R Z1514 u94 94),Z5319,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,(R Z6240 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R Z298 u78 78),Z3454,Z7429,(R Z298 u78 78)⟩,⟨Z1038,(R Z4672 u127 127),Z1038,Z1038⟩,⟨Z1731,(R Z5453 u127 127),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6612,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z406,Z3656,Z406,Z406⟩,⟨(R u23 Z1162 23),Z4857,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1890,(R (R Z5676 u56 56) u120 120),Z1890,Z1890⟩,⟨Z2600,Z6869,Z2600,Z2600⟩⟩,⟨⟨Z606,Z3880,Z606,Z606⟩,⟨Z1342,(R (R Z5047 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2060,(R (R (R Z5849 u56 56) u120 120) u127 127),Z2060,Z2060⟩,⟨(R u23 Z2805 23),Z7012,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42512 ok42512)
